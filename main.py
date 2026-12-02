import json
import math
import os
import random
import socket
import sys
import warnings

# Переменные SDL нужно выставить ДО импорта pygame: pygame при импорте
# подставляет SDL_VIDEO_X11_WMCLASS из имени скрипта.
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.path.join(BASE_DIR, 'data')

os.environ.setdefault('SDL_VIDEO_WAYLAND_WMCLASS', 'windie')
os.environ.setdefault('SDL_VIDEO_X11_WMCLASS', 'windie')
os.environ.setdefault('SDL_VIDEO_WINDOW_POS', '20,50')
if os.environ.get('WAYLAND_DISPLAY') and 'SDL_VIDEODRIVER' not in os.environ:
    os.environ['SDL_VIDEODRIVER'] = 'wayland'

import pygame  # noqa: E402  (импорт после настройки окружения SDL)

try:
    from pygame._sdl2.video import Window as _SDL2Window
except (ImportError, AttributeError):  # на случай сборки без _sdl2
    _SDL2Window = None


# константы
enemies = []
points = []
enemy_bullets = []
WINDOW_WIDTH = 800
WINDOW_HEIGHT = 600
BULLET_SPEED = 10
ENEMY_BULLET_SPEED = 10
SHRINK_INTERVAL = 75
SPAWN_INTERVAL = 6000
MIN_SHRINK_INTERVAL = 10
MIN_SPAWN_INTERVAL = 500
COUNT_OF_POINTS = 1
TOTAL_ENEMIES = 0

WHITE = (255, 255, 255)
BLACK = (0, 0, 0)
RED = (255, 0, 0)
HEALTH_BAR_COLOR = (0, 128, 0)

Chance_to_spawn_a_shooting_enemy = 0.25
Chance_to_spawn_a_fast_enemy = 0.2
Chance_to_break_through = 0

MENU_SIZE = (800, 800)

# Некоторые оконные менеджеры (в том числе Hyprland без правила float)
# игнорируют запросы на изменение размера окна.
RESIZE_SUPPORTED = True
_COMPOSITOR_HINT_SHOWN = False
# Окно SDL для изменения размера без пересоздания поверхности.
# pygame.display.set_mode() на Wayland каждый раз заново маппит окно,
# из-за чего оно мерцает и теряет фокус.
_window = None
# Счётчик попыток ресайза, которые композитор проигнорировал.
_resize_mismatch = 0
_RESIZE_MISMATCH_LIMIT = 30
# Верхняя граница для снятия ограничений размера после ресайза.
MAX_WINDOW_SIZE = 16384

# Игрок создаётся в game_loop(); здесь нужен для сдвига объектов при ресайзе.
player = None
# Физические клавиши, которые сейчас зажаты (сканкоды, а не раскладка).
pressed_scancodes = set()

# Hyprland IPC: через него окно меняет размер вокруг центра, а не от
# левого верхнего/правого нижнего угла. Если Hyprland недоступен,
# используется обычный путь SDL.
_HYPR_CHECKED = False
_HYPR_SOCKET = None
# Центр окна на экране, который нужно сохранять при изменении размера.
_window_center = None
# Последняя известная геометрия окна: (x, y, width, height).
_last_geom = None


def asset_path(*parts):
    """Путь к файлу в data/ независимо от текущей рабочей директории."""
    return os.path.join(DATA_DIR, *parts)


def load_font(size, bold=False):
    """Шрифт с поддержкой кириллицы: на Linux Arial обычно отсутствует."""
    for name in ('notosans', 'dejavusans', 'liberationsans', 'freesans', 'arial'):
        path = pygame.font.match_font(name, bold=bold)
        if path:
            return pygame.font.Font(path, size)
    return pygame.font.Font(None, size)


def _hyprland_socket_path():
    """Путь к командному сокету Hyprland или None, если его нет."""
    signature = os.environ.get('HYPRLAND_INSTANCE_SIGNATURE')
    if not signature:
        return None
    runtime_dir = os.environ.get('XDG_RUNTIME_DIR') or '/run/user/%d' % os.getuid()
    path = os.path.join(runtime_dir, 'hypr', signature, '.socket.sock')
    return path if os.path.exists(path) else None


def _hyprland_available():
    """Проверяет Hyprland один раз и запоминает результат."""
    global _HYPR_CHECKED, _HYPR_SOCKET
    if not _HYPR_CHECKED:
        _HYPR_CHECKED = True
        _HYPR_SOCKET = _hyprland_socket_path()
    return _HYPR_SOCKET is not None


def _hyprland_command(command, timeout=0.5):
    """Отправляет команду в Hyprland через unix-сокет."""
    global _HYPR_SOCKET
    if not _hyprland_available():
        return None
    try:
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as sock:
            sock.settimeout(timeout)
            sock.connect(_HYPR_SOCKET)
            sock.sendall(command.encode('utf-8'))
            chunks = []
            while True:
                chunk = sock.recv(65536)
                if not chunk:
                    break
                chunks.append(chunk)
        return b''.join(chunks).decode('utf-8', 'replace')
    except OSError:
        # Hyprland перезапустился или сокет недоступен — дальше работаем
        # обычным путём SDL.
        _HYPR_SOCKET = None
        return None


def _hyprland_window_geometry():
    """Геометрия окна windie по данным Hyprland: (x, y, w, h)."""
    response = _hyprland_command('j/clients')
    if not response:
        return None
    try:
        clients = json.loads(response)
    except (TypeError, ValueError):
        return None
    for client in clients:
        if client.get('class') == 'windie' or client.get('title') == 'Windie':
            at = client.get('at') or [0, 0]
            size = client.get('size') or [0, 0]
            if (len(at) >= 2 and len(size) >= 2
                    and size[0] > 0 and size[1] > 0):
                return (float(at[0]), float(at[1]),
                        float(size[0]), float(size[1]))
    return None


def _get_window_geometry():
    """Позиция и размер окна на экране, если их можно узнать."""
    if _hyprland_available():
        geometry = _hyprland_window_geometry()
        if geometry is not None:
            return geometry
    # На X11 позиция окна доступна SDL. На нативном Wayland клиент не знает
    # свою позицию, поэтому там остаётся только путь через Hyprland.
    if pygame.display.get_driver() != 'wayland' and _window is not None:
        try:
            position = _window.position
            size = pygame.display.get_window_size()
            return (float(position[0]), float(position[1]),
                    float(size[0]), float(size[1]))
        except pygame.error:
            return None
    return None


def shift_world(dx, dy):
    """Сдвигает игровые объекты так, чтобы они остались на месте на экране."""
    if not dx and not dy:
        return
    objects = []
    if player is not None:
        objects.append(player)
        objects.extend(player.bullets)
    objects.extend(enemies)
    objects.extend(enemy_bullets)
    objects.extend(points)
    for obj in objects:
        obj.x += dx
        obj.y += dy


def _sync_geometry(shift=True, update_center=False):
    """Обновляет сохранённую геометрию окна и при необходимости сдвигает мир."""
    global _last_geom, _window_center
    geometry = _get_window_geometry()
    if geometry is None:
        return

    actual_center = (geometry[0] + geometry[2] / 2.0,
                     geometry[1] + geometry[3] / 2.0)
    if _last_geom is not None:
        old_w, old_h = _last_geom[2:4]
        new_w, new_h = geometry[2:4]
        size_changed = (old_w, old_h) != (new_w, new_h)
        if shift and size_changed:
            shift_world(_last_geom[0] - geometry[0],
                        _last_geom[1] - geometry[1])
        if update_center and size_changed:
            # Пользователь сам изменил размер — запоминаем новый центр.
            _window_center = actual_center
        elif not shift and not size_changed:
            # Окно передвинули. Субпиксельный сдвиг от округления при
            # ресайзе игнорируем, иначе центр будет «уползать».
            if (_window_center is None
                    or abs(actual_center[0] - _window_center[0]) > 2
                    or abs(actual_center[1] - _window_center[1]) > 2):
                _window_center = actual_center
    _last_geom = geometry


def _refresh_geometry_baseline():
    """Запоминает перемещение окна, но не путает его с изменением размера."""
    global _last_geom, _window_center
    if not RESIZE_SUPPORTED:
        return
    geometry = _get_window_geometry()
    if geometry is None:
        return
    if _last_geom is not None and geometry[2:4] != _last_geom[2:4]:
        # Размер уже изменился, а событие VIDEORESIZE ещё не обработано.
        # Старую геометрию не затираем, иначе объекты не сдвинутся.
        return
    actual_center = (geometry[0] + geometry[2] / 2.0,
                     geometry[1] + geometry[3] / 2.0)
    if (_window_center is None
            or abs(actual_center[0] - _window_center[0]) > 2
            or abs(actual_center[1] - _window_center[1]) > 2):
        _window_center = actual_center
    _last_geom = geometry


def _initialize_geometry():
    """Запоминает стартовую геометрию окна и его центр."""
    global _window_center, _last_geom
    geometry = _get_window_geometry()
    if geometry is None:
        return
    _last_geom = geometry
    _window_center = (geometry[0] + geometry[2] / 2.0,
                      geometry[1] + geometry[3] / 2.0)


def _hyprland_resize(width, height):
    """Меняет размер окна через Hyprland, сохраняя его центр на экране."""
    global _window_center
    geometry = _get_window_geometry()
    if geometry is None:
        return False

    gx, gy, gw, gh = geometry
    if _window_center is None:
        _window_center = (gx + gw / 2.0, gy + gh / 2.0)

    target_x = int(round(_window_center[0] - width / 2.0))
    target_y = int(round(_window_center[1] - height / 2.0))
    command = (
        'eval hl.dispatch(hl.dsp.window.resize({ x = %d, y = %d, '
        'window = "class:windie" }));'
        'hl.dispatch(hl.dsp.window.move({ x = %d, y = %d, '
        'window = "class:windie" }))'
        % (width, height, target_x, target_y)
    )
    if _hyprland_command(command) is None:
        return False

    # Дождаться, пока SDL применит новый размер к поверхности.
    deadline = pygame.time.get_ticks() + 100
    while pygame.time.get_ticks() <= deadline:
        pygame.event.pump()
        if pygame.display.get_window_size() == (width, height):
            return True
        pygame.time.delay(1)
    return pygame.display.get_window_size() == (width, height)


def update_pressed_keys(events):
    """Обновляет набор зажатых физических клавиш по событиям pygame."""
    for event in events:
        if event.type == pygame.KEYDOWN:
            pressed_scancodes.add(event.scancode)
        elif event.type == pygame.KEYUP:
            pressed_scancodes.discard(event.scancode)
        elif event.type == pygame.WINDOWFOCUSLOST:
            # Иначе после Alt+Tab клавиша может «залипнуть».
            pressed_scancodes.clear()


def keys_pressed_this_frame(events):
    """Клавиши для действий: учитывает и очень короткое нажатие в одном кадре."""
    keys = set(pressed_scancodes)
    for event in events:
        if event.type == pygame.KEYDOWN:
            keys.add(event.scancode)
    return keys


def get_desktop_size():
    """Размер рабочего стола без сторонних библиотек (работает и на Wayland)."""
    sizes = pygame.display.get_desktop_sizes()
    if sizes:
        return sizes[0]
    info = pygame.display.Info()
    return info.current_w, info.current_h


def menu_size():
    """Размер окна меню, не выходящий за пределы рабочего стола."""
    return (min(MENU_SIZE[0], DESKTOP_WIDTH - 30),
            min(MENU_SIZE[1], DESKTOP_HEIGHT - 60))


def set_display_size(width, height):
    width = max(1, int(width))
    height = max(1, int(height))
    # pygame-ce сообщает через warnings, если ОС не дала окну запрошенный
    # размер (тайловый менеджер или правило size в Hyprland).
    with warnings.catch_warnings():
        warnings.simplefilter('ignore', RuntimeWarning)
        return pygame.display.set_mode((width, height), pygame.RESIZABLE)


def _sync_window_size(requested):
    """Приводит WINDOW_WIDTH/HEIGHT к фактическому размеру поверхности."""
    global WINDOW_WIDTH, WINDOW_HEIGHT, RESIZE_SUPPORTED, _COMPOSITOR_HINT_SHOWN
    actual = screen.get_size()
    if actual != requested:
        RESIZE_SUPPORTED = False
        if not _COMPOSITOR_HINT_SHOWN:
            _COMPOSITOR_HINT_SHOWN = True
            print(
                'Windie: оконный менеджер не разрешает менять размер окна. '
                'Добавьте правило для class "windie" (см. README), иначе '
                'механика сжатия/расширения окна отключена.',
                file=sys.stderr,
            )
    WINDOW_WIDTH, WINDOW_HEIGHT = actual


def resize_display(width, height):
    """Меняет размер окна, не пересоздавая его.

    На Hyprland размер меняется через IPC: так окно растёт и сжимается
    вокруг своего центра (во все четыре стороны). Если Hyprland недоступен,
    используется SDL: на Wayland зажимаем min/max размер, на X11 дополнительно
    двигаем окно, чтобы сохранить центр.
    """
    global screen
    width = max(1, int(width))
    height = max(1, int(height))

    # Запоминаем геометрию до изменения, чтобы потом сдвинуть объекты.
    _sync_geometry(shift=False)

    if _hyprland_available() and _hyprland_resize(width, height):
        current = pygame.display.get_surface()
        if current is not None:
            screen = current
        _sync_geometry(shift=True)
        return screen

    if _window is None:
        screen = set_display_size(width, height)
        _sync_geometry(shift=True)
        return screen

    old_size = pygame.display.get_window_size()
    old_position = None
    if pygame.display.get_driver() != 'wayland':
        try:
            old_position = _window.position
        except pygame.error:
            old_position = None

    _window.size = (width, height)
    _window.maximum_size = (width, height)
    _window.minimum_size = (width, height)
    # Даём SDL/композитору применить размер к поверхности.
    pygame.event.pump()

    _window.minimum_size = (1, 1)
    _window.maximum_size = (MAX_WINDOW_SIZE, MAX_WINDOW_SIZE)
    pygame.event.pump()

    if old_position is not None:
        # На X11 позицию окна можно менять — сохраняем центр.
        new_size = pygame.display.get_window_size()
        _window.position = (
            int(round(old_position[0] + (old_size[0] - new_size[0]) / 2.0)),
            int(round(old_position[1] + (old_size[1] - new_size[1]) / 2.0)),
        )
        pygame.event.pump()

    current = pygame.display.get_surface()
    if current is not None:
        screen = current
    _sync_geometry(shift=True)
    return screen


def set_menu_window():
    """Переключает окно в размер меню (если ОС разрешает менять размер)."""
    global screen
    if RESIZE_SUPPORTED:
        screen = resize_display(*menu_size())
    return screen


def set_game_window_size(width, height):
    """Меняет размер игрового окна и обновляет общую поверхность screen.

    Если оконный менеджер игнорирует запрос, игра продолжается в фактическом
    размере окна, а дальнейшие попытки ресайза прекращаются.
    """
    global screen, WINDOW_WIDTH, WINDOW_HEIGHT
    global RESIZE_SUPPORTED, _resize_mismatch, _COMPOSITOR_HINT_SHOWN
    requested = (max(100, int(width)), max(100, int(height)))
    if not RESIZE_SUPPORTED:
        return screen

    screen = resize_display(*requested)
    actual = screen.get_size()

    if actual != requested:
        # На Wayland размер применяется не мгновенно, поэтому отключаем
        # механику только после нескольких подряд неудачных попыток.
        _resize_mismatch += 1
        if _resize_mismatch >= _RESIZE_MISMATCH_LIMIT:
            RESIZE_SUPPORTED = False
            if not _COMPOSITOR_HINT_SHOWN:
                _COMPOSITOR_HINT_SHOWN = True
                print(
                    'Windie: оконный менеджер не разрешает менять размер окна. '
                    'Добавьте правило для class "windie" (см. README), иначе '
                    'механика сжатия/расширения окна отключена.',
                    file=sys.stderr,
                )
    else:
        _resize_mismatch = 0

    # Ориентируемся на фактический размер, а не на запрошенный.
    WINDOW_WIDTH, WINDOW_HEIGHT = actual
    return screen


def quit_game():
    """Корректное завершение: вернуть курсор, отпустить захват и закрыть pygame."""
    try:
        pygame.event.set_grab(False)
        pygame.mouse.set_visible(True)
    except pygame.error:
        pass
    pygame.quit()
    sys.exit(0)


def play_music(path, volume=0.5):
    """Запуск музыки; без звукового сервера игра продолжает работать."""
    try:
        pygame.mixer.music.load(path)
        pygame.mixer.music.set_volume(volume)
        pygame.mixer.music.play(loops=-1)
    except pygame.error:
        pass


# настройка pygame и окна
try:
    pygame.mixer.pre_init()
    pygame.mixer.init()
except pygame.error:
    pass
pygame.init()
pygame.display.set_caption("Windie")

font = load_font(24)
try:
    screen = set_display_size(WINDOW_WIDTH, WINDOW_HEIGHT)
except pygame.error:
    # Нативный Wayland недоступен — откатываемся на XWayland.
    if os.environ.get('SDL_VIDEODRIVER') == 'wayland':
        os.environ['SDL_VIDEODRIVER'] = 'x11'
        pygame.display.quit()
        pygame.display.init()
        screen = set_display_size(WINDOW_WIDTH, WINDOW_HEIGHT)
    else:
        raise
# Оконный менеджер мог сам выбрать размер окна (например, Hyprland tile-ит его).
_sync_window_size((WINDOW_WIDTH, WINDOW_HEIGHT))

if RESIZE_SUPPORTED and _SDL2Window is not None:
    try:
        with warnings.catch_warnings():
            warnings.simplefilter('ignore', DeprecationWarning)
            _window = _SDL2Window.from_display_module()
    except (pygame.error, AttributeError):
        _window = None

# Запоминаем положение и центр окна: при сжатии объекты должны оставаться
# на тех же местах экрана.
_initialize_geometry()

clock = pygame.time.Clock()
try:
    pygame.event.set_grab(True)
except pygame.error:
    pass

DESKTOP_WIDTH, DESKTOP_HEIGHT = get_desktop_size()

sprite_image_main = pygame.image.load(asset_path('pic', '1_rang_enemy.png'))
sprite_image_main = pygame.transform.scale(sprite_image_main, (50, 50))
sprite_image_shoot = pygame.image.load(asset_path('pic', '3_rang_enemy.png'))
sprite_image_shoot = pygame.transform.scale(sprite_image_shoot, (50, 50))
sprite_image_fast = pygame.image.load(asset_path('pic', '2_rang_enemy.png'))
sprite_image_fast = pygame.transform.scale(sprite_image_fast, (50, 50))
sprite_image_player = pygame.image.load(asset_path('pic', 'player1.png'))
sprite_image_player = pygame.transform.scale(sprite_image_player, (50, 50))
sprite_image_enemy_bullet = pygame.image.load(asset_path('pic', 'bullet_for_enemy.png'))
sprite_image_enemy_bullet = pygame.transform.scale(sprite_image_enemy_bullet, (100, 100))

speed_up_pic = pygame.transform.scale(pygame.image.load(asset_path('pic', 'bust speed.png')), (200, 300))
health_up_pic = pygame.transform.scale(pygame.image.load(asset_path('pic', 'add health.png')), (200, 300))
max_health_pic = pygame.transform.scale(pygame.image.load(asset_path('pic', 'max health.png')), (200, 300))
show_health_bar_pic = pygame.transform.scale(pygame.image.load(asset_path('pic', 'show heath bar.png')),
                                             (200, 300))
chance_to_spawn_a_shooting_enemy_pic = pygame.transform.scale(
    pygame.image.load(asset_path('pic', 'chance shoot.png')), (200, 300))
shrink_up_pic = pygame.transform.scale(pygame.image.load(asset_path('pic', 'wall push.png')), (200, 300))
moment_push_pic = pygame.transform.scale(pygame.image.load(asset_path('pic', 'moment push.png')), (200, 300))
damaged_up_pic = pygame.transform.scale(pygame.image.load(asset_path('pic', 'damage.png')), (200, 300))
fire_rate_up_pic = pygame.transform.scale(pygame.image.load(asset_path('pic', 'fire rate.png')), (200, 300))
shoot_through_pic = pygame.transform.scale(pygame.image.load(asset_path('pic', 'shot throught.png')), (200, 300))
kill_all_enemies_pic = pygame.transform.scale(pygame.image.load(asset_path('pic', 'kill all.png')), (200, 300))


class Player:
    """сам персонаж и прикладные к нему ментоды"""

    def __init__(self, x, y):
        self.x = x
        self.y = y
        self.bullets = []  # список пулей игрока
        self.last_shot_time = pygame.time.get_ticks()
        self.damage = 1  # урон
        self.shoot_cooldown = 500
        self.radius = 25
        self.health = 10
        self.max_health = 10  # максимальное здоровье
        self.invulnerable_time = 0  # Время бессмертия
        self.invulnerable_duration = 1000  # 1 секунда бессмертия
        self.SHRINK_AMOUNT = 50  # на сколько пикселей увеличивать окно
        self.show_health_bar = False  # По умолчанию полоска здоровья скрыта

    def draw_health_bar(self):
        """Отрисовка полоски здоровья игрока."""
        if self.show_health_bar:
            bar_width = 200
            bar_height = 20
            health_ratio = max(0.0, min(1.0, self.health / self.max_health))
            current_width = int(bar_width * health_ratio)
            pygame.draw.rect(screen, HEALTH_BAR_COLOR, (10, 10, current_width, bar_height))
            pygame.draw.rect(screen, WHITE, (10, 10, bar_width, bar_height), 2)

    def draw(self, counter_text, counter_x, counter_y):
        """Отрисовка персонажа на холсте."""
        # Мигаем только спрайтом игрока; пули и счётчик должны оставаться видимыми.
        blink = self.invulnerable_time > 0 and (pygame.time.get_ticks() // 100) % 2 == 0
        if not blink:
            screen.blit(sprite_image_player, (self.x - self.radius, self.y - self.radius))
        screen.blit(counter_text, (counter_x, counter_y))
        for bullet in self.bullets:
            bullet.draw()

    def move(self, dx, dy):
        """Изменение координат. Выполняет перемещение персонажа по экрану."""
        self.x += dx
        self.y += dy

        # Ограничение движения в пределах окна
        self.x = max(self.radius, min(self.x, WINDOW_WIDTH - self.radius))
        self.y = max(self.radius, min(self.y, WINDOW_HEIGHT - self.radius))

    def shoot(self):
        """Создание и отрисовка пули."""
        current_time = pygame.time.get_ticks()
        if current_time - self.last_shot_time >= self.shoot_cooldown:
            bullet = Bullet(self.x, self.y)
            cursor_x, cursor_y = pygame.mouse.get_pos()
            bullet.set_velocity_towards_cursor(cursor_x, cursor_y)
            self.bullets.append(bullet)
            self.last_shot_time = current_time

    def update_bullets(self):
        """Обработка соприкосновения пули с границей экрана."""
        for bullet in self.bullets[:]:
            bullet.update()
            if bullet.is_outside_screen():
                self.bullets.remove(bullet)
                if not RESIZE_SUPPORTED:
                    # Оконный менеджер не даёт менять размер — просто убираем пулю.
                    continue
                new_width = WINDOW_WIDTH
                new_height = WINDOW_HEIGHT

                # Расширение окна вправо
                if bullet.x >= WINDOW_WIDTH:
                    new_width = min(WINDOW_WIDTH + self.SHRINK_AMOUNT, DESKTOP_WIDTH - 30)

                # Расширение окна вниз
                elif bullet.y >= WINDOW_HEIGHT:
                    new_height = min(WINDOW_HEIGHT + self.SHRINK_AMOUNT, DESKTOP_HEIGHT - 60)

                if new_width != WINDOW_WIDTH or new_height != WINDOW_HEIGHT:
                    set_game_window_size(new_width, new_height)

    def take_damage(self, amount):
        """Уменьшение здоровья игрока при получении урона от врага"""
        if self.invulnerable_time <= 0:  # Проверка на бессмертие
            self.health = max(0, self.health - amount)
            if self.health <= 0:
                game_over()
            self.invulnerable_time = self.invulnerable_duration  # Установка времени бессмертия

    def update(self):
        """Обновление состояния игрока."""
        if self.invulnerable_time > 0:
            self.invulnerable_time -= clock.get_time()  # Уменьшение времени бессмертия


class Bullet:
    """пуля игрока"""

    def __init__(self, x, y, speed=None):
        self.x = x
        self.y = y
        self.radius = 5
        self.speed = BULLET_SPEED if speed is None else speed
        self.dx = 0
        self.dy = -self.speed

    def draw(self):
        """Отрисовка пули на холсте."""
        pygame.draw.circle(screen, WHITE, (self.x, self.y), self.radius)

    def update(self):
        """Обновление положения пули на экране."""
        self.x += self.dx
        self.y += self.dy

    def is_outside_screen(self):
        """Проверка, вышла ли пуля за границы экрана."""
        return self.x < 0 or self.x > WINDOW_WIDTH or self.y < 0 or self.y > WINDOW_HEIGHT

    def set_velocity_towards_cursor(self, cursor_x, cursor_y, speed=None):
        """расчёт направления движения пули"""
        speed = self.speed if speed is None else speed
        dx = cursor_x - self.x
        dy = cursor_y - self.y
        angle = math.atan2(dy, dx)
        self.dx = math.cos(angle) * speed
        self.dy = math.sin(angle) * speed


class EnemyBullet(Bullet):
    """специальная пуля для врага."""

    def __init__(self, x, y):
        # Скорость вражеских пуль не должна зависеть от перка игрока.
        super().__init__(x, y, speed=ENEMY_BULLET_SPEED)

    def draw(self):
        """Отрисовка пули на холсте."""
        screen.blit(sprite_image_enemy_bullet, (self.x - 50, self.y - 50))


class Enemy:
    """классический враг.
    просто двигается на игрока и наносит урон после сопрокосновения"""

    def __init__(self, x, y, health):
        self.x = x
        self.y = y
        self.radius = 20
        self.health = health
        self.max_health = health
        self.mass = (health // 2) + (health % 2)
        self.speed = 2  # Скорость обычного врага

    def draw(self):
        """отрисовка"""
        screen.blit(sprite_image_main, (self.x - 25, self.y - 25))
        self.draw_health_bar()

    def draw_health_bar(self):
        """Отображение полоски здоровья врага."""
        if player.show_health_bar:
            bar_width = 40
            bar_height = 5
            health_ratio = max(0.0, min(1.0, self.health / self.max_health))
            current_width = int(bar_width * health_ratio)
            bar_x = self.x - bar_width // 2
            bar_y = self.y - self.radius - 10
            pygame.draw.rect(screen, RED, (bar_x, bar_y, current_width, bar_height))
            pygame.draw.rect(screen, WHITE, (bar_x, bar_y, bar_width, bar_height), 1)

    def update(self):
        """Движение врага к игроку."""
        dx = player.x - self.x
        dy = player.y - self.y
        distance = math.sqrt(dx ** 2 + dy ** 2)
        if distance > 0:
            dx /= distance  # Нормализация вектора
            dy /= distance
            self.x += dx * self.speed
            self.y += dy * self.speed

    def is_hit(self, bullet):
        """Проверка, попал ли враг в пулю."""
        distance = math.sqrt((self.x - bullet.x) ** 2 + (self.y - bullet.y) ** 2)
        return distance < self.radius + bullet.radius

    def is_colliding_with_player(self):
        """Проверка, столкнулся ли враг с игроком."""
        distance = math.sqrt((self.x - player.x) ** 2 + (self.y - player.y) ** 2)
        return distance < self.radius + player.radius


class ShootingEnemy(Enemy):
    """одна из разновидностей врагов.
    умеет стрелять"""

    def __init__(self, x, y, health):
        super().__init__(x, y, health)
        self.shoot_cooldown = 2000  # Время между выстрелами
        self.last_shot_time = pygame.time.get_ticks()
        self.speed = 1  # скорость врага

    def update(self):
        # Если атрибут направления ещё не задан, определяем его по положению врага.
        if not hasattr(self, 'direction'):
            if self.y <= 0:
                self.direction = 'right'
            elif self.x >= WINDOW_WIDTH:
                self.direction = 'down'
            elif self.y >= WINDOW_HEIGHT:
                self.direction = 'left'
            elif self.x <= 0:
                self.direction = 'up'
            else:
                self.direction = 'right'

        # Движение по периметру окна
        if self.direction == 'right':
            self.x += self.speed
            if self.x >= WINDOW_WIDTH:
                self.x = WINDOW_WIDTH
                self.direction = 'down'
        elif self.direction == 'down':
            self.y += self.speed
            if self.y >= WINDOW_HEIGHT:
                self.y = WINDOW_HEIGHT
                self.direction = 'left'
        elif self.direction == 'left':
            self.x -= self.speed
            if self.x <= 0:
                self.x = 0
                self.direction = 'up'
        elif self.direction == 'up':
            self.y -= self.speed
            if self.y <= 0:
                self.y = 0
                self.direction = 'right'

        self.shoot()

    def draw(self):
        """отрисовка"""
        screen.blit(sprite_image_shoot, (self.x - 25, self.y - 25))
        self.draw_health_bar()

    def shoot(self):
        """Стрельба врагов. создаётся пуля, летящая по прямой"""
        current_time = pygame.time.get_ticks()
        if current_time - self.last_shot_time >= self.shoot_cooldown:
            bullet = EnemyBullet(self.x, self.y)
            bullet.set_velocity_towards_cursor(player.x, player.y)
            enemy_bullets.append(bullet)  # Добавление пули в список пуль врагов
            self.last_shot_time = current_time


class FastEnemy(Enemy):
    def __init__(self, x, y, health):
        super().__init__(x, y, health)
        self.ticks = 0
        self.dx = player.x - self.x + random.randint(-40, 40)
        self.dy = player.y - self.y + random.randint(-40, 40)
        self.speed = 3

    def update(self):
        """Движение врага к игроку."""
        if self.ticks < 100:
            self.dx = player.x - self.x + random.randint(-40, 40)
            self.dy = player.y - self.y + random.randint(-40, 40)
            distance = math.sqrt(self.dx ** 2 + self.dy ** 2)
            if distance > 0:
                self.dx /= distance  # Нормализация вектора
                self.dy /= distance
        if self.ticks >= 100:
            self.x += self.dx * self.speed
            self.y += self.dy * self.speed
            if self.ticks == 200:
                self.ticks = 0
        self.ticks += 1

    def draw(self):
        """отрисовка"""
        screen.blit(sprite_image_fast, (self.x - 25, self.y - 25))
        self.draw_health_bar()


class Point:
    """объект, выпадающий после нейтрализации врага.
    при соприконовении с игроком пропадает и зачисляется на счёт"""

    def __init__(self, mass, x, y):
        """Создание нового поинта. вычисление его размера по количеству добавляемых очков"""
        self.speed = 1.1
        self.radius = mass + 2
        self.x = x
        self.y = y
        self.color = (128, 0, 128)

    def draw(self):
        """отрисовка."""
        pygame.draw.circle(screen, self.color, (self.x, self.y), self.radius)

    def is_hit(self):
        """Проверка, попал ли игрок в поинт."""
        distance = math.sqrt((self.x - player.x) ** 2 + (self.y - player.y) ** 2)
        return distance < self.radius + player.radius

    def update(self):
        """Обновление движения поинтов.
        Если расстояние до игрока меньше порога, скорость притяжения увеличивается."""
        dx = player.x - self.x
        dy = player.y - self.y
        distance = math.sqrt(dx ** 2 + dy ** 2)
        if distance > 0:
            dx_norm = dx / distance
            dy_norm = dy / distance
            # Если поинт находится на небольшом расстоянии от игрока,
            # увеличиваем скорость притяжения (коэффициент можно настроить, например, 3)
            if distance < 100:
                attraction_speed = self.speed * 3
            else:
                attraction_speed = self.speed
            self.x += dx_norm * attraction_speed
            self.y += dy_norm * attraction_speed


class Perk:
    def __init__(self, name, base_cost, effect, pic):
        self.name = name
        self.base_cost = base_cost  # стоимость перка
        self.cost = base_cost  # текущая стоимость
        self.effect = effect
        self.purchased = 0
        self.maxed = False  # True, когда перк больше не нужно предлагать
        self.picture = pic

    def purchase(self):
        """Применяет эффект перка, увеличивает счётчик покупок и пересчитывает стоимость."""
        if self.maxed:
            return
        self.effect()
        self.purchased += 1
        self.cost = int(self.base_cost * (1.5 ** self.purchased))  # цена увеличивается в 1,5 раза после покупки перка


def health_plus():
    player.health = min(player.health + 20, player.max_health)


def health_limit():
    player.max_health += 20
    player.health += 20


def health_bar():
    player.show_health_bar = True


def chance_to_spawn_a_shooting_enemy():
    global Chance_to_spawn_a_shooting_enemy
    if Chance_to_spawn_a_shooting_enemy > 0.02:
        Chance_to_spawn_a_shooting_enemy -= 0.02


def reset_win_scale():
    # Размер применяется после закрытия меню, чтобы не ломать его отрисовку.
    global WINDOW_WIDTH, WINDOW_HEIGHT
    if not RESIZE_SUPPORTED:
        return
    WINDOW_WIDTH = max(100, min(WINDOW_WIDTH + 500, DESKTOP_WIDTH - 30))
    WINDOW_HEIGHT = max(100, min(WINDOW_HEIGHT + 500, DESKTOP_HEIGHT - 60))


def kill_all_enemies():
    enemies.clear()
    enemy_bullets.clear()


def bust_speed():
    global BULLET_SPEED
    BULLET_SPEED += 2


def bust_shrink_amount():
    player.SHRINK_AMOUNT = min(200, player.SHRINK_AMOUNT + 5)


def bust_damage():
    player.damage += 1


def bust_shoot_cooldown():
    player.shoot_cooldown = max(100, player.shoot_cooldown - 20)


def chance_to_break_through():
    global Chance_to_break_through
    if Chance_to_break_through != 1:
        Chance_to_break_through += 0.1


perks = [
    Perk("Cкорость пули", 10, bust_speed, speed_up_pic),
    Perk("Востановление", 15, health_plus, health_up_pic),
    Perk("Лимит здоровья", 20, health_limit, max_health_pic),
    Perk("Полоска здоровья", 50, health_bar, show_health_bar_pic),
    Perk("Меньше стрелков", 10, chance_to_spawn_a_shooting_enemy, chance_to_spawn_a_shooting_enemy_pic),
    Perk("Сдвиг окна", 20, bust_shrink_amount, shrink_up_pic),
    Perk("Увеличить окно", 50, reset_win_scale, moment_push_pic),
    Perk("увеличение урона", 15, bust_damage, damaged_up_pic),
    Perk("Частота выстрелов", 15, bust_shoot_cooldown, fire_rate_up_pic),
    Perk("Пробить насквозь", 20, chance_to_break_through, shoot_through_pic),
    Perk("Убить всех врагов", 50, kill_all_enemies, kill_all_enemies_pic)]


if not RESIZE_SUPPORTED:
    # Без правила Hyprland окно нельзя ни сжать, ни расширить — эти перки
    # не смогут сработать, поэтому не предлагаем их игроку.
    for _perk in perks:
        if _perk.name in ("Сдвиг окна", "Увеличить окно"):
            _perk.maxed = True
    del _perk


def available_perks():
    """Перки, которые ещё можно предлагать игроку."""
    resize_perks = ("Сдвиг окна", "Увеличить окно")
    return [
        p for p in perks
        if not p.maxed and (RESIZE_SUPPORTED or p.name not in resize_perks)
    ]


def pick_random_perks(count=3):
    pool = available_perks()
    if not pool:
        return []
    return random.sample(pool, min(count, len(pool)))


class PerksMenu:
    """Меню перков. При запуске случайным образом предлагается 3 перка.
    Каждый перк имеет свою стоимость, и при повторной покупке его цена увеличивается."""

    def __init__(self):
        self.font = font
        self.font_perks = load_font(16)
        # Случайным образом выбираем 3 различных перка из доступных
        self.options = pick_random_perks(3)

    def _mark_maxed(self, perk):
        """Помечает перк, который больше нельзя улучшать."""
        if perk.name == "Полоска здоровья":
            perk.maxed = True
        elif perk.name == "Сдвиг окна" and player.SHRINK_AMOUNT >= 200:
            perk.maxed = True
        elif perk.name == "Частота выстрелов" and player.shoot_cooldown <= 100:
            perk.maxed = True

    def _next_perk(self, current):
        pool = available_perks()
        if not pool:
            return current
        return random.choice(pool)

    def run(self):
        global COUNT_OF_POINTS
        menu_active = True
        message = ""  # на случай если поинтов не хватит
        first_press_time = pygame.time.get_ticks()
        first_press_time_r = pygame.time.get_ticks()
        set_menu_window()
        crosshair_image = pygame.Surface((20, 20), pygame.SRCALPHA)
        pygame.draw.line(crosshair_image, WHITE, (10, 0), (10, 20), 2)
        pygame.draw.line(crosshair_image, WHITE, (0, 10), (20, 10), 2)
        pygame.mouse.set_visible(False)

        while menu_active:
            _refresh_geometry_baseline()
            menu_screen = pygame.display.get_surface()
            if menu_screen is None:  # окно могли закрыть/потерять поверхность
                menu_screen = set_menu_window()
            events = pygame.event.get()
            update_pressed_keys(events)
            resized = False
            for event in events:
                if event.type == pygame.QUIT:
                    quit_game()
                if event.type == pygame.VIDEORESIZE:
                    menu_screen = pygame.display.get_surface()
                    resized = True
            if resized:
                _sync_geometry(shift=True, update_center=True)

            mw, mh = menu_screen.get_size()
            menu_screen.fill(BLACK)
            # Заголовок меню и инструкция
            title_text = self.font.render("Меню перков", True, WHITE)
            menu_screen.blit(title_text, (mw // 2 - title_text.get_width() // 2, 20))
            back_text = self.font.render("Нажмите [пробел] для выхода", True, WHITE)
            menu_screen.blit(back_text, (mw // 2 - back_text.get_width() // 2, mh - 40))
            restock_text = self.font.render("Нажмите [r], чтобы сменить перки (10)", True, WHITE)
            menu_screen.blit(restock_text, (mw // 2 - restock_text.get_width() // 2, mh - 70))

            # Раскладываем перки по колонкам, не выходя за границы окна
            pic_y = max(70, mh // 2 - 300)
            count = max(1, len(self.options))
            slot_w = mw // count
            for i, perk in enumerate(self.options):
                picture = perk.picture
                pic_x = slot_w * i + (slot_w - picture.get_width()) // 2
                menu_screen.blit(picture, (pic_x, pic_y))
                option_text = self.font_perks.render(f"{i + 1}. {perk.name} - {perk.cost}", True, WHITE)
                text_x = slot_w * i + (slot_w - option_text.get_width()) // 2
                menu_screen.blit(option_text, (text_x, pic_y + picture.get_height() + 10))

            # Вывод сообщения
            if message:
                msg_text = self.font.render(message, True, RED)
                menu_screen.blit(msg_text, (mw // 2 - msg_text.get_width() // 2, pic_y + 350))

            # Прицел вместо системного курсора
            cursor_x, cursor_y = pygame.mouse.get_pos()
            cursor_x = max(0, min(cursor_x, mw))
            cursor_y = max(0, min(cursor_y, mh))
            menu_screen.blit(crosshair_image, (cursor_x - 10, cursor_y - 10))

            pygame.display.update()
            clock.tick(15)
            keys = keys_pressed_this_frame(events)
            if pygame.KSCAN_SPACE in keys:
                last_press_time = pygame.time.get_ticks()
                if last_press_time - first_press_time > 400:
                    menu_active = False

            if pygame.KSCAN_R in keys:
                last_press_time_r = pygame.time.get_ticks()
                if last_press_time_r - first_press_time_r > 400:
                    first_press_time_r = last_press_time_r
                    if COUNT_OF_POINTS >= 10:
                        COUNT_OF_POINTS -= 10
                        self.options = pick_random_perks(3)
                        message = ""
                    else:
                        message = "Недостаточно поинтов для покупки!"

            # Обработка покупки перка
            for key_val, index in zip([pygame.KSCAN_1, pygame.KSCAN_2, pygame.KSCAN_3], range(len(self.options))):
                if key_val in keys:
                    selected_perk = self.options[index]
                    if selected_perk.maxed:
                        self.options[index] = self._next_perk(selected_perk)
                        message = ""
                    elif COUNT_OF_POINTS >= selected_perk.cost:
                        COUNT_OF_POINTS -= selected_perk.cost
                        selected_perk.purchase()
                        self._mark_maxed(selected_perk)
                        self.options[index] = self._next_perk(selected_perk)
                        message = ""
                    else:
                        message = "Недостаточно поинтов для покупки!"
                    pygame.time.delay(300)

        # Возвращаем игровое окно после меню
        set_game_window_size(WINDOW_WIDTH, WINDOW_HEIGHT)
        pygame.mouse.set_visible(False)


def game_loop():
    """Главный цикл программы со всеми обработчиками."""
    global points, COUNT_OF_POINTS
    global enemies, enemy_bullets  # Добавьте enemy_bullets в глобальные переменные
    global WINDOW_WIDTH, WINDOW_HEIGHT, screen
    global player, TOTAL_ENEMIES, SHRINK_INTERVAL, SPAWN_INTERVAL
    player = Player(WINDOW_WIDTH // 2, WINDOW_HEIGHT // 2)
    last_spawn_time = pygame.time.get_ticks()
    last_shrink_time = pygame.time.get_ticks()
    first_one = True

    # курсор(перекрестье)
    crosshair_image = pygame.Surface((20, 20), pygame.SRCALPHA)
    pygame.draw.line(crosshair_image, WHITE, (10, 0), (10, 20), 2)
    pygame.draw.line(crosshair_image, WHITE, (0, 10), (20, 10), 2)
    pygame.mouse.set_visible(False)

    # музыка в игре
    list_of_music = [asset_path('music', '01. Windowkiller.mp3'),
                     asset_path('music', '02. Windowframe.mp3'),
                     asset_path('music', 'Nitro_Fun_-_Cheat_Codes_VIP_64603577.mp3'),
                     asset_path('music', 'Le_Castle_Vania_-_Infinite_Ammo_64572038.mp3'),
                     asset_path('music', 'Styline_Tommie_Sunshine_-_BLACKOUT_Original_Mix_Original_Mix_66664034.mp3'),
                     asset_path('music', 'PRXSXNT_FXTURE_KXRAIN_-_CRUEL_78404168.mp3'),
                     asset_path('music', '03. Windowchill.mp3')
                     ]
    play_music(random.choice(list_of_music), volume=0.5)
    first_press_time = pygame.time.get_ticks()
    perks_menu = PerksMenu()

    while True:
        _refresh_geometry_baseline()
        events = pygame.event.get()
        update_pressed_keys(events)
        resized = False
        for event in events:
            if event.type == pygame.QUIT:
                quit_game()
            elif event.type == pygame.VIDEORESIZE:
                # Пользователь изменил размер окна вручную.
                WINDOW_WIDTH, WINDOW_HEIGHT = event.size
                screen = pygame.display.get_surface()
                resized = True
        if resized:
            _sync_geometry(shift=True, update_center=True)
        # обработка ввода
        if pygame.mouse.get_pressed()[0]:
            player.shoot()
        keys = pressed_scancodes
        if pygame.KSCAN_W in keys:
            player.move(0, -5)
        if pygame.KSCAN_S in keys:
            player.move(0, 5)
        if pygame.KSCAN_A in keys:
            player.move(-5, 0)
        if pygame.KSCAN_D in keys:
            player.move(5, 0)
        if pygame.KSCAN_SPACE in keys:
            last_press_time = pygame.time.get_ticks()
            if last_press_time - first_press_time > 400:
                perks_menu.run()
                first_press_time = pygame.time.get_ticks()
        if pygame.KSCAN_ESCAPE in keys:
            quit_game()

        # постепенное усложнение игры
        if TOTAL_ENEMIES > 0 and TOTAL_ENEMIES % 10 == 0 and first_one:
            SHRINK_INTERVAL = max(MIN_SHRINK_INTERVAL, SHRINK_INTERVAL - 5)
            SPAWN_INTERVAL = max(MIN_SPAWN_INTERVAL, SPAWN_INTERVAL - 100)
            first_one = False
        if TOTAL_ENEMIES == 1:
            SHRINK_INTERVAL = 75

        # Уменьшение экрана
        current_time = pygame.time.get_ticks()
        if RESIZE_SUPPORTED and current_time - last_shrink_time >= SHRINK_INTERVAL:
            last_shrink_time = current_time
            if WINDOW_WIDTH > 100 and WINDOW_HEIGHT > 100:
                set_game_window_size(WINDOW_WIDTH - 1, WINDOW_HEIGHT - 1)
                player.x = max(player.radius, min(player.x, WINDOW_WIDTH - player.radius))
                player.y = max(player.radius, min(player.y, WINDOW_HEIGHT - player.radius))

        # обновление состояний
        player.update_bullets()
        player.update()

        # поверхность могла измениться после ресайза окна
        current_surface = pygame.display.get_surface()
        if current_surface is not None:
            screen = current_surface
        screen.fill(BLACK)

        # счётчик поинтов
        counter_text = font.render(f"{COUNT_OF_POINTS}", True, (128, 0, 128))
        current_time = pygame.time.get_ticks()
        if current_time - last_spawn_time >= SPAWN_INTERVAL + random.randint(-200, 200):
            spawn_enemy()
            last_spawn_time = current_time

        # Обработка столкновений пуль игрока с врагами
        for enemy in enemies[:]:
            for bullet in player.bullets[:]:
                if enemy.is_hit(bullet):
                    if random.random() > Chance_to_break_through:
                        player.bullets.remove(bullet)
                    if enemy.health - player.damage <= 0:
                        enemies.remove(enemy)
                        TOTAL_ENEMIES += 1
                        first_one = True
                        if TOTAL_ENEMIES == 1:
                            SPAWN_INTERVAL = 2000
                        points.append(Point(enemy.mass + random.randint(0, 1), enemy.x, enemy.y))
                        break
                    else:
                        enemy.health -= player.damage
                        break
            enemy.draw()

            enemy.update()  # Обновляем врагов, чтобы они двигались к игроку
            if enemy.is_colliding_with_player():
                player.take_damage(10)

        # Обработка столкновений пуль врагов с игроком
        for bullet in enemy_bullets[:]:
            bullet.update()
            if bullet.is_outside_screen():
                enemy_bullets.remove(bullet)
                continue
            if (player.x + player.radius > bullet.x > player.x - player.radius
                    and player.y + player.radius > bullet.y > player.y - player.radius):
                player.take_damage(5)
                enemy_bullets.remove(bullet)
                continue
            bullet.draw()

        # обработка подбора поинта
        for point in points[:]:
            if point.is_hit():
                points.remove(point)
                COUNT_OF_POINTS += point.radius - 2
                continue  # переходим к следующему поинту, чтобы не обновлять уже удалённый объект
            point.update()
            point.draw()

        counter_x = WINDOW_WIDTH - 100
        counter_y = 10
        player.draw(counter_text, counter_x, counter_y)
        cursor_x, cursor_y = pygame.mouse.get_pos()  # Получаем позицию курсора мыши
        screen.blit(crosshair_image,
                    (cursor_x - 10, cursor_y - 10))  # Отрисовываем перекрестие прицела и Центрируем перекрестие

        if player.show_health_bar:
            player.draw_health_bar()
        pygame.display.update()
        clock.tick(30)


def spawn_enemy():
    """функция для спавна врагов"""
    # рандомный выбор места спавна врага
    side = random.choice(['top', 'bottom', 'left', 'right'])
    if side == 'top':
        x = random.randint(0, WINDOW_WIDTH)
        y = 0
    elif side == 'bottom':
        x = random.randint(0, WINDOW_WIDTH)
        y = WINDOW_HEIGHT
    elif side == 'left':
        x = 0
        y = random.randint(0, WINDOW_HEIGHT)
    else:  # 'right'
        x = WINDOW_WIDTH
        y = random.randint(0, WINDOW_HEIGHT)

    table_of_enemys_type = [[Enemy, 1, 0, 2],
                            [ShootingEnemy, Chance_to_spawn_a_shooting_enemy, 25, 6],
                            [FastEnemy, Chance_to_spawn_a_fast_enemy, 50, 8]]

    sorted_table = sorted(table_of_enemys_type, key = lambda x: x[2])
    for enemy_type, spawn_chance, kill_count, xp in reversed(sorted_table):
        if random.random() <= spawn_chance:
            if TOTAL_ENEMIES >= kill_count:
                enemies.append(enemy_type(x, y, xp))


def game_over():
    # наполнение окна окончания игры
    global screen
    showing_window = True
    game_over_text = font.render("игра окончена", True, WHITE)
    press_f_to_respect = font.render("Нажмите [пробел] для завершения", True, WHITE)
    score = font.render(f"Ваш счёт: {TOTAL_ENEMIES * pygame.time.get_ticks() // 10000}", True, WHITE)
    try:
        pygame.mixer.music.stop()
    except pygame.error:
        pass
    play_music(asset_path('music', 'mixkit-game-level-music-689.wav'))
    set_menu_window()
    screen = pygame.display.get_surface()
    pygame.mouse.set_visible(True)

    while showing_window:
        _refresh_geometry_baseline()
        events = pygame.event.get()
        update_pressed_keys(events)
        resized = False
        for event in events:
            if event.type == pygame.QUIT:
                quit_game()
            if event.type == pygame.KEYDOWN and event.scancode == pygame.KSCAN_SPACE:
                quit_game()
            if event.type == pygame.VIDEORESIZE:
                screen = pygame.display.get_surface()
                resized = True
        if resized:
            _sync_geometry(shift=True, update_center=True)

        # отображение
        current_surface = pygame.display.get_surface()
        if current_surface is not None:
            screen = current_surface
        width, height = screen.get_size()
        screen.fill(BLACK)
        screen.blit(game_over_text, (width // 2 - game_over_text.get_width() // 2,
                                     height // 2 - 50))
        screen.blit(press_f_to_respect, (width // 2 - press_f_to_respect.get_width() // 2,
                                         height // 2 + 50))
        screen.blit(score, (width // 2 - score.get_width() // 2, height // 2 + 100))

        # обработка ввода
        keys = keys_pressed_this_frame(events)
        if pygame.KSCAN_F in keys:
            game_over_text = font.render("спасибо за респект", True, WHITE)
        pygame.display.update()
        clock.tick(30)


if __name__ == '__main__':
    game_loop()
