#!/usr/bin/env bash
# Запуск Windie на Linux (Wayland / Hyprland).
# При первом запуске создаёт .venv и ставит зависимости.
set -euo pipefail

cd "$(dirname "$0")"

if [ ! -x .venv/bin/python ]; then
    python3 -m venv .venv
fi

if ! .venv/bin/python -c "import pygame" >/dev/null 2>&1; then
    .venv/bin/python -m pip install --upgrade pip
    .venv/bin/python -m pip install -r requirements.txt
fi

exec .venv/bin/python main.py "$@"
