"""Pytest configuration for 005_majorana/code/tests."""

from __future__ import annotations

from pathlib import Path
import sys

_CODE_DIR = str(Path(__file__).resolve().parents[1])
if _CODE_DIR not in sys.path:
    sys.path.insert(0, _CODE_DIR)
