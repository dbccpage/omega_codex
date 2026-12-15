"""Collect the v1 harness only when its Python package is in this checkout."""

from __future__ import annotations

from pathlib import Path

import pytest

_ENGINE = Path(__file__).resolve().parents[1] / "engine"
if not (_ENGINE / "canon.py").is_file() and not (_ENGINE / "canon" / "__init__.py").is_file():
    pytest.skip(
        "level-engine v1 package engine.canon is not in this checkout",
        allow_module_level=True,
    )
