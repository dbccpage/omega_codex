"""Pytest bootstrap for the ANA-200 Python suite.

The package `gr_l1` lives in `code/python`. If it is not installed
(`pip install -e atlas/ANA-200-SR-GR`), load it from there under its own name.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

_PACKAGE = Path(__file__).resolve().parents[1]

if importlib.util.find_spec("gr_l1") is None:
    _spec = importlib.util.spec_from_file_location(
        "gr_l1", _PACKAGE / "__init__.py", submodule_search_locations=[str(_PACKAGE)]
    )
    assert _spec is not None and _spec.loader is not None
    _module = importlib.util.module_from_spec(_spec)
    sys.modules["gr_l1"] = _module
    _spec.loader.exec_module(_module)
