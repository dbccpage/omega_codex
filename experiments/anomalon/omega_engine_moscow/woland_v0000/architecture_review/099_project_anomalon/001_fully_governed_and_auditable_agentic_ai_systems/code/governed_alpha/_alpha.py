"""Load GAP-006 ``alpha_engine`` from its sibling package by file path.

The GAP-006 root is never put on ``sys.path``: it ships a ``code/`` package that
would shadow the standard-library ``code`` module (``pdb`` imports it). A module
already registered as ``alpha_engine`` from anywhere else is refused.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util
import os
import sys
from pathlib import Path
from types import ModuleType

PROGRAM_ROOT = Path(__file__).resolve().parents[3]
ALPHA_ROOT = PROGRAM_ROOT / "000_the_alpha_engine_replayable_harness"
ALPHA_PACKAGE = ALPHA_ROOT / "alpha_engine"


def _same_file(a: str, b: Path) -> bool:
    try:
        return os.path.samefile(a, b)
    except OSError:
        return False


def load_alpha_engine() -> ModuleType:
    init = ALPHA_PACKAGE / "__init__.py"
    existing = sys.modules.get("alpha_engine")
    if existing is not None:
        origin = getattr(existing, "__file__", None)
        if origin is None or not _same_file(origin, init):
            raise ImportError(
                f"alpha_engine is already imported from {origin!r}; GAP-007 requires {init}"
            )
        return existing
    if not init.is_file():
        raise ImportError(f"GAP-006 alpha_engine not found at {ALPHA_PACKAGE}")
    spec = importlib.util.spec_from_file_location(
        "alpha_engine", init, submodule_search_locations=[str(ALPHA_PACKAGE)]
    )
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot build an import spec for {init}")
    module = importlib.util.module_from_spec(spec)
    sys.modules["alpha_engine"] = module
    try:
        spec.loader.exec_module(module)
    except BaseException:
        for name in [
            n for n in sys.modules if n == "alpha_engine" or n.startswith("alpha_engine.")
        ]:
            del sys.modules[name]
        raise
    return module
