"""Omega Engine package.

Child directories without ``__init__.py`` stay namespace packages.
AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.machinery
import sys
from pathlib import Path

_ROOT = Path(__file__).resolve().parent
_PARENT = "anomalon.omega_engine"


class _NamespaceChildFinder:
    """Expose direct children that are not regular packages."""

    def find_spec(self, fullname: str, path: object, target: object = None) -> importlib.machinery.ModuleSpec | None:
        parent, separator, name = fullname.rpartition(".")
        if separator != "." or parent != _PARENT or not name.isidentifier():
            return None
        candidate = _ROOT / name
        if not candidate.is_dir() or (candidate / "__init__.py").is_file():
            return None
        spec = importlib.machinery.ModuleSpec(fullname, None, is_package=True)
        spec.submodule_search_locations = [str(candidate)]
        return spec


sys.meta_path.append(_NamespaceChildFinder())
