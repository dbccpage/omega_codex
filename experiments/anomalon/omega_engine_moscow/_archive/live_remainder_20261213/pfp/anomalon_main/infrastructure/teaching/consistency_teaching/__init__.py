"""Consistency Teaching Infrastructure Package.

AuthorityEffect: None.
"""

from __future__ import annotations

from importlib import import_module
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from . import conditions, host, tasks

_EXPORTS: dict[str, tuple[str, str | None]] = {
    "conditions": (".conditions", None),
    "host": (".host", None),
    "tasks": (".tasks", None),
}

__all__ = ["conditions", "host", "tasks"]


def __getattr__(name: str) -> Any:
    if name not in _EXPORTS:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    module_name, attribute = _EXPORTS[name]
    module = import_module(module_name, __name__)
    value = getattr(module, attribute) if attribute is not None else module
    globals()[name] = value
    return value


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
