"""The Alpha Engine — independent reference harness.

Proposal cannot change state. Evaluation cannot authorize. A granted
license is a recorded License; a denied license returns None and does
not write node.license. Tied branches are retained. Uncheckable claims
are refused.

AuthorityEffect: None.
"""

from __future__ import annotations

from importlib import import_module
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from . import (
        candidates,
        claim_gate,
        custody,
        engine,
        gates,
        grades,
        iso,
        kernel,
        ledger,
        observe,
        refusal,
    )

_EXPORTS: dict[str, tuple[str, str | None]] = {
    "candidates": (".candidates", None),
    "claim_gate": (".claim_gate", None),
    "custody": (".custody", None),
    "engine": (".engine", None),
    "gates": (".gates", None),
    "grades": (".grades", None),
    "iso": (".iso", None),
    "kernel": (".kernel", None),
    "ledger": (".ledger", None),
    "observe": (".observe", None),
    "refusal": (".refusal", None),
}

__all__ = [
    "candidates",
    "claim_gate",
    "custody",
    "engine",
    "gates",
    "grades",
    "iso",
    "kernel",
    "ledger",
    "observe",
    "refusal",
]

__version__ = "0.1.0"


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
