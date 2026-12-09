"""Release bounded context use cases.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

__all__ = [
    "generate_rc_receipt",
    "load_surfaces_map",
    "measure_surface",
    "verify_rc_receipt",
    "write_rc_receipt",
]


def __getattr__(name: str) -> Any:
    if name in __all__:
        import importlib

        mod = importlib.import_module("anomalon.omega_engine.operations.use_cases.release.rc_gate_receipt")
        return getattr(mod, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")

