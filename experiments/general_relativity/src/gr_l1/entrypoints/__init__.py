"""Entrypoints layer (plotting and notebook runner scripts).

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any


def __getattr__(name: str) -> Any:
    """Lazily load entrypoints so non-plotting tools do not require matplotlib."""
    if name == "generate_claim_vs_reality_plots":
        from gr_l1.entrypoints.claim_vs_reality import generate_claim_vs_reality_plots

        return generate_claim_vs_reality_plots
    if name == "run_notebook_main":
        from gr_l1.entrypoints.run_notebook import main as run_notebook_main

        return run_notebook_main
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


__all__ = ["generate_claim_vs_reality_plots", "run_notebook_main"]
