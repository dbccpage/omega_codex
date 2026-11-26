"""Entrypoints layer (plotting and notebook runner scripts).

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.entrypoints.claim_vs_reality import generate_claim_vs_reality_plots
from gr_l1.entrypoints.run_notebook import main as run_notebook_main

__all__ = ["generate_claim_vs_reality_plots", "run_notebook_main"]
