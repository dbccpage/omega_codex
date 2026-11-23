"""GR-002 compatibility re-export of pure Regge Monte Carlo.

Canonical paper-local kernel: PO-021 `regge_monte_carlo.py`.
Engine BaseSolver adapter (if needed): `omega_engine/crates/solver/solv_regge_monte_carlo.py`.

AuthorityEffect: None.
"""

from __future__ import annotations

import sys
from pathlib import Path

_PO021_CODE = (
    Path(__file__).resolve().parents[3]
    / "004_projection_obstruction"
    / "021_dewitt_superspace_case_study"
    / "code"
)
if str(_PO021_CODE) not in sys.path:
    sys.path.insert(0, str(_PO021_CODE))

from regge_monte_carlo import (  # noqa: E402
    compute_hinge_action,
    run_regge_monte_carlo_simulation,
)

__all__ = [
    "compute_hinge_action",
    "run_regge_monte_carlo_simulation",
]
