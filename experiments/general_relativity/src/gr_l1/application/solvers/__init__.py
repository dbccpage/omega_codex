"""Application-layer LP and dual-witness solvers package.

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.application.solvers.degree2_dual_witness import (
    Degree2DualCertifiedL1Solver,
    Degree2L1QuotientResult,
    compute_degree2_l1_quotient_with_dual_witness,
)
from gr_l1.application.solvers.degree_generic_residual import (
    ResidualReport,
    evaluate_residual,
    evaluate_residual_on_network,
    residual_triple_for_lift,
    simplex_permutation_sign,
)
from gr_l1.application.solvers.dual_witness import (
    DualCertifiedL1Solver,
    L1QuotientResult,
    compute_l1_quotient_with_dual_witness,
)
from gr_l1.application.solvers.network_lp import (
    GaugeFixResult,
    multi_cycle_l1_joint,
    residual_after_gauge_fix,
    residual_c2_after_gauge_fix,
    vector_residual_after_gauge_fix,
)
from gr_l1.application.solvers.phi_l1_lp import solve_dual, solve_phi

__all__ = [
    "Degree2DualCertifiedL1Solver",
    "Degree2L1QuotientResult",
    "DualCertifiedL1Solver",
    "GaugeFixResult",
    "L1QuotientResult",
    "ResidualReport",
    "compute_degree2_l1_quotient_with_dual_witness",
    "compute_l1_quotient_with_dual_witness",
    "evaluate_residual",
    "evaluate_residual_on_network",
    "multi_cycle_l1_joint",
    "residual_after_gauge_fix",
    "residual_c2_after_gauge_fix",
    "residual_triple_for_lift",
    "simplex_permutation_sign",
    "solve_dual",
    "solve_phi",
    "vector_residual_after_gauge_fix",
]
