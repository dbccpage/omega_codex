"""Application-layer Regge calculus and discrete WDW constraints package.

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.application.regge.l1_regge import (
    compute_3d_regge_action_minimization,
    compute_4d_barbero_immirzi_regge_action,
    compute_regge_valency_deficit,
)
from gr_l1.application.regge.wdw_constraint import (
    CauchySlice3D,
    DiscreteWDWConstraintSystem,
    build_hamiltonian_scalar_constraint,
    build_joint_constraint_system,
    build_momentum_vector_constraint,
    build_total_constraint_cochain,
    compute_discrete_scalar_curvature,
    solve_joint_wdw_constraints,
)

__all__ = [
    "CauchySlice3D",
    "DiscreteWDWConstraintSystem",
    "build_hamiltonian_scalar_constraint",
    "build_joint_constraint_system",
    "build_momentum_vector_constraint",
    "build_total_constraint_cochain",
    "compute_3d_regge_action_minimization",
    "compute_4d_barbero_immirzi_regge_action",
    "compute_discrete_scalar_curvature",
    "compute_regge_valency_deficit",
    "solve_joint_wdw_constraints",
]
