"""Quarantined historical ansatz adapters package.

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.infrastructure.legacy_quarantine.gauge_higgs_susy_derivation import (
    GaugeHiggsSUSYResult,
    HiggsPotentialDerivation,
    IdentityWitness,
    Refusal,
    SimplicialChainBoundary,
    derive_higgs_potential,
    derive_simplicial_gauge_group,
    run_full_gauge_higgs_susy_derivation,
)
from gr_l1.infrastructure.legacy_quarantine.gauge_higgs_susy_derivation import (
    compute_susy_saturation_scale as historical_susy_scale,
)
from gr_l1.infrastructure.legacy_quarantine.gauge_higgs_susy_solver import (
    GaugeHiggsSUSYSolverAdapter,
)
from gr_l1.infrastructure.legacy_quarantine.regge_susy_saturation_solver import (
    ReggeSUSYSaturationSolverAdapter,
    compute_4d_regge_immirzi_action_and_deficit,
    compute_primitive_difference_quotient,
    compute_susy_saturation_scale,
)
from gr_l1.infrastructure.legacy_quarantine.solver import (
    BaseSolver,
    CheckedOutput,
    SolverCertificate,
    SolverInput,
    SolverOutput,
    create_solver,
    list_available_solvers,
    register_solver,
)

__all__ = [
    "BaseSolver",
    "CheckedOutput",
    "GaugeHiggsSUSYResult",
    "GaugeHiggsSUSYSolverAdapter",
    "HiggsPotentialDerivation",
    "IdentityWitness",
    "Refusal",
    "ReggeSUSYSaturationSolverAdapter",
    "SimplicialChainBoundary",
    "SolverCertificate",
    "SolverInput",
    "SolverOutput",
    "compute_4d_regge_immirzi_action_and_deficit",
    "compute_primitive_difference_quotient",
    "compute_susy_saturation_scale",
    "create_solver",
    "derive_higgs_potential",
    "derive_simplicial_gauge_group",
    "historical_susy_scale",
    "list_available_solvers",
    "register_solver",
    "run_full_gauge_higgs_susy_derivation",
]
