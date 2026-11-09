"""Projection Obstruction Core Package.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from po.core import (
    Accepted,
    AuthorityEffect,
    GaussianRational,
    Outcome,
    RationalMatrix,
    RefusalCode,
    Refused,
    require_fraction,
    require_int,
    require_matrix,
    require_vector,
)
from po.simplicial import Simplex, SimplicialComplex
from po.dual_certifier import (
    DiagnosticTrichotomy,
    DualWitnessCertificate,
    classify_diagnostic_trichotomy,
    solve_exact_l1_lp,
    solve_projection_obstruction,
    verify_dual_witness_certificate,
)
from po.covering_edge import (
    CurvatureCochain,
    FinitePoset,
    compute_operator_cocycle_bianchi,
    evaluate_prime002_budget,
)
from po.higher_cell import HigherCellOperatorSpace
from po.caqd import (
    HamiltonianTraceDefectModel,
    QuantumCluster,
    ShortTimeDefectCertificate,
    adapt_cluster_partition,
    build_concrete_4x4_two_qubit_hamiltonian_model,
    build_concrete_two_site_hamiltonian_model,
    certify_hamiltonian_short_time_defect,
    correlation_defect_op_4x4,
    matrix_commutator,
    matrix_double_commutator,
    matrix_kron,
    matrix_trace,
    partial_trace_a,
    partial_trace_b,
    product_retract_4x4,
    trapezoidal_defect_bound,
)
from po.relational_spacetime import RelationalSpacetimeComplex
from po.receipts import verify_lean_receipt_file

__all__ = [
    "Accepted",
    "AuthorityEffect",
    "GaussianRational",
    "Outcome",
    "RationalMatrix",
    "RefusalCode",
    "Refused",
    "require_fraction",
    "require_int",
    "require_matrix",
    "require_vector",
    "Simplex",
    "SimplicialComplex",
    "DiagnosticTrichotomy",
    "DualWitnessCertificate",
    "classify_diagnostic_trichotomy",
    "solve_exact_l1_lp",
    "solve_projection_obstruction",
    "verify_dual_witness_certificate",
    "CurvatureCochain",
    "FinitePoset",
    "compute_operator_cocycle_bianchi",
    "evaluate_prime002_budget",
    "HigherCellOperatorSpace",
    "HamiltonianTraceDefectModel",
    "QuantumCluster",
    "ShortTimeDefectCertificate",
    "adapt_cluster_partition",
    "build_concrete_4x4_two_qubit_hamiltonian_model",
    "build_concrete_two_site_hamiltonian_model",
    "certify_hamiltonian_short_time_defect",
    "correlation_defect_op_4x4",
    "matrix_commutator",
    "matrix_double_commutator",
    "matrix_kron",
    "matrix_trace",
    "partial_trace_a",
    "partial_trace_b",
    "product_retract_4x4",
    "trapezoidal_defect_bound",
    "RelationalSpacetimeComplex",
    "verify_lean_receipt_file",
]
