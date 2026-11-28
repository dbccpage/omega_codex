"""Exact float-free causal-set quantum presheaf, BasicMatrix, and DensityMatrix package.

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.domain.presheaf.basic_matrix import (
    BasicMatrix,
    GaussianRational,
    HermitianLdlt,
    MatrixError,
    OperationLimits,
    adjoint,
    coerce_exact_fraction,
    hermitian_form,
    hermitian_ldl,
    hermitian_violation,
    hs_inner,
    outer_product,
    trace_gaussian,
)
from gr_l1.domain.presheaf.causal_set import CausalEvent, CausalSet
from gr_l1.domain.presheaf.decoherence import DecoherenceFunctional, SorkinReceipt
from gr_l1.domain.presheaf.density import (
    DensityMatrix,
    DensityMatrixCandidate,
    DensityMatrixValidationReport,
    entrywise_l1_distance,
    hilbert_schmidt_distance_sq,
    schatten1_distance,
    try_entrywise_l1_distance,
    try_hilbert_schmidt_distance_sq,
    try_partial_trace,
    try_partial_trace_qubits,
    try_schatten1_distance,
)
from gr_l1.domain.presheaf.quantum_presheaf import (
    CechCohomology,
    CechDefectReport,
    ObserverEffectPairing,
    OverlapCompatibilityReceipt,
    QuantumPresheaf,
    try_observer_pairing,
)

__all__ = [
    "BasicMatrix",
    "CausalEvent",
    "CausalSet",
    "CechCohomology",
    "CechDefectReport",
    "DecoherenceFunctional",
    "DensityMatrix",
    "DensityMatrixCandidate",
    "DensityMatrixValidationReport",
    "GaussianRational",
    "HermitianLdlt",
    "MatrixError",
    "ObserverEffectPairing",
    "OperationLimits",
    "OverlapCompatibilityReceipt",
    "QuantumPresheaf",
    "SorkinReceipt",
    "adjoint",
    "coerce_exact_fraction",
    "entrywise_l1_distance",
    "hermitian_form",
    "hermitian_ldl",
    "hermitian_violation",
    "hilbert_schmidt_distance_sq",
    "hs_inner",
    "outer_product",
    "schatten1_distance",
    "trace_gaussian",
    "try_entrywise_l1_distance",
    "try_hilbert_schmidt_distance_sq",
    "try_observer_pairing",
    "try_partial_trace",
    "try_partial_trace_qubits",
    "try_schatten1_distance",
]
