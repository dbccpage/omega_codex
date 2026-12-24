"""Re-export surface for separate float-free BasicMatrix and DensityMatrix modules.

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.domain.presheaf.basic_matrix import (
    BasicMatrix,
    GaussianRational,
    HermitianLdlt,
    MatrixError,
    OperationLimits,
)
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

__all__ = [
    "BasicMatrix",
    "DensityMatrix",
    "DensityMatrixCandidate",
    "DensityMatrixValidationReport",
    "GaussianRational",
    "HermitianLdlt",
    "MatrixError",
    "OperationLimits",
    "entrywise_l1_distance",
    "hilbert_schmidt_distance_sq",
    "schatten1_distance",
    "try_entrywise_l1_distance",
    "try_hilbert_schmidt_distance_sq",
    "try_partial_trace",
    "try_partial_trace_qubits",
    "try_schatten1_distance",
]
