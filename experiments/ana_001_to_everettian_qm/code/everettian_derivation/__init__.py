"""Python-only derivation chain from '<>' (bare mark) to Everettian quantum mechanics."""

from .cross_references import (
    CROSS_REFERENCES,
    RustCrossReference,
    verify_cross_references,
)
from .exact_fields import (
    GaussianRational,
    QSqrt2,
    QSqrt5,
    apply_matrix_qi,
    inner_product_qi,
    mat_mul_qi,
    rational_root_candidates_5x2_5x_1,
)
from .stages import (
    StageReceipt,
    run_derivation_chain,
    stage_s0_bare_mark,
    stage_s1_comparison_and_signed_completion,
    stage_s2_observer_pairing_and_j,
    stage_s3_phase_blind_weights,
    stage_s4_double_slit_records,
    stage_s5_everett_and_worlds,
)

__all__ = [
    "CROSS_REFERENCES",
    "GaussianRational",
    "QSqrt2",
    "QSqrt5",
    "RustCrossReference",
    "StageReceipt",
    "apply_matrix_qi",
    "inner_product_qi",
    "mat_mul_qi",
    "rational_root_candidates_5x2_5x_1",
    "run_derivation_chain",
    "stage_s0_bare_mark",
    "stage_s1_comparison_and_signed_completion",
    "stage_s2_observer_pairing_and_j",
    "stage_s3_phase_blind_weights",
    "stage_s4_double_slit_records",
    "stage_s5_everett_and_worlds",
    "verify_cross_references",
]
