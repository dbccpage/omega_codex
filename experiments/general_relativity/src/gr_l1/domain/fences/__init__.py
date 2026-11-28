"""Domain fence fixtures and finite exclusion checks.

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.domain.fences.lorentz_norm import (
    check_lorentz_norm_contract,
    evaluate_lorentz_boost,
    evaluate_lorentz_norm_no_go,
    evaluate_so3_frame_l1_dependence,
    frame_dependence_of_entrywise_l1,
    lorentz_boost_matrix,
    lorentz_homogeneous_norm_witness,
    validate_lorentz_norm_contract,
    validate_so3_frame_matrix,
    verify_lorentz_norm_no_go,
    verify_so3_frame_matrix,
)

__all__: list[str] = [
    "check_lorentz_norm_contract",
    "evaluate_lorentz_boost",
    "evaluate_lorentz_norm_no_go",
    "evaluate_so3_frame_l1_dependence",
    "frame_dependence_of_entrywise_l1",
    "lorentz_boost_matrix",
    "lorentz_homogeneous_norm_witness",
    "validate_lorentz_norm_contract",
    "validate_so3_frame_matrix",
    "verify_lorentz_norm_no_go",
    "verify_so3_frame_matrix",
]
