"""Domain errors for the Polarized Operadic Triad.

AuthorityEffect: None.
"""

from __future__ import annotations

from .operad_role_violation_error import OperadRoleViolationError
from .pfp_arity_mismatch_error import ArityMismatchError
from .pfp_ill_typed_composition_error import IllTypedCompositionError
from .pfp_operad_error import OperadError
from .pfp_slice_violation_error import SliceViolationError
from .prohibited_evaluation_error import ProhibitedEvaluationError
from .prohibited_repair_error import ProhibitedRepairError

__all__ = [
    "ArityMismatchError",
    "IllTypedCompositionError",
    "OperadError",
    "OperadRoleViolationError",
    "ProhibitedEvaluationError",
    "ProhibitedRepairError",
    "SliceViolationError",
]
