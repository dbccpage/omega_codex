"""Projective frame rigidity and ray preserving uniqueness.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from ..core import (
    Accepted,
    GaussianRational,
    Outcome,
    RefusalCode,
    Refused,
    require_gaussian,
)


def verify_frame_rigidity(scalars: Sequence[object]) -> Outcome[bool]:
    """Verify that ray-preserving projective transformation forces equal scalars across basis vectors."""
    try:
        s_list = [require_gaussian(s, "scalar") for s in scalars]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if len(s_list) == 0:
        return Refused(RefusalCode.INVALID_INPUT, "Scalars cannot be empty")

    first = s_list[0]
    for s in s_list[1:]:
        if s != first:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Scalar mismatch in projective frame: {s} != {first}")
    return Accepted(True)
