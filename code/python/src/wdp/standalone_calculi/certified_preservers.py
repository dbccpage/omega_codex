"""Certified preservers and rational unit-norm phase classification.

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from __future__ import annotations
from fractions import Fraction
from ..core import Accepted, GaussianRational, Outcome, RefusalCode, Refused

def verify_form_positive(z: GaussianRational) -> Outcome[Fraction]:
    if not isinstance(z, GaussianRational):
        return Refused(RefusalCode.INVALID_INPUT, "Expected GaussianRational")
    n = z.norm_sq()
    if n < 0:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Negative form norm")
    return Accepted(n)
