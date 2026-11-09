"""Amplitude bridge and phase holonomy obstructed exponentiation.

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
    require_fraction,
    require_gaussian,
)


def quad_readout(z: Sequence[object]) -> Fraction:
    """Quadratic amplitude readout R2(z) = sum |z_i|^2."""
    amps = [require_gaussian(x, "z") for x in z]
    return sum((a.norm_sq() for a in amps), Fraction(0, 1))


def quartic_readout(z: Sequence[object]) -> Fraction:
    """Quartic amplitude readout R4(z) = sum |z_i|^4."""
    amps = [require_gaussian(x, "z") for x in z]
    return sum((a.norm_sq() * a.norm_sq() for a in amps), Fraction(0, 1))


def holonomy_gauge_invariant(theta1: object, theta2: object, theta3: object) -> Fraction:
    """Evaluate triangular holonomy loop sum."""
    t1 = require_fraction(theta1, "theta1")
    t2 = require_fraction(theta2, "theta2")
    t3 = require_fraction(theta3, "theta3")
    return t1 + t2 + t3


def verify_exponentiation_obstruction(q: object) -> Outcome[bool]:
    """Verify that no rational square equals 20 (rational exponentiation obstruction)."""
    try:
        q_val = require_fraction(q, "q")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    # Check q^2 != 20
    if q_val * q_val == Fraction(20, 1):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "False rational root found")
    return Accepted(True)
