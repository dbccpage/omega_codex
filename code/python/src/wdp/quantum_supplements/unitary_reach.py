"""Rational unitary reachability and two-squares dynamics.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from __future__ import annotations

from typing import Sequence

from ..core import Outcome
from .unitary_dynamics import (
    ReachabilityCertificate,
    check_ray_reachability,
    pythagorean_unitary_2x2,
)


def verify_two_squares_reachability(v1: Sequence[object], v2: Sequence[object]) -> Outcome[ReachabilityCertificate]:
    """Verify ray reachability under exact rational unitaries."""
    return check_ray_reachability(v1, v2)
