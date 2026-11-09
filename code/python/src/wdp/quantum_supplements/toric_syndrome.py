"""Toric syndrome correspondence and commutation defect bounds.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from __future__ import annotations

from typing import Sequence

from ..core import Accepted, Outcome, RefusalCode, Refused, require_int


def compute_toric_syndrome_dimension(l: int) -> Outcome[int]:
    """Compute dimension of toric commutation quotient at linear size L."""
    try:
        l_val = require_int(l, "L")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if l_val < 1:
        return Refused(RefusalCode.INVALID_INPUT, "L must be >= 1")

    # In 2D toric code on L x L torus, ground space degeneracy is 4 (2 logical qubits, dim=4)
    # quotient dimension = 2 * L^2 - (L^2 - 1) - (L^2 - 1) = 2
    return Accepted(2)
