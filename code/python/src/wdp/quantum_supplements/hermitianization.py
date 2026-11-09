"""Finite hermitianization and compatible sesquilinear pairing.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from __future__ import annotations

from typing import Sequence

from ..core import (
    Accepted,
    GaussianRational,
    Outcome,
    RefusalCode,
    Refused,
    require_gaussian_matrix,
)
from .linalg_utils import GMatrix, gmat_dagger, gmat_is_hermitian


def verify_sesquilinear_symmetry(M: Sequence[Sequence[object]]) -> Outcome[bool]:
    """Verify conjugate symmetry <x, M y> = <M x, y>*, i.e. M = M^dagger."""
    try:
        mat = require_gaussian_matrix(M, "M")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if not gmat_is_hermitian(mat):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Matrix fails conjugate symmetry")
    return Accepted(True)
