"""CAR response witness and orthogonal state discrimination.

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
    require_gaussian_matrix,
)
from .linalg_utils import (
    GMatrix,
    gmat_dagger,
    gmat_eye,
    gmat_is_hermitian,
    gmat_mul,
)


def verify_orthogonal_basis(basis: Sequence[Sequence[object]]) -> Outcome[bool]:
    """Verify that a set of vectors forms a mutually orthogonal normalized basis."""
    try:
        mat = require_gaussian_matrix(basis, "basis")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    n = len(mat)
    # Check U U^dagger = I
    prod = gmat_mul(mat, gmat_dagger(mat))
    if prod != gmat_eye(n):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Basis vectors are not mutually orthonormal")
    return Accepted(True)
