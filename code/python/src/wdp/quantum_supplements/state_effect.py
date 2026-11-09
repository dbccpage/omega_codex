"""Finite state and effect readout via Frobenius norm bounds.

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
from .linalg_utils import gmat_is_hermitian, gmat_trace


def verify_state_effect_readout(
    rho: Sequence[Sequence[object]],
    povm: Sequence[Sequence[Sequence[object]]],
) -> Outcome[bool]:
    """Verify state-effect trace pairing yields non-negative probabilities summing to 1."""
    try:
        r_mat = require_gaussian_matrix(rho, "rho")
        effects = [require_gaussian_matrix(e, f"effect[{i}]") for i, e in enumerate(povm)]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if not gmat_is_hermitian(r_mat):
        return Refused(RefusalCode.INVALID_INPUT, "State must be Hermitian")

    total_prob = Fraction(0, 1)
    for i, e in enumerate(effects):
        if not gmat_is_hermitian(e):
            return Refused(RefusalCode.INVALID_INPUT, f"Effect {i} must be Hermitian")
        dim = len(r_mat)
        # tr(E * rho)
        p = Fraction(0, 1)
        for r_idx in range(dim):
            for c_idx in range(dim):
                # e[r_idx][c_idx] * r_mat[c_idx][r_idx]
                prod = e[r_idx][c_idx] * r_mat[c_idx][r_idx]
                p += prod.re
        if p < 0:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Negative probability at effect {i}: {p}")
        total_prob += p

    if total_prob != Fraction(1, 1):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Probabilities sum to {total_prob} != 1")

    return Accepted(True)
