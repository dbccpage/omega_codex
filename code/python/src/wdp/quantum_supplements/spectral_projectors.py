"""Spectral projector differences, Davis-Kahan bounds, and Jordan angle invariants.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

from ..core import (
    Accepted,
    Outcome,
    RefusalCode,
    Refused,
    require_fraction,
    require_gaussian_matrix,
)
from .linalg_utils import (
    GMatrix,
    gmat_is_hermitian,
    gmat_mul,
    gmat_sub,
)
from .trace_norm_inequalities import schatten_1_norm_hermitian


@dataclass(frozen=True)
class ProjectorDifferenceReport:
    """Report on spectral projector difference."""
    p1: GMatrix
    p2: GMatrix
    delta_p: GMatrix
    norm_1_diff: Fraction
    rank_preserved: bool


def _is_projector(P: GMatrix) -> bool:
    """Check P^dagger == P and P^2 == P."""
    if not gmat_is_hermitian(P):
        return False
    p_sq = gmat_mul(P, P)
    return p_sq == P


def spectral_projector_difference(
    P1: Sequence[Sequence[object]],
    P2: Sequence[Sequence[object]],
) -> Outcome[ProjectorDifferenceReport]:
    """Compute difference and 1-norm distance between two spectral projectors."""
    try:
        p1_mat = require_gaussian_matrix(P1, "P1")
        p2_mat = require_gaussian_matrix(P2, "P2")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if len(p1_mat) != len(p2_mat) or len(p1_mat) == 0:
        return Refused(RefusalCode.INVALID_INPUT, "Projectors must have matching dimensions")

    if not _is_projector(p1_mat) or not _is_projector(p2_mat):
        return Refused(RefusalCode.INVALID_INPUT, "Both arguments must be Hermitian idempotent projectors (P^2 = P = P^dagger)")

    delta_p = gmat_sub(p1_mat, p2_mat)
    norm_diff = schatten_1_norm_hermitian(delta_p)

    # Check rank preserved (traces are equal for orthogonal projectors)
    tr1 = sum(p1_mat[i][i].re for i in range(len(p1_mat)))
    tr2 = sum(p2_mat[i][i].re for i in range(len(p2_mat)))
    rank_preserved = (tr1 == tr2)

    return Accepted(ProjectorDifferenceReport(
        p1=p1_mat,
        p2=p2_mat,
        delta_p=delta_p,
        norm_1_diff=norm_diff,
        rank_preserved=rank_preserved,
    ))


def verify_davis_kahan_bound(
    H1: Sequence[Sequence[object]],
    H2: Sequence[Sequence[object]],
    P1: Sequence[Sequence[object]],
    P2: Sequence[Sequence[object]],
    gap: object,
) -> Outcome[bool]:
    """Verify Davis-Kahan perturbation bound: ||P1 - P2||_1 <= ||H1 - H2||_1 / gap."""
    try:
        gap_f = require_fraction(gap, "spectral gap")
        if gap_f <= 0:
            return Refused(RefusalCode.INVALID_INPUT, f"Spectral gap must be strictly positive: {gap_f}")

        h1_mat = require_gaussian_matrix(H1, "H1")
        h2_mat = require_gaussian_matrix(H2, "H2")
        p1_mat = require_gaussian_matrix(P1, "P1")
        p2_mat = require_gaussian_matrix(P2, "P2")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if not gmat_is_hermitian(h1_mat) or not gmat_is_hermitian(h2_mat):
        return Refused(RefusalCode.INVALID_INPUT, "Hamiltonians must be Hermitian")

    delta_h = gmat_sub(h1_mat, h2_mat)
    norm_h = schatten_1_norm_hermitian(delta_h)

    delta_p = gmat_sub(p1_mat, p2_mat)
    norm_p = schatten_1_norm_hermitian(delta_p)

    bound = norm_h / gap_f
    if norm_p <= bound:
        return Accepted(True)
    return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Davis-Kahan bound violated: ||delta_P||_1={norm_p} > ||delta_H||/gap={bound}")
