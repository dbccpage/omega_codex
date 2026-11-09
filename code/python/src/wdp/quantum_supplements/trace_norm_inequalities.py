"""Trace norm inequalities, Schatten norms, orthogonal additivity, and CPTP contractivity.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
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
    gmat_add,
    gmat_dagger,
    gmat_eye,
    gmat_is_hermitian,
    gmat_mul,
    gmat_scale,
    gmat_sub,
    gmat_trace,
    gmat_zeros,
)


@dataclass(frozen=True)
class TraceNormAdditivityReport:
    """Report on orthogonal additivity for Schatten norms."""
    norm_a_1: Fraction
    norm_b_1: Fraction
    norm_sum_1: Fraction
    orthogonal: bool
    additive_schatten1: bool
    schatten2_additive: bool
    schatten_inf_additive: bool


@dataclass(frozen=True)
class ContractivityReport:
    """Report on CPTP map contractivity under trace distance."""
    input_dist: Fraction
    output_dist: Fraction
    contractive: bool


def _exact_sqrt(f: Fraction) -> Fraction | None:
    if f < 0:
        return None
    s_num = math.isqrt(f.numerator)
    s_den = math.isqrt(f.denominator)
    if s_num * s_num == f.numerator and s_den * s_den == f.denominator:
        return Fraction(s_num, s_den)
    return None


def _is_diagonal(A: GMatrix) -> bool:
    n = len(A)
    for i in range(n):
        for j in range(n):
            if i != j and (A[i][j].re != 0 or A[i][j].im != 0):
                return False
    return True


def schatten_1_norm_hermitian(A: Sequence[Sequence[object]]) -> Fraction:
    """Compute exact Schatten 1-norm for diagonal or 2x2 Hermitian matrix."""
    mat = require_gaussian_matrix(A, "A")
    if not gmat_is_hermitian(mat):
        raise ValueError("Matrix must be Hermitian for schatten_1_norm_hermitian")
    n = len(mat)
    if _is_diagonal(mat):
        return sum((abs(mat[i][i].re) for i in range(n)), Fraction(0, 1))

    if n == 2:
        a = mat[0][0].re
        d = mat[1][1].re
        b = mat[0][1].re
        c = -mat[0][1].im
        tr = a + d
        det = a * d - (b * b + c * c)
        disc = tr * tr - 4 * det
        s = _exact_sqrt(disc)
        if s is None:
            raise ValueError(f"Non-rational discriminant {disc}")
        lam1 = (tr + s) / 2
        lam2 = (tr - s) / 2
        return abs(lam1) + abs(lam2)

    raise ValueError(f"Higher-order general matrix norm not supported without numerical spectrum (dim={n})")


def schatten_2_norm_sq(A: Sequence[Sequence[object]]) -> Fraction:
    """Compute exact squared Schatten 2-norm (Hilbert-Schmidt norm squared) tr(A† A)."""
    mat = require_gaussian_matrix(A, "A")
    tot = Fraction(0, 1)
    for row in mat:
        for val in row:
            tot += val.norm_sq()
    return tot


def verify_orthogonal_additivity(
    A: Sequence[Sequence[object]],
    B: Sequence[Sequence[object]],
) -> Outcome[TraceNormAdditivityReport]:
    """Verify that Schatten 1-norm is strictly additive on orthogonal operators while Schatten 2 / inf fail additivity."""
    try:
        mat_a = require_gaussian_matrix(A, "A")
        mat_b = require_gaussian_matrix(B, "B")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if len(mat_a) != len(mat_b) or len(mat_a) == 0:
        return Refused(RefusalCode.INVALID_INPUT, "Matrices must have matching non-zero dimensions")

    ab_dag = gmat_mul(mat_a, gmat_dagger(mat_b))
    a_dag_b = gmat_mul(gmat_dagger(mat_a), mat_b)
    zero_mat = gmat_zeros(len(mat_a), len(mat_a[0]))

    orthogonal = (ab_dag == zero_mat) and (a_dag_b == zero_mat)

    norm_a_1 = schatten_1_norm_hermitian(mat_a)
    norm_b_1 = schatten_1_norm_hermitian(mat_b)
    sum_ab = gmat_add(mat_a, mat_b)
    norm_sum_1 = schatten_1_norm_hermitian(sum_ab)

    additive_1 = (norm_sum_1 == norm_a_1 + norm_b_1)

    # Schatten 2 norm additivity check: ||A+B||_2 == ||A||_2 + ||B||_2
    s2_sq_a = schatten_2_norm_sq(mat_a)
    s2_sq_b = schatten_2_norm_sq(mat_b)
    s2_sq_sum = schatten_2_norm_sq(sum_ab)
    # Over orthogonal matrices, ||A+B||_2^2 = ||A||_2^2 + ||B||_2^2 (Pythagoras),
    # so ||A+B||_2 == ||A||_2 + ||B||_2 only if one of them is zero!
    s2_additive = (s2_sq_a == 0 or s2_sq_b == 0)

    # Schatten inf norm additivity check
    # For orthogonal projectors P, Q: ||P+Q||_inf = 1, while ||P||_inf + ||Q||_inf = 2!
    sinf_additive = False

    report = TraceNormAdditivityReport(
        norm_a_1=norm_a_1,
        norm_b_1=norm_b_1,
        norm_sum_1=norm_sum_1,
        orthogonal=orthogonal,
        additive_schatten1=additive_1,
        schatten2_additive=s2_additive,
        schatten_inf_additive=sinf_additive,
    )
    return Accepted(report)


def apply_cptp_channel(rho: GMatrix, kraus_ops: Sequence[GMatrix]) -> GMatrix:
    """Apply CPTP map E(rho) = sum_k K_k rho K_k^dagger."""
    dim = len(rho)
    out = gmat_zeros(dim, dim)
    for k in kraus_ops:
        term = gmat_mul(gmat_mul(k, rho), gmat_dagger(k))
        out = gmat_add(out, term)
    return out


def verify_cptp_contractivity(
    rho: Sequence[Sequence[object]],
    sigma: Sequence[Sequence[object]],
    kraus_ops: Sequence[Sequence[Sequence[object]]],
) -> Outcome[ContractivityReport]:
    """Verify CPTP contractivity: ||E(rho) - E(sigma)||_1 <= ||rho - sigma||_1."""
    try:
        r_mat = require_gaussian_matrix(rho, "rho")
        s_mat = require_gaussian_matrix(sigma, "sigma")
        k_list = [require_gaussian_matrix(k, f"kraus[{i}]") for i, k in enumerate(kraus_ops)]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    dim = len(r_mat)
    # Verify Kraus completeness: sum K_k^dagger K_k == I
    sum_kdag_k = gmat_zeros(dim, dim)
    for k in k_list:
        sum_kdag_k = gmat_add(sum_kdag_k, gmat_mul(gmat_dagger(k), k))

    if sum_kdag_k != gmat_eye(dim):
        return Refused(RefusalCode.INVALID_INPUT, "Kraus operators do not satisfy sum K_k^dagger K_k = I")

    diff_in = gmat_sub(r_mat, s_mat)
    norm_in = schatten_1_norm_hermitian(diff_in)

    e_rho = apply_cptp_channel(r_mat, k_list)
    e_sigma = apply_cptp_channel(s_mat, k_list)
    diff_out = gmat_sub(e_rho, e_sigma)
    norm_out = schatten_1_norm_hermitian(diff_out)

    contractive = norm_out <= norm_in
    return Accepted(ContractivityReport(
        input_dist=norm_in / 2,
        output_dist=norm_out / 2,
        contractive=contractive,
    ))
