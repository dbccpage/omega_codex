"""Finite unitary dynamics, Pythagorean rotations, and two-squares rational reachability.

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
    require_gaussian,
    require_gaussian_matrix,
    require_int,
)
from .linalg_utils import (
    GMatrix,
    gmat_dagger,
    gmat_eye,
    gmat_mul,
)


@dataclass(frozen=True)
class ReachabilityCertificate:
    """Certificate for ray reachability under exact rational unitaries."""
    v1: tuple[GaussianRational, ...]
    v2: tuple[GaussianRational, ...]
    reachable: bool
    norm_sq_1: Fraction
    norm_sq_2: Fraction
    ratio_sq: Fraction
    prime_factorization_satisfies: bool


def pythagorean_unitary_2x2(a: int, b: int, c: int) -> Outcome[GMatrix]:
    """Construct exact 2x2 unitary matrix from Pythagorean triple a^2 + b^2 = c^2."""
    try:
        a_i = require_int(a, "a")
        b_i = require_int(b, "b")
        c_i = require_int(c, "c")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if c_i == 0:
        return Refused(RefusalCode.INVALID_INPUT, "Hypotenuse c cannot be zero")

    if a_i * a_i + b_i * b_i != c_i * c_i:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"{a_i}^2 + {b_i}^2 != {c_i}^2 ({a_i*a_i+b_i*b_i} != {c_i*c_i})")

    # Rotation matrix [[a/c, -b/c], [b/c, a/c]]
    val_a = GaussianRational.from_parts(Fraction(a_i, c_i), 0)
    val_b = GaussianRational.from_parts(Fraction(b_i, c_i), 0)
    val_neg_b = GaussianRational.from_parts(Fraction(-b_i, c_i), 0)

    u: GMatrix = (
        (val_a, val_neg_b),
        (val_b, val_a),
    )
    # Verify U^dagger U = I
    if gmat_mul(gmat_dagger(u), u) != gmat_eye(2):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Constructed matrix is not unitary")

    return Accepted(u)


def _prime_factors(n: int) -> dict[int, int]:
    factors: dict[int, int] = {}
    d = 2
    temp = abs(n)
    while d * d <= temp:
        while temp % d == 0:
            factors[d] = factors.get(d, 0) + 1
            temp //= d
        d += 1
    if temp > 1:
        factors[temp] = factors.get(temp, 0) + 1
    return factors


def _is_sum_of_two_squares_rational(q: Fraction) -> bool:
    """A positive rational is a sum of two rational squares iff primes p = 3 (mod 4) have even exponent."""
    if q <= 0:
        return False
    num_f = _prime_factors(q.numerator)
    den_f = _prime_factors(q.denominator)
    all_primes = set(num_f.keys()) | set(den_f.keys())
    for p in all_primes:
        if p % 4 == 3:
            net_exp = num_f.get(p, 0) - den_f.get(p, 0)
            if net_exp % 2 != 0:
                return False
    return True


def check_ray_reachability(
    v1: Sequence[object],
    v2: Sequence[object],
) -> Outcome[ReachabilityCertificate]:
    """Check if state ray v2 is reachable from v1 under exact rational unitary dynamics."""
    try:
        vec1 = tuple(require_gaussian(x, f"v1[{i}]") for i, x in enumerate(v1))
        vec2 = tuple(require_gaussian(x, f"v2[{i}]") for i, x in enumerate(v2))
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if len(vec1) != len(vec2) or len(vec1) == 0:
        return Refused(RefusalCode.INVALID_INPUT, "Vectors must have matching non-zero lengths")

    n1 = sum((x.norm_sq() for x in vec1), Fraction(0, 1))
    n2 = sum((x.norm_sq() for x in vec2), Fraction(0, 1))

    if n1 == 0 or n2 == 0:
        return Refused(RefusalCode.INVALID_INPUT, "Vectors must be nonzero")

    ratio = n1 / n2
    satisfies = _is_sum_of_two_squares_rational(ratio)

    return Accepted(ReachabilityCertificate(
        v1=vec1,
        v2=vec2,
        reachable=satisfies,
        norm_sq_1=n1,
        norm_sq_2=n2,
        ratio_sq=ratio,
        prime_factorization_satisfies=satisfies,
    ))


def discrete_unitary_orbit(
    U: Sequence[Sequence[object]],
    state: Sequence[object],
    steps: int,
) -> Outcome[tuple[tuple[GaussianRational, ...], ...]]:
    """Compute discrete orbit |psi(t)> = U^t |psi(0)> for t = 0..steps."""
    try:
        u_mat = require_gaussian_matrix(U, "U")
        psi = tuple(require_gaussian(x, f"state[{i}]") for i, x in enumerate(state))
        n_steps = require_int(steps, "steps")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    dim = len(u_mat)
    if dim != len(psi):
        return Refused(RefusalCode.INVALID_INPUT, "Matrix dimension must match state vector length")

    # Verify unitarity
    if gmat_mul(gmat_dagger(u_mat), u_mat) != gmat_eye(dim):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Matrix U is not unitary")

    orbit = [psi]
    current = psi
    for _ in range(n_steps):
        # next_psi_i = sum_j U_ij current_j
        next_psi = []
        for i in range(dim):
            val = GaussianRational.from_parts(0, 0)
            for j in range(dim):
                val = val + (u_mat[i][j] * current[j])
            next_psi.append(val)
        current = tuple(next_psi)
        orbit.append(current)

    return Accepted(tuple(orbit))
