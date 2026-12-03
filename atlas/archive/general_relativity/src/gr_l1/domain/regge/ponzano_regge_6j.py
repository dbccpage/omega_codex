"""SP3b: Ponzano-Regge SU(2) 6j Recoupling via Exact Rational Arithmetic.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Any


def _require_nonneg_int(value: object, name: str) -> int:
    """Validate a non-negative integer spin (rejecting bool and non-int types)."""
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise ValueError(
            f"{name} must be a non-negative integer (not bool), got {value!r}"
        )
    return value


def triangle_valid(j1: int, j2: int, j3: int) -> bool:
    """Check the triangle inequality for nonnegative integer-spin inputs."""
    j1_i = _require_nonneg_int(j1, "j1")
    j2_i = _require_nonneg_int(j2, "j2")
    j3_i = _require_nonneg_int(j3, "j3")
    return abs(j1_i - j2_i) <= j3_i <= j1_i + j2_i


def _sqrt_fraction_exact(value: Fraction) -> Fraction:
    """Return an exact rational square root, refusing irrational results."""
    numerator_root = math.isqrt(value.numerator)
    denominator_root = math.isqrt(value.denominator)
    if (
        numerator_root * numerator_root != value.numerator
        or denominator_root * denominator_root != value.denominator
    ):
        raise ValueError("Racah prefactor is not rational for these integer spins")
    return Fraction(numerator_root, denominator_root)


def triangle_delta_squared(a: int, b: int, c: int) -> Fraction:
    """Racah triangle coefficient Delta(a,b,c)^2 = (a+b-c)!(a-b+c)!(-a+b+c)! / (a+b+c+1)!"""
    a_i = _require_nonneg_int(a, "a")
    b_i = _require_nonneg_int(b, "b")
    c_i = _require_nonneg_int(c, "c")
    if abs(a_i - b_i) > c_i or c_i > a_i + b_i:
        raise ValueError(f"Invalid triangle spins ({a_i}, {b_i}, {c_i})")
    num = (
        Fraction(math.factorial(a_i + b_i - c_i))
        * Fraction(math.factorial(a_i - b_i + c_i))
        * Fraction(math.factorial(-a_i + b_i + c_i))
    )
    den = Fraction(math.factorial(a_i + b_i + c_i + 1))
    return num / den


def wigner_6j_exact(
    j1: int, j2: int, j3: int, j4: int, j5: int, j6: int
) -> Fraction:
    """Exact Wigner 6j symbol via Racah single-sum formula."""
    j1_i = _require_nonneg_int(j1, "j1")
    j2_i = _require_nonneg_int(j2, "j2")
    j3_i = _require_nonneg_int(j3, "j3")
    j4_i = _require_nonneg_int(j4, "j4")
    j5_i = _require_nonneg_int(j5, "j5")
    j6_i = _require_nonneg_int(j6, "j6")
    triads = [
        (j1_i, j2_i, j3_i),
        (j1_i, j5_i, j6_i),
        (j4_i, j2_i, j6_i),
        (j4_i, j5_i, j3_i),
    ]
    for triad in triads:
        if not triangle_valid(*triad):
            return Fraction(0)

    prefactor_sq = Fraction(1)
    for triad in triads:
        prefactor_sq *= triangle_delta_squared(*triad)

    p = [j1_i + j2_i + j3_i, j1_i + j5_i + j6_i, j4_i + j2_i + j6_i, j4_i + j5_i + j3_i]
    q = [j1_i + j2_i + j4_i + j5_i, j2_i + j3_i + j5_i + j6_i, j1_i + j3_i + j4_i + j6_i]

    total = Fraction(0)
    for z in range(max(p), min(q) + 1):
        num = Fraction((-1) ** z) * Fraction(math.factorial(z + 1))
        den = Fraction(1)
        for pi in p:
            den *= Fraction(math.factorial(z - pi))
        for qk in q:
            den *= Fraction(math.factorial(qk - z))
        total += num / den

    return _sqrt_fraction_exact(prefactor_sq) * total


def _parse_half_int(value: int | float, name: str) -> int:
    """Validate an integer or half-integer spin and return 2*j as a non-negative int."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(f"{name} must be a real int/float spin (not bool)")
    fval = float(value)
    if not math.isfinite(fval) or fval < 0.0:
        raise ValueError(f"{name} must be finite and non-negative, got {value!r}")
    twice = int(round(2.0 * fval))
    if abs(2.0 * fval - float(twice)) > 1e-12:
        raise ValueError(f"{name} must be an integer or half-integer spin, got {value!r}")
    return twice


def _triangle_delta_sq_twice(ta: int, tb: int, tc: int) -> Fraction | None:
    """Return Delta(a,b,c)^2 for doubled spins ta=2a, tb=2b, tc=2c, or None if invalid."""
    if (ta + tb + tc) % 2 != 0:
        return None
    s1 = (ta + tb - tc) // 2
    s2 = (ta - tb + tc) // 2
    s3 = (-ta + tb + tc) // 2
    s4 = (ta + tb + tc) // 2 + 1
    if s1 < 0 or s2 < 0 or s3 < 0:
        return None
    num = Fraction(math.factorial(s1) * math.factorial(s2) * math.factorial(s3))
    den = Fraction(math.factorial(s4))
    return num / den


def wigner_6j_float(
    j1: int | float,
    j2: int | float,
    j3: int | float,
    j4: int | float,
    j5: int | float,
    j6: int | float,
) -> float:
    """Evaluate SU(2) Wigner 6j symbol for integer or half-integer spins as float.

    Computes the Racah sum and triangle prefactors in exact rational arithmetic
    before taking the square root in log space to avoid factorial overflow and
    alternating-sum cancellation at large spins (e.g. j = 80).
    """
    t1 = _parse_half_int(j1, "j1")
    t2 = _parse_half_int(j2, "j2")
    t3 = _parse_half_int(j3, "j3")
    t4 = _parse_half_int(j4, "j4")
    t5 = _parse_half_int(j5, "j5")
    t6 = _parse_half_int(j6, "j6")

    triads = ((t1, t2, t3), (t1, t5, t6), (t4, t2, t6), (t4, t5, t3))
    prefactor_sq = Fraction(1)
    for ta, tb, tc in triads:
        delta_sq = _triangle_delta_sq_twice(ta, tb, tc)
        if delta_sq is None:
            return 0.0
        prefactor_sq *= delta_sq

    p_twice = (t1 + t2 + t3, t1 + t5 + t6, t4 + t2 + t6, t4 + t5 + t3)
    q_twice = (t1 + t2 + t4 + t5, t2 + t3 + t5 + t6, t1 + t3 + t4 + t6)
    p = tuple(val // 2 for val in p_twice)
    q = tuple(val // 2 for val in q_twice)

    total = Fraction(0)
    for z in range(max(p), min(q) + 1):
        num = Fraction((-1) ** z) * Fraction(math.factorial(z + 1))
        den_int = 1
        for pi in p:
            den_int *= math.factorial(z - pi)
        for qk in q:
            den_int *= math.factorial(qk - z)
        total += num / Fraction(den_int)

    if total == 0:
        return 0.0
    sign = 1.0 if total > 0 else -1.0
    abs_total = abs(total)
    log_mag = (
        math.log(abs_total.numerator)
        - math.log(abs_total.denominator)
        + 0.5 * (math.log(prefactor_sq.numerator) - math.log(prefactor_sq.denominator))
    )
    return float(sign * math.exp(log_mag))


def verify_regular_tetrahedron() -> dict[str, Any]:
    """Verify {1 1 1; 1 1 1} = 1/6 on the regular spin-1 tetrahedron."""
    result = wigner_6j_exact(1, 1, 1, 1, 1, 1)
    p = [3, 3, 3, 3]
    z_min, z_max = 3, 4

    term_3 = ((-1) ** 3 * math.factorial(4)) // (
        (math.factorial(0) ** 4) * (math.factorial(1) ** 3)
    )
    term_4 = ((-1) ** 4 * math.factorial(5)) // (
        (math.factorial(1) ** 4) * (math.factorial(0) ** 3)
    )
    raw_sum = term_3 + term_4
    prefactor = Fraction(1, 576)

    return {
        "6j_exact": result,
        "6j_float": float(result),
        "expected": Fraction(1, 6),
        "match": result == Fraction(1, 6),
        "z_range": (z_min, z_max),
        "term_z3": term_3,
        "term_z4": term_4,
        "raw_sum": raw_sum,
        "prefactor": prefactor,
        "product": prefactor * raw_sum,
        "triangle_checks": {
            f"({t[0]},{t[1]},{t[2]})": triangle_valid(*t)
            for t in [(1, 1, 1)] * 4
        },
        "perimeter_is_integer": all(p_i == int(p_i) for p_i in p),
    }


__all__ = [
    "triangle_delta_squared",
    "triangle_valid",
    "verify_regular_tetrahedron",
    "wigner_6j_exact",
    "wigner_6j_float",
]
