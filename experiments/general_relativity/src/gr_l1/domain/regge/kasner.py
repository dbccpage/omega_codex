"""Exact rational 4D Kasner metric-jet curvature benchmark.

Pure Python standard library only (zero numpy/scipy/sympy imports). AuthorityEffect: None.

Evaluates the 2-jet of the 4D Bianchi I diagonal metric
``ds² = -dt² + t^{2 p₁} dx² + t^{2 p₂} dy² + t^{2 p₃} dz²``
in local Gaussian-normal spatial frame coordinates at proper time ``t > 0``.
For Kasner exponents ``(2/3, 2/3, -1/3)`` at ``t = 1``, the Ricci tensor
vanishes identically (``R_{ab} = 0``) while the Riemann tensor has 24 nonzero
components and Kretschmann scalar ``R_{abcd} R^{abcd} = 64/27``.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

_DEFAULT_KASNER_EXPONENTS: tuple[Fraction, Fraction, Fraction] = (
    Fraction(2, 3),
    Fraction(2, 3),
    Fraction(-1, 3),
)
_METRIC_DIAG_SIGNS: tuple[Fraction, Fraction, Fraction, Fraction] = (
    Fraction(-1),
    Fraction(1),
    Fraction(1),
    Fraction(1),
)


def _to_exact_rational(value: object, name: str) -> Fraction:
    if isinstance(value, (bool, float)):
        raise ValueError(f"{name} must be an int, Fraction, or rational string (not bool/float)")
    if isinstance(value, (int, Fraction)):
        return Fraction(value)
    if isinstance(value, str):
        return Fraction(value)
    raise ValueError(f"Unsupported type for {name}: {type(value).__name__}")


def _parse_exponents_and_time(
    exponents: Sequence[object],
    t: object,
) -> tuple[tuple[Fraction, Fraction, Fraction], Fraction]:
    if (
        isinstance(exponents, (str, bytes))
        or not isinstance(exponents, Sequence)
        or len(exponents) != 3
    ):
        raise ValueError("Kasner exponents must be a 3-element sequence")
    p1 = _to_exact_rational(exponents[0], "exponents[0]")
    p2 = _to_exact_rational(exponents[1], "exponents[1]")
    p3 = _to_exact_rational(exponents[2], "exponents[2]")
    t_val = _to_exact_rational(t, "t")
    if t_val <= 0:
        raise ValueError("Proper time t must be strictly positive (t > 0)")
    return (p1, p2, p3), t_val


def validate_kasner_exponents(
    exponents: Sequence[object],
    t: object = Fraction(1),
) -> bool:
    """Validate t > 0 and exact Kasner vacuum conditions Σ pᵢ = 1 and Σ pᵢ² = 1."""
    (p1, p2, p3), _ = _parse_exponents_and_time(exponents, t)
    sum_p = p1 + p2 + p3
    sum_p_sq = p1 * p1 + p2 * p2 + p3 * p3
    if sum_p != 1 or sum_p_sq != 1:
        raise ValueError(
            f"Exponents {(str(p1), str(p2), str(p3))} violate Kasner sums "
            f"(sum={sum_p}, sum_sq={sum_p_sq})"
        )
    return True


def _sectional_curvatures(
    p: tuple[Fraction, Fraction, Fraction],
    t: Fraction,
) -> dict[tuple[int, int], Fraction]:
    """Compute exact sectional Riemann values R_{ab ab} (a < b) in local orthonormal frame."""
    t_sq = t * t
    sec: dict[tuple[int, int], Fraction] = {}
    for idx, p_i in enumerate(p, start=1):
        sec[(0, idx)] = -(p_i * (p_i - 1)) / t_sq
    sec[(1, 2)] = (p[0] * p[1]) / t_sq
    sec[(1, 3)] = (p[0] * p[2]) / t_sq
    sec[(2, 3)] = (p[1] * p[2]) / t_sq
    return sec


def _lower_riemann_entry(
    sec: dict[tuple[int, int], Fraction],
    a: int,
    b: int,
    c: int,
    d: int,
) -> Fraction:
    if a == b or c == d:
        return Fraction(0)
    ab = (a, b) if a < b else (b, a)
    cd = (c, d) if c < d else (d, c)
    if ab != cd or ab not in sec:
        return Fraction(0)
    sign_ab = 1 if a < b else -1
    sign_cd = 1 if c < d else -1
    return Fraction(sign_ab * sign_cd) * sec[ab]


def _ricci_and_kretschmann(
    sec: dict[tuple[int, int], Fraction],
) -> tuple[list[list[Fraction]], Fraction, int]:
    ricci = [[Fraction(0) for _ in range(4)] for _ in range(4)]
    for b in range(4):
        for d in range(4):
            ricci[b][d] = sum(
                (
                    _METRIC_DIAG_SIGNS[a] * _lower_riemann_entry(sec, a, b, a, d)
                    for a in range(4)
                ),
                Fraction(0),
            )

    kret = Fraction(0)
    nonzero_count = 0
    for a in range(4):
        sa = _METRIC_DIAG_SIGNS[a]
        for b in range(4):
            sb = _METRIC_DIAG_SIGNS[b]
            for c in range(4):
                sc = _METRIC_DIAG_SIGNS[c]
                for d in range(4):
                    r_low = _lower_riemann_entry(sec, a, b, c, d)
                    if r_low != 0:
                        nonzero_count += 1
                        r_up = sa * sb * sc * _METRIC_DIAG_SIGNS[d] * r_low
                        kret += r_low * r_up
    return ricci, kret, nonzero_count


def evaluate_kasner_jet(
    exponents: Sequence[object] = _DEFAULT_KASNER_EXPONENTS,
    t: object = Fraction(1),
) -> dict[str, object]:
    """Evaluate exact rational Riemann, Ricci, and Kretschmann invariants at proper time t > 0."""
    p_tup, t_val = _parse_exponents_and_time(exponents, t)
    sec = _sectional_curvatures(p_tup, t_val)
    ricci, kret, nonzero_count = _ricci_and_kretschmann(sec)
    ricci_zero = all(val == 0 for row in ricci for val in row)
    sum_p = p_tup[0] + p_tup[1] + p_tup[2]
    sum_p_sq = p_tup[0] ** 2 + p_tup[1] ** 2 + p_tup[2] ** 2
    return {
        "kasner_exponents": [str(x) for x in p_tup],
        "proper_time_t": str(t_val),
        "sum_exponents": str(sum_p),
        "sum_exponents_squared": str(sum_p_sq),
        "kasner_conditions_satisfied": sum_p == 1 and sum_p_sq == 1,
        "ricci": [[str(val) for val in row] for row in ricci],
        "ricci_flat": ricci_zero,
        "nonzero_lower_riemann_components": nonzero_count,
        "kretschmann": str(kret),
        "authority_effect": "None",
    }


def evaluate_kasner_vacuum_jet(
    exponents: Sequence[object] = _DEFAULT_KASNER_EXPONENTS,
    t: object = Fraction(1),
) -> dict[str, object]:
    """Evaluate a verified Kasner curved-vacuum jet (refusing non-Kasner exponents or t <= 0)."""
    validate_kasner_exponents(exponents, t)
    return evaluate_kasner_jet(exponents=exponents, t=t)


kasner_vacuum_jet = evaluate_kasner_vacuum_jet
curved_vacuum_test = evaluate_kasner_vacuum_jet
kasner_vacuum_benchmark = evaluate_kasner_vacuum_jet

__all__ = [
    "curved_vacuum_test",
    "evaluate_kasner_jet",
    "evaluate_kasner_vacuum_jet",
    "kasner_vacuum_benchmark",
    "kasner_vacuum_jet",
    "validate_kasner_exponents",
]
