"""Failed sameness vs non-interchangeability, absence of intrinsic order, and cohomological excess.

AuthorityEffect: None; not PROVED; finite distinction and sameness refinement mechanics.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Callable, Sequence

from .core import require_fraction


def is_interchangeable(
    same_pred: Callable[[object, object], bool],
    p: object,
    q: object,
    carrier: Sequence[object],
) -> bool:
    """Check if presentations p and q are interchangeable under sameness predicate across carrier."""
    for r in carrier:
        if same_pred(p, r) != same_pred(q, r):
            return False
        if same_pred(r, p) != same_pred(r, q):
            return False
    return True


def verify_failed_sameness_properties(
    same_pred: Callable[[object, object], bool],
    p: object,
    q: object,
    carrier: Sequence[object],
) -> dict[str, bool]:
    """Verify the formal properties of failed sameness (TFQ-0536 / WDP-CH01-P01)."""
    val = same_pred(p, q)
    if val:
        raise ValueError(f"Expected failed sameness on ({p}, {q}), got True")

    interchangeable = is_interchangeable(same_pred, p, q, carrier)
    not_equal = (p != q)

    # Absence of intrinsic order: under any symmetric predicate, failure is symmetric
    symm = (same_pred(p, q) == same_pred(q, p))

    return {
        "failed_predicate": True,
        "not_interchangeable": not interchangeable,
        "distinct_presentations": not_equal,
        "symmetric_no_order": symm,
    }


def loop_excess(excess_fn: Callable[[object, object], object], x: object) -> Fraction:
    """Compute loop excess e(x, x)."""
    return require_fraction(excess_fn(x, x), "loop_excess")


def two_way_excess(excess_fn: Callable[[object, object], object], x: object, y: object) -> Fraction:
    """Compute two-way excess e(x, y) + e(y, x)."""
    return require_fraction(excess_fn(x, y), "e(x, y)") + require_fraction(excess_fn(y, x), "e(y, x)")


def triangle_circulation(
    excess_fn: Callable[[object, object], object],
    x: object,
    y: object,
    z: object,
) -> Fraction:
    """Compute triangle circulation e(x, y) + e(y, z) + e(z, x)."""
    return (
        require_fraction(excess_fn(x, y), "e(x, y)")
        + require_fraction(excess_fn(y, z), "e(y, z)")
        + require_fraction(excess_fn(z, x), "e(z, x)")
    )


def antisymmetrized_excess(
    excess_fn: Callable[[object, object], object],
    x: object,
    y: object,
) -> Fraction:
    """Compute antisymmetrized excess delta_-(x, y) = e(x, y) - e(y, x)."""
    return require_fraction(excess_fn(x, y), "e(x, y)") - require_fraction(excess_fn(y, x), "e(y, x)")


def verify_raising_maps_to_coboundary(
    e_fn: Callable[[object, object], object],
    g_fn: Callable[[object], object],
    x: object,
    y: object,
) -> bool:
    """Verify that Derivation 23 raising e'(x, y) = e(x, y) + g(x) - g(y) maps to coboundary 2(g(x) - g(y))."""
    e_xy = require_fraction(e_fn(x, y), "e(x, y)")
    e_yx = require_fraction(e_fn(y, x), "e(y, x)")
    gx = require_fraction(g_fn(x), "g(x)")
    gy = require_fraction(g_fn(y), "g(y)")

    delta_orig = e_xy - e_yx

    e_prime_xy = e_xy + gx - gy
    e_prime_yx = e_yx + gy - gx
    delta_prime = e_prime_xy - e_prime_yx

    expected_shift = Fraction(2, 1) * (gx - gy)
    return (delta_prime - delta_orig) == expected_shift
