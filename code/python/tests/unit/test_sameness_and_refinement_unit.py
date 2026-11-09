"""Unit tests for wdp.sameness_and_refinement: failed sameness, interchangeability, and excess."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.sameness_and_refinement import (
    antisymmetrized_excess,
    is_interchangeable,
    loop_excess,
    triangle_circulation,
    two_way_excess,
    verify_failed_sameness_properties,
    verify_raising_maps_to_coboundary,
)


def test_failed_sameness_not_interchangeable():
    # Symmetric equality predicate on tokens {0, 1, 2}
    def same_eq(a: object, b: object) -> bool:
        return a == b

    carrier = [0, 1, 2]
    # Under same_eq, 0 and 1 fail sameness: same_eq(0, 1) == False
    assert not same_eq(0, 1)

    # They must not be interchangeable
    assert is_interchangeable(same_eq, 0, 1, carrier) is False

    # Identity is interchangeable with itself
    assert is_interchangeable(same_eq, 0, 0, carrier) is True

    # Check verified properties
    props = verify_failed_sameness_properties(same_eq, 0, 1, carrier)
    assert props["failed_predicate"] is True
    assert props["not_interchangeable"] is True
    assert props["distinct_presentations"] is True
    assert props["symmetric_no_order"] is True


def test_cohomological_excess():
    # Sample excess function e(x, y)
    excess_table = {
        ("A", "A"): Fraction(0, 1),
        ("A", "B"): Fraction(3, 1),
        ("B", "A"): Fraction(1, 1),
        ("B", "C"): Fraction(2, 1),
        ("C", "A"): Fraction(4, 1),
    }

    def e_fn(x: object, y: object) -> Fraction:
        return excess_table.get((x, y), Fraction(0, 1))

    # Loop excess e(A, A) = 0
    assert loop_excess(e_fn, "A") == Fraction(0, 1)

    # Two-way excess: e(A, B) + e(B, A) = 3 + 1 = 4
    assert two_way_excess(e_fn, "A", "B") == Fraction(4, 1)

    # Triangle circulation: e(A, B) + e(B, C) + e(C, A) = 3 + 2 + 4 = 9
    assert triangle_circulation(e_fn, "A", "B", "C") == Fraction(9, 1)

    # Antisymmetrized excess: e(A, B) - e(B, A) = 3 - 1 = 2
    assert antisymmetrized_excess(e_fn, "A", "B") == Fraction(2, 1)


def test_raising_maps_to_coboundary():
    # e(x, y) = 5
    def e_fn(x: object, y: object) -> Fraction:
        return Fraction(5, 1) if (x, y) == ("u", "v") else Fraction(2, 1)

    # Potential g(u) = 10, g(v) = 3
    def g_fn(x: object) -> Fraction:
        return Fraction(10, 1) if x == "u" else Fraction(3, 1)

    assert verify_raising_maps_to_coboundary(e_fn, g_fn, "u", "v") is True
