"""Finite controls for OWE-11003 and OWE-11004. All participant answers are hypothetical."""

import unittest
from fractions import Fraction
from math import isqrt

from replay import branch_from_bounds, source_flight_bounds


def exact_root(value):
    """Positive or zero square root for the perfect squares used in these fixtures."""
    value = Fraction(value)
    root = Fraction(isqrt(value.numerator), isqrt(value.denominator))
    if root * root != value:
        raise ValueError(f"Expected a rational square, got {value}")
    return root


class EncounterTargets(unittest.TestCase):
    def test_same_reunion_counts_under_four_clock_rules(self):
        home = [(5, 5), (5, 5)]
        traveler = [(2, 8), (8, 2)]
        for legs in (home, traveler):
            self.assertEqual(tuple(map(sum, zip(*legs))), (10, 10))

        rules = [
            (min, (10, 4)),
            (lambda u, v: Fraction(u + v, 2), (10, 10)),
            (max, (10, 16)),
            (lambda u, v: exact_root(u * v), (10, 8)),
        ]
        for rule, expected in rules:
            with self.subTest(expected=expected):
                totals = tuple(sum(rule(u, v) for u, v in legs) for legs in (home, traveler))
                self.assertEqual(totals, expected)

    def test_two_leg_rate_and_stationary_radius_control(self):
        def elapsed(radius_in_schwarzschild_radii, signed_speed_over_c):
            lapse = exact_root(1 - 1 / radius_in_schwarzschild_radii)
            return 10 * lapse * exact_root(1 - signed_speed_over_c ** 2)

        inner, outer = Fraction(4, 3), Fraction(25, 9)
        speed = Fraction(3, 5)
        self.assertEqual((elapsed(inner, 0), elapsed(outer, 0)), (5, 8))
        traveler = (elapsed(inner, speed), elapsed(inner, -speed))
        self.assertEqual(traveler, (4, 4))
        self.assertEqual(sum(traveler) - 2 * elapsed(inner, 0), -2)

    def test_one_more_report_resolves_delivery(self):
        arrival = source_flight_bounds()
        packet = ("green", 101, 2)
        rows = []
        for offset in (0, 1):
            cutoff = Fraction(601, 2) + offset
            branch = branch_from_bounds(arrival, (cutoff, cutoff))
            self.assertIn(branch, ("measure", "communicate"))
            received = branch == "communicate"
            for sealed_answer in ("yes", "no"):
                rows.append((packet, offset, received, sealed_answer))

        self.assertEqual({delivery for _, _, delivery, _ in rows}, {False, True})
        for bit in (0, 1):
            same_packet = [row for row in rows if row[:2] == (packet, bit)]
            self.assertEqual({delivery for _, _, delivery, _ in same_packet}, {bit == 1})
            self.assertEqual({answer for _, _, _, answer in same_packet}, {"yes", "no"})


if __name__ == "__main__":
    unittest.main()
