"""Independent checks for the computational SAME/DIFFERENT experiment in the appendix."""

import unittest
from itertools import product
from math import cos, pi, sqrt

from switched_pad import (
    GAP, SIGNS, VISIBILITY, clock_rates, contrast, decision_cells, display_movie,
    hue_only, instrument_cells, joint_ballot, pad_report, score_ballots, slope_only,
)


class SwitchedPadTests(unittest.TestCase):
    def test_matched_movie_and_transfer_on_a_new_push(self):
        for hue, slope in product(SIGNS, repeat=2):
            for train in product((-1, 0, 1), repeat=3):
                reflected = [-u for u in train]
                self.assertEqual(display_movie(hue, slope, train),
                                 display_movie(hue, -slope, reflected))
            self.assertNotEqual(display_movie(hue, slope, (1,)), display_movie(hue, -slope, (1,)))
            self.assertAlmostEqual(hue_only(hue, slope), 0.03 * hue)
            self.assertAlmostEqual(slope_only(hue, slope), 0.02 * slope)
            self.assertNotEqual(pad_report(hue, slope), pad_report(hue, -slope))
            self.assertNotEqual(pad_report(hue, slope), pad_report(-hue, slope))

    def test_orbital_rivals_with_axes_and_beacon_gate_held_fixed(self):
        curved, flat, potential = clock_rates()
        for actual, expected in zip((curved, flat, potential),
                                    (0.1108195120, 0.0507531825, 0.1046365880)):
            self.assertAlmostEqual(actual, expected, places=9)
        gate = (25 * pi / 2) / (GAP * (curved - flat))
        self.assertAlmostEqual(gate, 1.040516384, places=8)
        self.assertAlmostEqual(gate * curved, 0.115309518, places=8)
        e = VISIBILITY / sqrt(2)
        flat_cells = instrument_cells(GAP * gate * (flat - curved))
        for observed, expected in zip(flat_cells, (e, -e, -e, -e)):
            self.assertAlmostEqual(observed, expected, places=12)
        potential_phase = GAP * gate * (potential - curved)
        self.assertAlmostEqual(abs(potential_phase), 4.042245628, places=8)
        potential_decisions = decision_cells(instrument_cells(potential_phase))
        expected_peak = 2 * sqrt(2) * VISIBILITY * 0.848256
        self.assertAlmostEqual(contrast(potential_decisions), expected_peak * cos(potential_phase))
        self.assertAlmostEqual(contrast(potential_decisions), -1.460355, places=6)

    def test_forward_ballot_law_against_independent_factorization(self):
        def interaction(table):
            return sum(a * b * table(a, b) for a, b in product(SIGNS, repeat=2)) / 4

        weight = interaction(joint_ballot) * interaction(pad_report)**2
        self.assertAlmostEqual(weight, 0.848256)
        for rotor, magnitude in [(False, VISIBILITY / sqrt(2)), (True, VISIBILITY / 2)]:
            raw = instrument_cells(0, rotor=rotor)
            switched = decision_cells(raw)
            for index, signed in enumerate((1, 1, 1, -1)):
                self.assertAlmostEqual(raw[index], signed * magnitude)
                self.assertAlmostEqual(switched[index], weight * signed * magnitude)
        for residual in (-pi / 3, pi / 7):
            raw = instrument_cells(residual)
            self.assertAlmostEqual(contrast(decision_cells(raw)),
                                   2 * sqrt(2) * weight * VISIBILITY * cos(residual))

    def test_one_role_or_a_constant_verdict_removes_each_switched_mean(self):
        raw = instrument_cells(0)
        self.assertAlmostEqual(contrast(raw), 2 * sqrt(2) * VISIBILITY)
        for reduction in (hue_only, slope_only):
            for left, right in ((reduction, reduction), (pad_report, reduction)):
                for mean in decision_cells(raw, left, right):
                    self.assertAlmostEqual(mean, 0, places=12)
        for mean in decision_cells(raw, ballot=lambda a, b: 1):
            self.assertAlmostEqual(mean, 0, places=12)

    def test_scorer_uses_the_issued_verdict_and_counts_every_row(self):
        rows = [(0, 0, 1, 1, 1), (0, 0, -1, 1, 1), (0, 1, -1, 1, -1),
                (1, 0, 1, -1, -1), (1, 1, -1, -1, -1)]
        means, counts = score_ballots(rows)
        self.assertEqual(means, (0, 1, 1, -1))
        self.assertEqual(counts, (2, 1, 1, 1))
        self.assertEqual(contrast(means), 3)
        with self.assertRaises(ValueError):
            score_ballots(rows[:-1])
        with self.assertRaises(ValueError):
            score_ballots(rows + [(0, 1, 1, -1, 0)])


if __name__ == "__main__":
    unittest.main()
