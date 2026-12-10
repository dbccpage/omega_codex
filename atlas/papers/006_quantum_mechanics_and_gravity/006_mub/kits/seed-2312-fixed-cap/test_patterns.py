"""Controls for the two finite inferences in the seed 2312 derivation."""

from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "manuscript/forced-rays/local-replacement"))
from integer_edges import phase_table
from pattern_geometry import row_intervals, row_margin, supported_bins


class PatternControls(unittest.TestCase):
    def test_exact_fourier_columns_on_bin_faces(self):
        table = phase_table()
        # Each Fourier phase lies at the lower endpoint of its closed interval.
        intervals = [row_intervals([[(32*r*c + 1) % 192 for r in range(1, 6)]], table)
                     for c in range(6)]
        for component in range(30):
            for sign in (-1, 1):
                weights = [0] * 30
                weights[component] = sign
                self.assertLessEqual(row_margin(range(6), intervals.__getitem__, weights), 0)

    def test_pairwise_support_without_a_six_colour_choice(self):
        colors = list(range(6))
        bins = [[0, 1] for _ in colors]
        # The first three binary labels would all have to differ.
        def pairs(a, b):
            rows = [2, 1] if b < 3 else [3, 3]
            return rows, rows
        self.assertIsNone(supported_bins(colors, bins, pairs))

    def test_localization_receives_all_possible_columns(self):
        colors = list(range(6))
        bins = [[0, 1] for _ in colors]
        # Both constant transversals extend to all six colours.
        self.assertEqual(supported_bins(colors, bins, lambda a, b: ([1, 2], [1, 2])), bins)


if __name__ == "__main__":
    unittest.main()
