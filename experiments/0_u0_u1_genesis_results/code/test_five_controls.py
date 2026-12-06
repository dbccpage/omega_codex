"""Drive five_controls.evaluate. Relations are checked on the returned values."""

from __future__ import annotations

import unittest
from fractions import Fraction

from five_controls import evaluate


class FiveControlsTest(unittest.TestCase):
    def test_shipped_relations(self) -> None:
        values = evaluate()
        self.assertEqual(values["F_quarter"], 0)
        self.assertEqual(values["F_three_quarters"], 0)
        self.assertEqual(values["F_half"], -1)
        self.assertEqual(values["F_probe"], values["F_probe_reflected"])
        self.assertEqual(values["G_zero"], 0)
        self.assertEqual(values["G_four"], 0)
        self.assertEqual(values["G_two"], -4)
        self.assertEqual(values["G_half"], Fraction(-7, 4))
        self.assertEqual(values["G_probe"], values["G_probe_reflected"])
        self.assertEqual(values["pair_mean"], values["center"])
        self.assertEqual(values["disp_left"], values["disp_right"])
        self.assertEqual(values["disp_left"], Fraction(1, 16))
        self.assertEqual(values["disp_right"], Fraction(1, 16))
        self.assertEqual(values["disp_total"], Fraction(1, 8))
        self.assertEqual(values["sum_a"], 6)
        self.assertEqual(values["sum_b"], 6)
        self.assertNotEqual(values["writing_a"], values["writing_b"])
        self.assertEqual(values["splits_two"], [])
        self.assertEqual(values["splits_three"], [])
        self.assertEqual(values["splits_six"], [(2, 4), (3, 3), (4, 2)])
        self.assertEqual(values["share_sum"], values["budget"])
        self.assertNotEqual(values["head_share"], values["equal_share"])
        self.assertGreater(values["excess_sum"], values["budget"])
        self.assertTrue(values["obstructs_differ"])
        self.assertFalse(values["obstructs_agree"])


if __name__ == "__main__":
    unittest.main()
