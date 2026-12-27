"""Mutation-sensitive unit tests for Chunk 3 (FOC gluing/monodromy & Signed Bell) controls."""

from __future__ import annotations

from fractions import Fraction
import importlib.util
import pathlib
import sys
import unittest

CONTROLS_PATH = pathlib.Path(__file__).resolve().parents[1] / "controls" / "chunk3_foc_bell_controls.py"
_SPEC = importlib.util.spec_from_file_location("chunk3_foc_bell_controls", CONTROLS_PATH)
assert _SPEC is not None and _SPEC.loader is not None
ctrl = importlib.util.module_from_spec(_SPEC)
sys.modules["chunk3_foc_bell_controls"] = ctrl
_SPEC.loader.exec_module(ctrl)


class Chunk3FocBellTests(unittest.TestCase):
    def test_monodromy_chromaticity_and_cochain_exactness(self) -> None:
        res = ctrl.check_monodromy_and_gluing()
        self.assertEqual(res["twisted_global_sections"], [])
        self.assertEqual(res["flat_global_sections"], [(False, False, False), (True, True, True)])
        self.assertEqual(res["valid_two_tag_count"], 0)
        self.assertTrue(res["three_tag_valid"])
        self.assertTrue(res["z2_coboundaries_eq_even"])
        self.assertEqual(res["z2_coboundary_count"], 4)
        self.assertEqual(res["path_tree_residual"], Fraction(0))
        self.assertEqual(res["min_l1_222_over_Z"], Fraction(6))

        # Positive mutation control: removing the closing twist yields 2 global sections
        untwisted = [
            (c0, c1, c2)
            for c0 in (False, True)
            for c1 in (False, True)
            for c2 in (False, True)
            if ctrl.twist_trans(0, 1, c0) == c1 and ctrl.twist_trans(1, 2, c1) == c2
        ]
        self.assertEqual(len(untwisted), 2)

    def test_signed_bell_negative_mass_and_five_14_5_separation(self) -> None:
        res = ctrl.check_signed_bell_and_five_14_5()
        self.assertTrue(res["all_chsh_pm_two"])
        self.assertEqual(res["signed_total_W"], 16)
        self.assertEqual(res["signed_neg_mass_N"], 8)
        self.assertTrue(res["two_N_ge_W"])
        self.assertEqual(res["weighted_corrs"], [16, 16, 16, -16])
        self.assertTrue(res["four_tuples_distinct"])
        self.assertTrue(res["all_four_scores_14_5"])
        self.assertEqual(res["q2_cells_count"], 16)
        self.assertTrue(res["q2_cells_all_positive"])
        self.assertTrue(res["ineq_14_gt_10"])
        self.assertTrue(res["ineq_196_lt_200"])

        # Negative control: correlator > 1 creates negative cell probability
        bad_cells = [Fraction(1 + x * y * Fraction(6, 5), 4) for x in (-1, 1) for y in (-1, 1)]
        self.assertTrue(any(c < 0 for c in bad_cells))


if __name__ == "__main__":
    unittest.main()

