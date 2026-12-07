"""Unit tests for verify_sn_arithmetic.py."""

from __future__ import annotations

import unittest

import verify_sn_arithmetic as vsa


class SnArithmeticChecksTests(unittest.TestCase):
    def test_repertoire_self_counting(self) -> None:
        res = vsa.check_repertoire_self_counting(max_stage=6)
        self.assertEqual(res["tower_stages_checked"], 6)
        self.assertTrue(res["counterexample_013"]["contains_own_count"])
        self.assertTrue(res["permutation_invariance_checked_4_items"])

    def test_balance_completion_and_countermodels(self) -> None:
        res = vsa.check_balance_completion_and_countermodels(bound=5)
        self.assertTrue(res["non_cancellative_bool_or_trans_fails"])
        self.assertEqual(res["non_associative_loop_lhs"], -2)
        self.assertEqual(res["non_associative_loop_rhs"], -1)
        self.assertEqual(res["policy_l3_batch_differences"][-1]["distinct_differences"], 11)

    def test_sn_encodings(self) -> None:
        res = vsa.check_sn_encodings(max_m=10)
        self.assertEqual(res["count_values"], 21)
        self.assertTrue(res["all_injective"])


if __name__ == "__main__":
    unittest.main()
