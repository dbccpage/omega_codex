from __future__ import annotations

import unittest

from alpha_engine.claim_gate import assess, examples


class TestClaimGate(unittest.TestCase):
    def test_examples_statuses(self) -> None:
        out = examples()
        self.assertEqual(out["labelled_uncertainty"]["status"], "CONJECTURE")
        self.assertEqual(out["true_finite_claim"]["status"], "CERTIFIED")
        self.assertEqual(out["false_promotion"]["status"], "REFUSED")
        self.assertEqual(out["uncheckable_physical_claim"]["status"], "REFUSED")

    def test_claimed_status_has_no_authority(self) -> None:
        result = assess({"kind": "all_reality_derived", "claimed_status": "CERTIFIED"})
        self.assertEqual(result["status"], "REFUSED")

    def test_conjecture_never_certified(self) -> None:
        result = assess({"kind": "conjecture", "text": "maybe"})
        self.assertNotEqual(result["status"], "CERTIFIED")


if __name__ == "__main__":
    unittest.main()
