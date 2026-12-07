"""Regression and adversarial mutation tests for bisim_checker.py."""

from __future__ import annotations

import unittest

import bisim_checker as bc


class BisimCheckerTests(unittest.TestCase):
    def test_lamp_device_separates_wired_and_retains_paint_ambiguity(self) -> None:
        lamp = bc.make_lamp_system()
        sep = bc.check_pair(lamp, (True, False), (False, False))
        self.assertEqual(sep["status"], "SEPARATED")
        self.assertEqual(sep["separating_actions"], ["pressButton"])
        self.assertTrue(sep["replay"]["separates"])

        inv = bc.check_pair(lamp, (True, False), (True, True))
        self.assertEqual(inv["status"], "INVARIANT")
        self.assertTrue(inv["audit"]["valid_invariant"])

    def test_probe_base_learns_r_but_cannot_separate_b(self) -> None:
        base = bc.make_probe_system(include_coupled=False)
        sep_r = bc.check_pair(base, (False, False, False), (False, True, False))
        self.assertEqual(sep_r["status"], "SEPARATED")
        self.assertEqual(sep_r["separating_actions"], ["buildMeter", "readR"])
        self.assertTrue(sep_r["replay"]["separates"])

        inv_b = bc.check_pair(base, (False, False, False), (True, False, False))
        self.assertEqual(inv_b["status"], "INVARIANT")
        self.assertTrue(inv_b["audit"]["valid_invariant"])
        self.assertEqual(inv_b["audit"]["relation_size"], 4)

        sym = bc.check_symmetry(base, lambda s: (not s[0], s[1], s[2]))
        self.assertTrue(sym["is_symmetry"])
        self.assertEqual(sym["states_checked"], 8)

    def test_probe_coupled_breaks_symmetry_and_separates_b(self) -> None:
        coupled = bc.make_probe_system(include_coupled=True)
        sep_b = bc.check_pair(coupled, (False, False, False), (True, False, False))
        self.assertEqual(sep_b["status"], "SEPARATED")
        self.assertEqual(sep_b["separating_actions"], ["buildMeter", "coupleMeter"])
        self.assertTrue(sep_b["replay"]["separates"])

        sym = bc.check_symmetry(coupled, lambda s: (not s[0], s[1], s[2]))
        self.assertFalse(sym["is_symmetry"])
        self.assertTrue(any("obs_eq:" in f and "coupleMeter" in f for f in sym["failures"]))

    def test_availability_mismatch_is_detected_and_replayed(self) -> None:
        sys = bc.FiniteAdaptiveSystem(
            name="avail_diff",
            states=(0, 1),
            actions=("probe",),
            init=lambda _s: "same",
            avail=lambda s, _a: s == 0,
            obs=lambda _s, _a: "ok",
            step=lambda s, _a: s,
        )
        res = bc.check_pair(sys, 0, 1)
        self.assertEqual(res["status"], "SEPARATED")
        self.assertEqual(res["replay"]["reason"], "availability_mismatch")

    def test_audit_catches_incomplete_or_broken_invariant_relation(self) -> None:
        base = bc.make_probe_system(include_coupled=False)
        # Missing reachable step closure (only contains the start pair)
        broken = bc.audit_invariant_relation(
            base,
            {((False, False, False), (True, False, False))},
            (False, False, False),
            (True, False, False),
        )
        self.assertFalse(broken["valid_invariant"])
        self.assertTrue(any("step_pres_failed:" in f for f in broken["failures"]))

        # Broken obs_eq on coupled system
        coupled = bc.make_probe_system(include_coupled=True)
        full_b_pairs = {
            ((False, r, m), (True, r, m))
            for r in (False, True)
            for m in (False, True)
        }
        broken_obs = bc.audit_invariant_relation(
            coupled,
            full_b_pairs,
            (False, False, False),
            (True, False, False),
        )
        self.assertFalse(broken_obs["valid_invariant"])
        self.assertTrue(any("obs_eq_failed:" in f for f in broken_obs["failures"]))


if __name__ == "__main__":
    unittest.main()
