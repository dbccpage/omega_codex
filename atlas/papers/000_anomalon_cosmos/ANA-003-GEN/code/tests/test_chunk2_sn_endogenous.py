"""Mutation-sensitive unit tests for Chunk 2 (`S(n)`, capacity, horizon, endogenous) controls."""

from __future__ import annotations

import importlib.util
import pathlib
import sys
import unittest

CONTROLS_PATH = pathlib.Path(__file__).resolve().parents[1] / "controls" / "chunk2_sn_endogenous_controls.py"
_SPEC = importlib.util.spec_from_file_location("chunk2_sn_endogenous_controls", CONTROLS_PATH)
assert _SPEC is not None and _SPEC.loader is not None
ctrl = importlib.util.module_from_spec(_SPEC)
sys.modules["chunk2_sn_endogenous_controls"] = ctrl
_SPEC.loader.exec_module(ctrl)


class Chunk2SnEndogenousTests(unittest.TestCase):
    def test_sense_three_way_separation_and_table_b_refutations(self) -> None:
        res = ctrl.check_sense_three_way_separation()
        self.assertEqual(res["unconstrained_nondescent_roundtrip"], ("accepted", ("ground", 0)))
        self.assertEqual(res["repaired_nondescent_roundtrip"], ("accepted", ("non_descent", 0)))
        self.assertEqual(res["transport_extension_count"], 4)
        self.assertTrue(res["f26_to_f2_collision_at_0_2"])
        self.assertTrue(res["sn_pi0_0_ne_1"])
        self.assertEqual(res["stage0_base_card_matches"], [])
        self.assertEqual(res["stage2_base_card_matches"], [])

        # Positive mutation control: stage 5 matches base_card(1) = 1 + 1 + 3 = 5, confirming carrierCard != baseCard specifically at stages 0,2
        self.assertEqual(ctrl.CARRIER_CARD[5], ctrl.base_card(1))

    def test_capacity_pigeonhole_and_frugal_backlog(self) -> None:
        res = ctrl.check_capacity_and_backlog()
        self.assertEqual(res["inj_3_to_2"], 0)
        self.assertEqual(res["inj_4_to_3"], 0)
        self.assertEqual(res["inj_2_to_2"], 2)
        self.assertTrue(res["backlog_all_positive"])
        self.assertTrue(res["deltas_match_2n_minus_1"])
        self.assertEqual(res["backlog_0_to_8"][0], 1)

    def test_horizon_separation_and_one_copy_disturbance_sensitivity(self) -> None:
        res = ctrl.check_horizon_and_disturbance()
        for t in range(5):
            self.assertFalse(res["horizon_results"][t]["depth_T_resolves"], msg=f"T={t}")
            self.assertTrue(res["horizon_results"][t]["depth_T_plus_1_resolves"], msg=f"T={t}")
        self.assertEqual(res["depth2_tree_count"], 128)
        self.assertEqual(res["xor_solvers_disturb_count"], 0)
        # Positive mutation control: removing destructive erasure allows XOR recovery at depth 2
        self.assertGreater(res["xor_solvers_nondisturb_count"], 0)
        self.assertEqual(res["distinct_pairs_separated_by_1_action"], 6)

    def test_endogenous_self_improvement_and_mirror_transversality(self) -> None:
        res = ctrl.check_endogenous_and_mirror()
        self.assertFalse(res["no_build_separates_a"])
        self.assertTrue(res["build_recover_a_all8"])
        self.assertFalse(res["any_seq_separates_b_without_inspectB"])
        # Positive mutation control: supplying inspectB unlocks targetB
        self.assertTrue(res["with_inspectB_recovers_all8"])
        self.assertEqual(res["echo_image_count"], 2)
        self.assertEqual(res["transverse_image_count"], 4)


if __name__ == "__main__":
    unittest.main()

