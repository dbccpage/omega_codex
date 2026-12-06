"""Mutation-sensitive unit tests for Chunk 4 (Auth, OpenTerms, CapabilityTriad, WDP interface)."""

from __future__ import annotations

import importlib.util
import pathlib
import sys
import unittest

CONTROLS_PATH = pathlib.Path(__file__).resolve().parents[1] / "controls" / "chunk4_auth_wdp_controls.py"
_SPEC = importlib.util.spec_from_file_location("chunk4_auth_wdp_controls", CONTROLS_PATH)
assert _SPEC is not None and _SPEC.loader is not None
ctrl = importlib.util.module_from_spec(_SPEC)
sys.modules["chunk4_auth_wdp_controls"] = ctrl
_SPEC.loader.exec_module(ctrl)


class Chunk4AuthWdpTests(unittest.TestCase):
    def test_auth_incompleteness_exact_agent_grid_and_replay_defeat(self) -> None:
        res = ctrl.check_auth_incompleteness_and_agent_boundary()
        self.assertFalse(res["self_adequate"])
        self.assertTrue(res["complete_adequate"])
        self.assertTrue(res["exact_grid_matches"])
        self.assertEqual(res["replay_wins_count"], 0)

        # Negative sensitivity: dropping any one of the 4 resources fails can_agent_win
        self.assertFalse(ctrl.can_agent_win(2, True, 2, 1))
        self.assertFalse(ctrl.can_agent_win(3, False, 2, 1))
        self.assertFalse(ctrl.can_agent_win(3, True, 1, 1))
        self.assertFalse(ctrl.can_agent_win(3, True, 2, 0))

    def test_open_terms_exhaustion_threshold_and_capability_triad(self) -> None:
        res = ctrl.check_open_terms_and_triad()
        self.assertIs(res["silent_cert"], True)
        self.assertEqual(res["live_in_range"], [False, False, False])
        self.assertTrue(res["out_of_range_hidden_mimics_silent"])
        self.assertTrue(res["steer_ok"])
        self.assertEqual(res["coupled_solution_count"], 0)
        self.assertEqual(res["inert_solutions"], {False: [False], True: [True]})

        # Positive sensitivity: raising D from 3 to 4 exposes hidden address n=3
        self.assertIs(ctrl.run_inspect_bounded(4, 3), False)

    def test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555(self) -> None:
        res = ctrl.check_wdp_interface_controls()
        self.assertEqual(res["gen_wdp_73_count"], 29771)
        self.assertEqual(res["tfq0581_far_left"], "decide0")
        self.assertEqual(res["tfq0581_sep_gap"], "abstainNoRule")
        self.assertEqual(res["tfq0581_far_right"], "decide1")
        self.assertEqual(res["tfq0581_overlap_mid"], "abstainNoRule")
        self.assertTrue(res["tfq0555_diag_zeros"])
        self.assertTrue(res["tfq0555_skew"])
        self.assertTrue(res["tfq0555_raising_ok"])
        self.assertEqual(res["tfq0555_broken_loop"], 1)
        self.assertEqual(res["frontier_count"], 13)


if __name__ == "__main__":
    unittest.main()

