"""Mutation-sensitive unit tests for Chunk 1 Rungs 0-1 controls."""

from __future__ import annotations

from dataclasses import replace
import importlib.util
import json
import pathlib
import sys
import tempfile
import unittest

CONTROLS_PATH = pathlib.Path(__file__).resolve().parents[1] / "controls" / "chunk1_rungs01_controls.py"
_SPEC = importlib.util.spec_from_file_location("chunk1_rungs01_controls", CONTROLS_PATH)
assert _SPEC is not None and _SPEC.loader is not None
ctrl = importlib.util.module_from_spec(_SPEC)
sys.modules["chunk1_rungs01_controls"] = ctrl
_SPEC.loader.exec_module(ctrl)


class Chunk1Rungs01Tests(unittest.TestCase):
    def test_angle_bracket_four_states_separate(self) -> None:
        states = {
            ctrl.parse_angle_bracket_four_states(None),
            ctrl.parse_angle_bracket_four_states(""),
            ctrl.parse_angle_bracket_four_states("<>"),
            ctrl.parse_angle_bracket_four_states("<a,b>"),
        }
        self.assertEqual(len(states), 4)
        self.assertEqual(ctrl.parse_angle_bracket_four_states("<>"), ("literal_mark", ()))
        self.assertEqual(ctrl.parse_angle_bracket_four_states("<a,b>"), ("carrier_occurrence", (0, 1)))

        for malformed in ("word", "<a,>", "<,>", "< >"):
            with self.subTest(malformed=malformed), self.assertRaises(ValueError):
                ctrl.parse_angle_bracket_four_states(malformed)

    def test_non_transitive_quotients_blocked_and_mutation_restores(self) -> None:
        res = ctrl.check_non_transitive_quotient_obstruction()
        self.assertEqual(res["total_maps"], 27)
        self.assertEqual(res["g3_valid_maps"], [])
        self.assertEqual(res["near_cm_valid_maps"], [])
        self.assertTrue(res["near_cm_witness_01"])
        self.assertTrue(res["near_cm_witness_12"])
        self.assertFalse(res["near_cm_witness_02"])
        self.assertEqual(res["eq_valid_count"], 6)
        self.assertEqual(res["const_valid_count"], 3)

        # Positive mutation control: relaxing tolerance from 1 cm to 2 cm restores transitivity
        mutated_maps = ctrl.find_quotient_maps(
            3, lambda x, y: ctrl.near_cm(x, y, lengths=(10, 11, 12), tol=2)
        )
        self.assertEqual(len(mutated_maps), 3)

    def test_grok_l6_map_invalidation_exact_six_of_twenty_seven(self) -> None:
        res = ctrl.check_grok_l6_map_invalidation()
        self.assertEqual(res["total_maps"], 27)
        self.assertFalse(res["coarse_001_passes"])
        self.assertEqual(res["survivor_count"], 6)
        self.assertTrue(res["all_survivors_bijective"])

        # Mutation control: collapsing update g=(0,2,1) to identity (0,1,2) allows non-bijective maps
        mutated = ctrl.check_grok_l6_map_invalidation(g=(0, 1, 2), pair=(1, 2))
        self.assertGreater(mutated["survivor_count"], 6)
        self.assertFalse(mutated["all_survivors_bijective"])

    def test_u0_decision_memory_real_census_and_sensitivity(self) -> None:
        res = ctrl.check_u0_decision_memory_census()
        self.assertEqual(res["total_histories"], 16)
        self.assertEqual(res["verified_count"], 13)
        self.assertEqual(res["verified_write_count"], 4)
        self.assertEqual(res["verified_nonwrite_count"], 9)
        self.assertEqual(res["disagreeing_verified_pairs_count"], 36)
        self.assertEqual(
            res["verified_write_names"],
            ["concern_only", "current", "liv_reendorses", "missing_ack"],
        )

        # Sensitivity control: reclassifying ACK_MISSING changes counts from 4*9=36 to 3*10=30
        sens = ctrl.check_u0_decision_memory_census(write_effects=frozenset({"APPLIED"}))
        self.assertEqual(sens["verified_write_count"], 3)
        self.assertEqual(sens["verified_nonwrite_count"], 10)
        self.assertEqual(sens["disagreeing_verified_pairs_count"], 30)

        # Synthetic mutation check on JSON copy: mutating wrong_reference from Verified drops to 12
        dm_dir = ctrl.REPO_ROOT / "atlas" / "papers" / "000_anomalon_cosmos" / "ANA-003-GEN" / "docs" / "u0_decision_memory"
        with tempfile.TemporaryDirectory() as tmpdir:
            mutated_rev = json.loads((dm_dir / "reference_review.json").read_text(encoding="utf-8"))
            mutated_rev["new_histories"]["wrong_reference"]["finding"] = "Rejected"
            rev_tmp = pathlib.Path(tmpdir) / "ref.json"
            rev_tmp.write_text(json.dumps(mutated_rev), encoding="utf-8")
            mutated_res = ctrl.check_u0_decision_memory_census(review_path=rev_tmp)
            self.assertEqual(mutated_res["verified_count"], 12)
            self.assertEqual(mutated_res["disagreeing_verified_pairs_count"], 32)

    def test_finite_fiber_factorization_and_collision(self) -> None:
        res = ctrl.check_finite_fiber_factorization()
        self.assertFalse(res["first_lost_factors"])
        self.assertTrue(res["doubled_descends_factors"])
        self.assertEqual(res["doubled_factor_map"], {0: 0, 2: 4, 1: 2})

    def test_u1_r2l_minimality_and_mutation_controls(self) -> None:
        res = ctrl.check_u1_r2l_minimality()
        self.assertFalse(res["cost0_valid"])
        self.assertEqual(res["cost1_valid_count"], 0)
        self.assertTrue(res["cost2_arity_le1_matches_marked_alternatives"])
        self.assertTrue(res["delta_bl_valid"])
        self.assertTrue(res["delta_bd_valid"])
        self.assertGreaterEqual(res["cost2_arity2_valid_count"], 2)
        self.assertTrue(res["reversed_order_returns_none"])
        self.assertFalse(res["erased_separable"])
        self.assertTrue(res["exchange_valid"])
        self.assertEqual(res["exchange_cost"], (3, 2))
        self.assertEqual(len(res["marked_alpha_insts"]), 1)

        unary = ctrl.apply_delta(ctrl.R2L, ctrl.DELTA_MARKED_ALPHA)
        self.assertEqual(ctrl.apply_item(unary, ("newInst", 0, (0,))), unary)
        both = ctrl.apply_item(unary, ("newInst", 0, (1,)))
        self.assertFalse(ctrl.separable(both, 0, 1))
        for invalid in (("newInst", -1, (0,)), ("newInst", 0, (-1,)), ("newRuleAll", -1)):
            self.assertIsNone(ctrl.apply_item(unary, invalid))
        ruled = ctrl.apply_item(unary, ("newRuleAll", 0))
        self.assertEqual(ctrl.apply_item(ruled, ("newRuleAll", 0)), ruled)

        # Check the exact diagonal fixture and a populated binary form.
        diagonal = ctrl.apply_delta(ctrl.R2L, ctrl.DELTA_BD)
        self.assertEqual(diagonal.insts, ((0, (0, 0)),))
        self.assertTrue(ctrl.separable(diagonal, 0, 1))
        full = ctrl.apply_delta(ctrl.R2L, ctrl.DELTA_BL +
                                (("newInst", 0, (0, 0)), ("newInst", 0, (1, 0)), ("newInst", 0, (1, 1))))
        self.assertFalse(ctrl.separable(full, 0, 1))

        # Negative mutation: invalid arity-0 form fails
        self.assertIsNone(ctrl.apply_delta(ctrl.R2L, (("newForm", 0), ("newInst", 0, ()))))

    def test_bypass_contact_defeats_and_single_bit_sensitivity(self) -> None:
        res = ctrl.check_bypass_contact_defeats()
        self.assertTrue(res["live_wired"]["warrants_answered"])
        for defeat in ("tapped", "cue_stroke", "replay", "disjoint"):
            self.assertFalse(res[defeat]["warrants_answered"], msg=defeat)
            self.assertTrue(res[defeat]["warrants_orbit"], msg=defeat)

        live = ctrl.BYPASS_MODELS["live_wired"]
        for field in ("named_peer", "current_sample", "released_by_choice", "selected_present"):
            mutated = replace(live, **{field: False})
            self.assertFalse(mutated.warrants_answered(), msg=field)
            self.assertTrue(mutated.warrants_orbit(), msg=field)
        self.assertFalse(replace(live, covered=False).warrants_answered())
        self.assertFalse(replace(live, bypass_loaded=True).warrants_answered())
        self.assertTrue(replace(live, bypass_loaded=True, bypass_reported=True).warrants_answered())
        self.assertEqual({k for k, h in ctrl.BYPASS_MODELS.items() if not h.bypass_terms()}, {"replay"})


if __name__ == "__main__":
    unittest.main()
