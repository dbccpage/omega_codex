"""Checks for the S4b retained-record replay. AuthorityEffect: None."""

import inspect
import json
import unittest
from fractions import Fraction as Q

import s4b_participation_record as replay


class ParticipationRecordTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = replay.run()

    def test_policy_sees_only_the_record_and_the_shared_bands(self):
        parameters = list(inspect.signature(replay.decision_policy).parameters)
        self.assertEqual(parameters, ["record", "bands"])
        source = inspect.getsource(replay.decision_policy)
        self.assertNotIn("declared_inlet", source)
        self.assertNotIn("349", source)
        self.assertNotIn("fixture", source)

    def test_reproduces_the_committed_pair_and_shared_boundary(self):
        reviewer = self.report["reviewer_only"]
        self.assertEqual([row["declared_inlet"] for row in reviewer], ["349/10", "166/5"])
        self.assertEqual([row["sheet"] for row in reviewer], ["sector_wise_short_arc"] * 2)
        self.assertLess(Q(reviewer[0]["bracket"][1]), Q(reviewer[1]["bracket"][0]))
        boundary = self.report["boundary"]
        self.assertEqual(boundary["boundary_edge_count"], 64)
        self.assertTrue(boundary["boundary_squares_equal"])
        self.assertTrue(boundary["interior_squares_differ"])
        self.assertEqual(self.report["instrument_kind"], "CERTIFIED_MODEL_INTERVAL")
        self.assertFalse(self.report["discharges_obligation"])
        self.assertEqual(self.report["capstone"], "UNRESOLVED")
        self.assertEqual(self.report["base_commit"], replay.BASE_COMMIT)

    def test_retained_erased_and_exchanged_scores(self):
        rows = {(row["preparation_inlet"], row["mode"]): row for row in self.report["replays"]}
        self.assertEqual(len(rows), 6)
        for inlet in ("349/10", "166/5"):
            retained = rows[inlet, "retained"]
            erased = rows[inlet, "erased"]
            exchanged = rows[inlet, "exchanged"]
            self.assertEqual(retained["supplied_record"], retained["detector_outcome"])
            self.assertEqual(retained["action"], replay.ACTIONS[retained["preparation_class"]])
            self.assertEqual(retained["score"], 1)
            self.assertIsNone(erased["supplied_record"])
            self.assertEqual(erased["detector_outcome"], retained["detector_outcome"])
            self.assertEqual(erased["action"], replay.ABSTAIN)
            self.assertEqual(erased["score"], 0)
            self.assertEqual(exchanged["detector_outcome"], retained["detector_outcome"])
            self.assertNotEqual(exchanged["supplied_record"], exchanged["detector_outcome"])
            self.assertEqual(
                exchanged["action"],
                replay.ACTIONS[1 - exchanged["preparation_class"]],
            )
            self.assertEqual(exchanged["score"], 0)
            self.assertEqual(exchanged["leaking_control_score"], 1)
            encoded = json.dumps(exchanged["supplied_record"])
            self.assertNotIn("349/10", encoded)
            self.assertNotIn("166/5", encoded)

    def test_frame_agreement_inlet_change_and_clock_collision(self):
        frame = self.report["frame"]
        self.assertTrue(frame["actions_agree"])
        self.assertTrue(frame["inlet_change_disjoints_readouts"])
        self.assertFalse(frame["sheet_change"]["same_interval"])
        self.assertFalse(frame["sheet_change_actions"]["agree"])
        self.assertTrue(frame["rational_return_frame"]["frame_covariance"])
        self.assertIn("not the inlet spin product", frame["rational_return_frame"]["carrier"])
        jt = self.report["jt_clock_control"]
        self.assertTrue(jt["clock_reports_identical"])
        self.assertFalse(jt["uses_paper_finite_dimensionality_claim"])
        overlaps = {(tuple(item["pair"])): tuple(item["overlap"]) for item in jt["overlaps"]}
        self.assertEqual(overlaps[(0, 0)], ("1", "0"))
        self.assertEqual(overlaps[(0, 1)], ("0", "0"))
        self.assertTrue(jt["colliding_pair"]["clock_report_equal"])
        self.assertFalse(jt["colliding_pair"]["phase_index_equal"])

    def test_dark_copy_of_the_public_transcript(self):
        dark = self.report["dark_copy"]
        self.assertTrue(dark["public_histories_equal"])
        self.assertEqual(dark["stalks"], [False, True])
        self.assertFalse(dark["constitutive_law_proposed"])
        self.assertTrue(self.report["verdicts"]["G5"].startswith("SCOPED"))
        self.assertTrue(self.report["verdicts"]["G6"].startswith("SCOPED"))
        self.assertTrue(self.report["verdicts"]["G7"].startswith("UNDERDETERMINED"))


if __name__ == "__main__":
    unittest.main()
