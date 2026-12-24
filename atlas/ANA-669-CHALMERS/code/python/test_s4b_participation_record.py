"""Checks for the S4b retained-record replay. AuthorityEffect: None."""

import inspect
import json
import unittest
from fractions import Fraction as Q
from unittest.mock import patch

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
            other = next(
                row for row in rows.values()
                if row["mode"] == "retained" and row["preparation_inlet"] != inlet
            )
            self.assertEqual(exchanged["supplied_record"], other["detector_outcome"])
            for row in (retained, erased, exchanged):
                self.assertEqual(row["action"], replay.decision_policy(row["supplied_record"], self.report["bands"]))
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
        self.assertEqual([tuple(map(Q, pair)) for pair in frame["frame_images"]],
                         [tuple(map(Q, pair)) for pair in frame["selected_readouts"]])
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
        self.assertIn(
            "The retained certified model record controls a declared query selector.",
            self.report["verdicts"]["G5"],
        )
        self.assertTrue(self.report["verdicts"]["G6"].startswith("SCOPED"))
        self.assertTrue(self.report["verdicts"]["G7"].startswith("UNDERDETERMINED"))
        self.assertIn(
            "This repeats the product-projection argument for the present JSON transcript.",
            self.report["dark_copy"]["comparison"],
        )

    def test_off_band_exchange_fails_g5_on_the_solved_pair(self):
        rows = [
            dict(row, supplied_record=["1", "1"]) if row["mode"] == "exchanged" else row
            for row in self.report["replays"]
        ]
        report = self.report
        self.assertEqual(replay.decision_policy(("1", "1"), report["bands"]), replay.ABSTAIN)
        verdicts = replay._verdicts(
            rows, report["frame"], report["jt_clock_control"], report["dark_copy"], bands=report["bands"]
        )
        self.assertEqual(verdicts["G5"], "CHECK_FAILED")
        self.assertEqual(verdicts["G6"], report["verdicts"]["G6"])

    def test_midpoint_transform_keeps_queries_but_fails_frame_verdict(self):
        def midpoint(pair):
            mid = str((Q(pair[0]) + Q(pair[1])) / 2)
            return mid, mid

        # Reuse the two fixture solves to isolate the frame operation in the real replay.
        cases = json.loads(replay.FIXTURE.read_text())["cases"]
        with patch.object(replay, "solve_edge_for_inlet", side_effect=cases), patch.object(
            replay, "_frame_image", midpoint
        ):
            changed = replay.run()
        self.assertTrue(changed["frame"]["actions_agree"])
        self.assertNotEqual(changed["frame"]["frame_images"], changed["frame"]["selected_readouts"])
        self.assertEqual(changed["verdicts"]["G6"], "CHECK_FAILED")
        self.assertTrue(changed["verdicts"]["G5"].startswith("SCOPED"))


_TEST_BANDS = (("0", "1"), ("2", "3"))


def _passing_context():
    frame = {
        "selected_readouts": _TEST_BANDS,
        "actions": [replay.QUERY_CLASS_0, replay.QUERY_CLASS_1],
        "frame_images": (("0/2", "3/3"), ("4/2", "6/2")),
        "actions_agree": True,
        "inlet_change_disjoints_readouts": True,
        "sheet_change_actions": {"agree": False},
    }
    dark = {
        "public_histories_equal": True,
        "stalks": [False, True],
        "constitutive_law_proposed": False,
    }
    return frame, replay.jt_clock_control(), dark


def _complete_rows():
    rows = []
    for own, inlet in enumerate((replay.INLET_A, replay.INLET_B)):
        for mode, supplied, action, score in (
            ("retained", _TEST_BANDS[own], replay.ACTIONS[own], 1),
            ("erased", None, replay.ABSTAIN, 0),
            ("exchanged", _TEST_BANDS[1 - own], replay.ACTIONS[1 - own], 0),
        ):
            rows.append({
                "preparation_class": own, "preparation_inlet": str(inlet),
                "detector_outcome": _TEST_BANDS[own], "mode": mode,
                "supplied_record": supplied, "action": action, "score": score,
                "leaking_control_action": replay.ACTIONS[own], "leaking_control_score": 1,
            })
    return rows


class VerdictPredicateTest(unittest.TestCase):
    def test_empty_or_incomplete_replay_fails_g5(self):
        frame, jt, dark = _passing_context()
        empty = replay._verdicts([], frame, jt, dark, bands=_TEST_BANDS)
        self.assertEqual(empty["G5"], "CHECK_FAILED")
        self.assertTrue(empty["G6"].startswith("SCOPED"))
        rows = _complete_rows()
        self.assertTrue(replay._verdicts(rows, frame, jt, dark, bands=_TEST_BANDS)["G5"].startswith("SCOPED"))
        self.assertEqual(replay._verdicts(rows[:-1], frame, jt, dark, bands=_TEST_BANDS)["G5"], "CHECK_FAILED")
        self.assertEqual(replay._verdicts(rows + [dict(rows[0])], frame, jt, dark, bands=_TEST_BANDS)["G5"], "CHECK_FAILED")
        collided = [dict(row) for row in rows]
        collided[0]["mode"] = "erased"
        self.assertEqual(len(collided), 6)
        self.assertEqual(replay._verdicts(collided, frame, jt, dark, bands=_TEST_BANDS)["G5"], "CHECK_FAILED")
        mis_scored = [dict(row) for row in rows]
        mis_scored[0]["score"] = 0
        self.assertEqual(replay._verdicts(mis_scored, frame, jt, dark, bands=_TEST_BANDS)["G5"], "CHECK_FAILED")

    def test_g5_binds_each_record_to_its_preparation_and_intervention(self):
        frame, jt, dark = _passing_context()
        for field, value, mode in (
            ("supplied_record", ("10", "10"), "exchanged"),  # outside both bands
            ("supplied_record", ("5/2", "5/2"), "exchanged"),  # right query, wrong record
            ("supplied_record", None, "retained"),
            ("supplied_record", ("10", "10"), "erased"),  # still abstains
            ("detector_outcome", ("1/2", "1/2"), "exchanged"),
            ("preparation_inlet", str(replay.INLET_B), "erased"),
            ("leaking_control_action", replay.ABSTAIN, "exchanged"),
        ):
            with self.subTest(field=field, value=value, mode=mode):
                rows = _complete_rows()
                row = next(r for r in rows if r["preparation_class"] == 0 and r["mode"] == mode)
                row[field] = value
                self.assertEqual(replay._verdicts(rows, frame, jt, dark, bands=_TEST_BANDS)["G5"],
                                 "CHECK_FAILED")

    def test_g5_recomputes_policy_and_accepts_equivalent_fractions(self):
        rows = _complete_rows()
        rows[0]["supplied_record"] = ["0/2", "2/2"]
        self.assertTrue(replay._g5_behavior(rows, _TEST_BANDS))
        with patch.object(replay, "decision_policy", return_value=replay.ABSTAIN):
            self.assertFalse(replay._g5_behavior(rows, _TEST_BANDS))

    def test_g6_compares_both_complete_intervals_as_rationals(self):
        frame, jt, dark = _passing_context()
        self.assertTrue(replay._verdicts([], frame, jt, dark, bands=_TEST_BANDS)["G6"].startswith("SCOPED"))
        for images in ([], _TEST_BANDS[:1], _TEST_BANDS[::-1],
                       (("1/2", "1/2"), _TEST_BANDS[1]), (_TEST_BANDS[0], ("2", "3", "4"))):
            with self.subTest(images=images):
                altered = dict(frame, frame_images=images)
                self.assertEqual(replay._verdicts([], altered, jt, dark, bands=_TEST_BANDS)["G6"],
                                 "CHECK_FAILED")

    def test_clock_collision_reads_selected_state_values(self):
        frame, jt, dark = _passing_context()
        rows = _complete_rows()
        self.assertTrue(replay._verdicts(rows, frame, jt, dark, bands=_TEST_BANDS)["G6"].startswith("SCOPED"))
        equal_phase = replay.jt_clock_control()
        equal_phase["phase_index"] = [0, 0, 0, 0]
        equal_phase["colliding_pair"]["phase_index_equal"] = True
        self.assertEqual(replay._verdicts(rows, frame, equal_phase, dark, bands=_TEST_BANDS)["G6"], "CHECK_FAILED")
        lying_flags = replay.jt_clock_control()
        lying_flags["clock_reports_identical"] = False
        lying_flags["colliding_pair"]["clock_report_equal"] = False
        lying_flags["colliding_pair"]["phase_index_equal"] = True
        self.assertTrue(replay._verdicts(rows, frame, lying_flags, dark, bands=_TEST_BANDS)["G6"].startswith("SCOPED"))
        distinct_reports = replay.jt_clock_control()
        distinct_reports["clock_reports"][1] = ["1", "0", "0", "0"]
        distinct_reports["colliding_pair"]["clock_report_equal"] = True
        self.assertEqual(replay._verdicts(rows, frame, distinct_reports, dark, bands=_TEST_BANDS)["G6"], "CHECK_FAILED")

    def test_reversed_interval_is_not_a_class(self):
        bands = (("0", "1"), ("2", "3"))
        self.assertEqual(replay.decision_policy(("1", "0"), bands), replay.ABSTAIN)
        self.assertEqual(replay.decision_policy(("1/2", "1/2"), bands), replay.QUERY_CLASS_0)
        self.assertEqual(replay.decision_policy(("5/2", "5/2"), bands), replay.QUERY_CLASS_1)
        self.assertEqual(replay.decision_policy(("a", "b"), bands), replay.ABSTAIN)
        self.assertEqual(
            replay.decision_policy(("1/2", "1/2"), (("1", "0"), ("2", "3"))),
            replay.ABSTAIN,
        )
        with self.assertRaises(ValueError) as reversed_band:
            replay._ordered_bands((("1", "0"), ("2", "3")))
        self.assertEqual(str(reversed_band.exception), "REVERSED_ENDPOINT")
        with self.assertRaises(ValueError) as overlap:
            replay._ordered_bands((("0", "2"), ("1", "3")))
        self.assertEqual(str(overlap.exception), "BANDS_NOT_DISJOINT")
        with self.assertRaises(ValueError) as touching:
            replay._ordered_bands((("0", "1"), ("1", "2")))
        self.assertEqual(str(touching.exception), "BANDS_NOT_DISJOINT")
        self.assertEqual(
            replay._ordered_bands((("2", "3"), ("0", "1"))),
            (("0", "1"), ("2", "3")),
        )


if __name__ == "__main__":
    unittest.main()
