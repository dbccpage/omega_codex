"""Checks for the OWE-05 occurrence witness. Calls the shipped functions."""

from __future__ import annotations

import unittest

import open_owe05


def _both_directions(occasion, left, right, left_act, right_act):
    return (
        {"actor": left, "toward": right, "act": left_act, "occasion": occasion},
        {"actor": right, "toward": left, "act": right_act, "occasion": occasion},
    )


def _byte_text(report):
    return " ".join(f"{byte:02x}" for byte in report)


def _print_supplied(supplied):
    print(
        "supplied-terms",
        supplied["status"],
        "records_agree",
        supplied["records_agree"],
        "additional_records",
        supplied["additional_records"],
        "reciprocal_pair",
        sorted(supplied["reciprocal_pair"]),
    )


def _print_bytes(byte_only):
    print(
        "byte-only",
        byte_only["status"],
        "report",
        _byte_text(byte_only["live"]["report"]),
        "shared_report",
        byte_only["live"]["report"] == byte_only["replay"]["report"],
        "acts_differ",
        byte_only["live"]["acts"] != byte_only["replay"]["acts"],
    )


def _print_orbit(orbit):
    print(
        "free-orbit",
        "verdicts",
        orbit["verdicts"],
        "mark",
        _byte_text(orbit["mark"]),
        "equal_to_mark",
        orbit["verdicts"] == orbit["mark"],
        "determined_by_mark",
        orbit["determined_by_mark"],
    )


class Owe05Tests(unittest.TestCase):
    def test_supplied_terms_agree_on_the_reciprocal_pair(self):
        cases = (
            ("owe05-occasion", _both_directions("owe05-occasion", "liv", "tom", "witness", "answer")),
            ("other-occasion", _both_directions("other-occasion", "ada", "bea", "left", "right")),
        )
        for occasion, performances in cases:
            result = open_owe05.occurrence_reading(occasion, performances)
            supplied = result["supplied"]
            handed = frozenset(
                (item["actor"], item["toward"], item["act"]) for item in performances
            )
            parties = {item["actor"] for item in performances}
            parties.update(item["toward"] for item in performances)
            self.assertTrue(supplied["resolved"])
            self.assertTrue(supplied["records_agree"])
            self.assertEqual(supplied["status"], "resolved")
            self.assertEqual(supplied["occasion"], occasion)
            self.assertGreater(supplied["additional_records"], 0)
            self.assertEqual(supplied["additional_records"], 1 + len(performances))
            self.assertEqual(supplied["reciprocal_pair"], handed)
            self.assertEqual(set(supplied["party_records"]), parties)
            for party, rows in supplied["party_records"].items():
                self.assertEqual(len(rows), 1)
                self.assertEqual(rows[0]["toward"], party)
                self.assertNotEqual(rows[0]["actor"], party)
                self.assertEqual(rows[0]["occasion"], occasion)
                self.assertIn(rows[0], performances)
            self.assertFalse(result["derived_from_bytes"])
            self.assertFalse(result["derived_from_parse"])
            self.assertFalse(result["derived_from_raw_glyphs"])
            _print_supplied(supplied)

    def test_one_direction_stays_blocked(self):
        occasion = "owe05-occasion"
        performances = (
            {"actor": "liv", "toward": "tom", "act": "witness", "occasion": occasion},
            {"actor": "liv", "toward": "tom", "act": "witness", "occasion": occasion},
        )
        supplied = open_owe05.occurrence_reading(occasion, performances)["supplied"]
        self.assertFalse(supplied["resolved"])
        self.assertFalse(supplied["records_agree"])
        self.assertEqual(supplied["status"], "blocked")
        self.assertGreater(supplied["additional_records"], 0)

    def test_incomplete_or_mismatched_records_stay_blocked(self):
        occasion = "occasion"
        left, right = _both_directions(occasion, "a", "b", "ask", "answer")
        inputs = [
            (None, (left, right)), (" ", (left, right)), (occasion, (left,)),
            (occasion, (left, right, left)), (occasion, (left, None)),
            (occasion, (left, {**right, "occasion": "another"})),
            (occasion, (left, {**right, "toward": "c"})),
            (occasion, _both_directions(occasion, "a", "a", "x", "y")),
        ]
        for missing in (None, "", " ", []):
            inputs.append((occasion, _both_directions(occasion, missing, "b", "x", "y")))
            inputs.append((occasion, (left, {**right, "act": missing})))
        for field in right:
            inputs.append((occasion, (left, {k: v for k, v in right.items() if k != field})))
        for name, rows in inputs:
            with self.subTest(occasion=name, rows=rows):
                result = open_owe05.supplied_terms(name, rows)
                self.assertEqual(result["status"], "blocked")
                self.assertFalse(result["records_agree"])
                self.assertFalse(result["reciprocal_pair"])

    def test_order_and_caller_edits_do_not_change_the_witness(self):
        left, right = _both_directions(0, "a", "b", "ask", "answer")
        forward = open_owe05.supplied_terms(0, (left, right))
        self.assertTrue(forward["resolved"])
        self.assertEqual(forward, open_owe05.supplied_terms(0, (right, left)))
        left["act"] = "changed later"
        self.assertEqual(forward["party_records"]["b"][0]["act"], "ask")

    def test_shared_bytes_leave_the_acts_unseparated(self):
        performances = _both_directions("owe05-occasion", "liv", "tom", "witness", "answer")
        result = open_owe05.occurrence_reading("owe05-occasion", performances)
        byte_only = result["byte_only"]
        self.assertEqual(byte_only["live"]["report"], byte_only["replay"]["report"])
        self.assertEqual(byte_only["live"]["report"], tuple(open_owe05.received_mark()))
        self.assertEqual(open_owe05.received_mark(), b"<>")
        self.assertNotEqual(byte_only["live"]["acts"], byte_only["replay"]["acts"])
        self.assertTrue(byte_only["same_report"])
        self.assertFalse(byte_only["same_acts"])
        self.assertFalse(byte_only["byte_decoder_separates_acts"])
        self.assertGreaterEqual(byte_only["lower_bound"], 1)
        self.assertEqual(byte_only["status"], "blocked")
        self.assertFalse(byte_only["derived_from_bytes"])
        self.assertFalse(byte_only["derived_from_parse"])
        self.assertFalse(byte_only["derived_from_raw_glyphs"])
        _print_bytes(byte_only)

    def test_free_orbit_is_not_the_mark(self):
        orbit = open_owe05.free_orbit_verdicts()
        self.assertEqual(orbit["pairs"], ((0, 0), (0, 1), (1, 0), (1, 1)))
        self.assertEqual(orbit["verdicts"], (0, 1, 1, 0))
        self.assertEqual(len(orbit["verdicts"]), len(orbit["pairs"]))
        self.assertEqual(orbit["mark"], tuple(open_owe05.received_mark()))
        self.assertNotEqual(orbit["verdicts"], orbit["mark"])
        self.assertNotEqual(orbit["verdicts"], orbit["pairs"])
        self.assertFalse(orbit["determined_by_mark"])
        self.assertEqual(open_owe05.free_orbit_verdicts()["verdicts"], orbit["verdicts"])
        _print_orbit(orbit)


if __name__ == "__main__":
    unittest.main()
