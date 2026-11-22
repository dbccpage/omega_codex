"""Offline public-export regressions. All journal records here are synthetic."""
import hashlib
import json
from pathlib import Path
import sqlite3
import tempfile
import unittest

if __package__:
    from .provider_snapshot import snapshot
else:
    from provider_snapshot import snapshot


PRIVATE = "PRIVATE-PROVIDER-TEXT"
HASH = hashlib.sha256(b"public case").hexdigest()


def encode(value):
    return json.dumps(value).encode()


class PublicSnapshotTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name) / "journal.sqlite"
        self.db = sqlite3.connect(self.path)
        self.addCleanup(self.db.close)
        self.db.executescript("""
            CREATE TABLE meta (k, v);
            CREATE TABLE attempts (n INTEGER PRIMARY KEY, job, stage, route, request, prompt_sha,
                contract_sha, state, http, raw, raw_sha, reserve, charge, answer);
            CREATE TABLE coverage_pilot_scores (attempt INTEGER PRIMARY KEY, result);
        """)
        self.db.execute("INSERT INTO meta VALUES ('graph',?)", (HASH,))

    def attempt(self, n, *, stage="propose", candidate=None, response=None, state="CANDIDATE",
                requested="gpt-6.2-sol", effort="xhigh", job="05-A", charge=10):
        wire = encode({"model": requested, "reasoning": {"effort": effort}, "input": PRIVATE})
        raw = encode(response if response is not None else {"status": "completed"})
        self.db.execute("INSERT INTO attempts VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                        (n, job, stage, "sol", wire, hashlib.sha256(wire).hexdigest(), HASH, state, 200,
                         raw, hashlib.sha256(raw).hexdigest(), 30, charge,
                         encode(candidate) if candidate is not None else None))

    def export(self):
        self.db.commit()
        return snapshot(self.path)

    def test_free_text_and_unknown_fields_never_escape(self):
        response = {"model": PRIVATE, "status": [PRIVATE], "incomplete_details": {"reason": PRIVATE},
                    "output": [PRIVATE], "id": PRIVATE,
                    "usage": {PRIVATE + "_tokens": 1, "input_tokens": True, "output_tokens": -1,
                              "total_tokens": 40, "input_tokens_details": {PRIVATE + "_tokens": 1,
                              "cached_tokens": 0}, "output_tokens_details": [PRIVATE]}}
        self.attempt(1, response=response, candidate={"verdict": PRIVATE})
        self.attempt(2, stage="challenge", candidate={"verdict": {"comment": PRIVATE}},
                     response={"model": [PRIVATE], "status": "incomplete", "incomplete_details": PRIVATE,
                               "usage": [PRIVATE]})
        self.attempt(3, requested=PRIVATE, effort=PRIVATE, response={"status": PRIVATE})
        public = self.export()
        self.assertNotIn(PRIVATE, json.dumps(public))
        first, second, third = public["attempts"]
        self.assertNotIn("candidate_verdict", first)
        self.assertNotIn("candidate_verdict", second)
        self.assertEqual(first["usage"], {"total_tokens": 40})
        self.assertEqual(first["input_token_details"], {"cached_tokens": 0})
        self.assertEqual(first["output_token_details"], {})
        self.assertIsNone(first["model_returned"])
        self.assertIsNone(first["provider_status"])
        self.assertIsNone(second["stop_reason"])
        self.assertIsNone(third["model_requested"])
        self.assertIsNone(third["effort"])

    def test_publish_only_challenge_codes_and_known_metadata(self):
        response = {"status": "incomplete", "incomplete_details": {"reason": "max_output_tokens"},
                    "model": "gpt-6.2-sol-2026-11-22", "usage": {"input_tokens": 9, "output_tokens": 4,
                    "total_tokens": 13, "output_tokens_details": {"reasoning_tokens": 1}}}
        for n, verdict in enumerate(("pass", "repair", "residual"), 1):
            self.attempt(n, stage="challenge", candidate={"verdict": verdict})
        self.attempt(4, stage="repair", candidate={"verdict": "pass"})
        self.attempt(5, stage="challenge", state="NEEDS_INSPECTION", candidate={"verdict": "pass"},
                     response=response, charge=None)
        self.attempt(6, stage="challenge", candidate={"verdict": PRIVATE})
        public = self.export()
        self.assertEqual([a.get("candidate_verdict") for a in public["attempts"]],
                         ["pass", "repair", "residual", None, None, None])
        fifth = public["attempts"][4]
        self.assertEqual(fifth["model_returned"], response["model"])
        self.assertEqual(fifth["stop_reason"], "max_output_tokens")
        self.assertEqual(fifth["usage"]["total_tokens"], 13)
        self.assertEqual(fifth["output_token_details"], {"reasoning_tokens": 1})
        self.assertEqual(public["openai_metered_micro_usd"], 50)
        self.assertEqual(public["openai_unsettled_hold_micro_usd"], 30)

    def test_pilot_receipt_cannot_publish_prose_or_attach_to_wrong_attempt(self):
        self.attempt(1, stage="pilot-R-guard", state="PILOT_ACQUIRED", job="PFP-F/05-C")
        receipt = {"attempt": 1, "stage": "pilot-R-guard", "guard": True, "case_sha256": HASH,
                   "verdict": "FINITE_CHECKED", "provider_input_verified": True,
                   "input_sha256": HASH, "answer_sha256": HASH, "provider_id": PRIVATE}
        def write(value):
            self.db.execute("INSERT OR REPLACE INTO coverage_pilot_scores VALUES (1,?)", (encode(value),))
        write(receipt)
        public = self.export()
        self.assertNotIn(PRIVATE, json.dumps(public))
        self.assertEqual(public["held_out_pilot"][0]["verdict"], "FINITE_CHECKED")
        for changes in ({"case_sha256": PRIVATE}, {"verdict": PRIVATE}, {"input_sha256": [PRIVATE]},
                        {"stage": "pilot-S-guard"}, {"guard": False}, {"attempt": True}):
            with self.subTest(changes=changes):
                write({**receipt, **changes})
                with self.assertRaisesRegex(ValueError, "invalid pilot score"):
                    self.export()

    def test_unbound_bytes_and_unrecognized_internal_strings_fail_closed(self):
        self.attempt(1)
        for field in ("raw_sha", "prompt_sha", "contract_sha", "stage", "job", "route", "state"):
            with self.subTest(field=field):
                previous = self.db.execute(f"SELECT {field} FROM attempts").fetchone()[0]
                self.db.execute(f"UPDATE attempts SET {field}=?", (PRIVATE,))
                with self.assertRaises(ValueError) as error:
                    self.export()
                self.assertNotIn(PRIVATE, str(error.exception))
                self.db.execute(f"UPDATE attempts SET {field}=?", (previous,))


if __name__ == "__main__":
    unittest.main()
