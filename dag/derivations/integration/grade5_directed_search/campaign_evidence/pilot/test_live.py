import io
import json
import unittest
from contextlib import closing, redirect_stdout

from live import ARMS, JOB, ROUTE, acquire, collect_input_items, echoed_input_sha, pilot_status, recover_pilot, request, score
from pilot import binding, canonical, case_rows, inspect_row
from grade5_campaign.providers import ROUTES, measured_micro_usd
from grade5_campaign.state import begin, open_db, provider_reset, used


class PilotJournal(unittest.TestCase):
    def test_four_requests_reserved_once_and_scored_offline(self):
        sent = {}
        def fake(route, key, method, path, wire=None):
            if method == "GET":
                response_id = path.split("/")[-2]
                return 200, {}, canonical({"has_more": False, "data": [{
                    "type": "message", "role":"user", "content":[{"type":"input_text","text":sent[response_id]}]
                }]})
            body = json.loads(wire)
            case = body["metadata"]["stage"].split("-")[1]
            rows = case_rows(case)
            response_id = str(len(sent) + 1)
            sent[response_id] = body["input"]
            answer = {"case_sha256": binding(rows), "conditional_bridge": True,
                      "rows": [inspect_row(r) for r in rows]}
            # One semantically false response still incurs provider charges.
            if response_id == "3":
                answer["conditional_bridge"] = False
            response = {"id":response_id,"model":route.model,"status":"completed","metadata":body["metadata"],
                        "usage":{"input_tokens":11,"output_tokens":7,"input_tokens_details":{
                            "cached_tokens":4, "cache_write_tokens":5,
                            "cache_write_tokens_details":{"ttl_30m_tokens":4,"ttl_12h_tokens":1}
                        }},
                        "output":[{"type":"message","role":"assistant","content":[
                            {"type":"output_text","text":canonical(answer).decode()}]}]}
            return 200, {}, canonical(response)

        with closing(open_db(":memory:", "test")) as db, redirect_stdout(io.StringIO()):
            acquire(db,"sentinel",fake)
            acquire(db,"sentinel",fake)
            score(db)
            score(db)
            self.assertEqual(len(sent), len(ARMS))
            # Two uncached inputs, four reads, four short writes and one long write
            # cost 4 + 0.4 + 10 + 5 micro-USD. Round upward once per request.
            self.assertEqual(used(db), 4 * (20 + 7 * 10))
            records = [json.loads(r[0]) for r in db.execute("SELECT result FROM coverage_pilot_scores")]
            self.assertEqual(sorted(r["verdict"] for r in records), ["FINITE_CHECKED"] * 3 + ["REJECTED"])
            self.assertTrue(all(r["provider_input_verified"] and r["answer_sha256"] for r in records))
            self.assertEqual(len({r["input_sha256"] for r in records}), 4)
            self.assertTrue(all("micro_usd" not in r for r in records))
            # A pre-separation record may carry yesterday's tariff. The same
            # raw evidence must replay when today's ledger charge is revised.
            old = records[0]
            old["micro_usd"] = 90
            n = old["attempt"]
            db.execute("UPDATE coverage_pilot_scores SET result=? WHERE attempt=?", (canonical(old).decode(), n))
            db.execute("UPDATE attempts SET charge=111 WHERE n=?", (n,))
            with redirect_stdout(io.StringIO()) as output:
                score(db)
            replay = [json.loads(line) for line in output.getvalue().splitlines()]
            self.assertEqual(next(r for r in replay if r["attempt"] == n)["micro_usd"], 111)
            stored = json.loads(db.execute("SELECT result FROM coverage_pilot_scores WHERE attempt=?", (n,)).fetchone()[0])
            self.assertNotIn("micro_usd", stored)
            self.assertEqual(stored["verdict"], old["verdict"])
            self.assertEqual(pilot_status(db), dict(expected=4, acquired=4, scored=4, input_verified=4,
                                                   baseline_pass=2, guard_pass=1))
            stored["verdict"] = "REJECTED"
            db.execute("UPDATE coverage_pilot_scores SET result=? WHERE attempt=?", (canonical(stored).decode(), n))
            with self.assertRaisesRegex(ValueError, "failed offline replay"):
                pilot_status(db)

    def test_direct_live_acquire_requires_authoritative_storage(self):
        from unittest.mock import patch
        with closing(open_db(":memory:", "test")) as db, patch("live.require_authority", side_effect=ValueError("fenced")) as gate:
            with self.assertRaisesRegex(ValueError, "fenced"):
                acquire(db, "sentinel")
            gate.assert_called_once_with(db)
            self.assertEqual(db.execute("SELECT count(*) FROM attempts").fetchone()[0], 0)

    def test_crash_recovery_binds_exact_request_without_post(self):
        with closing(open_db(":memory:", "test")) as db, redirect_stdout(io.StringIO()):
            self.assertEqual(pilot_status(db)["acquired"], 0)
            stage, contract, wire = request(db, *ARMS[0])
            n = begin(db, JOB, stage, ROUTE, wire, contract, 50, 50_000_000)
            # A restart during an active reset can expose the interrupted POST
            # for recovery, keeping its original reservation.
            db.execute("INSERT INTO attempts(route,state,retry_at) VALUES ('astra','THROTTLED',9999999999)")
            acquire(db, "sentinel", lambda *args: self.fail("unexpected POST/GET"))
            row = db.execute("SELECT * FROM attempts WHERE n=?", (n,)).fetchone()
            self.assertEqual(row["state"], "AMBIGUOUS")
            obj = {"id":"resp_test", "status":"completed", "model":ROUTE.model,
                   "metadata":json.loads(wire)["metadata"], "usage":{"input_tokens":2, "output_tokens":1}}
            for replacement in ({"id":"resp_other"}, {"status":"queued"}, {"model":"different"},
                                {"metadata":{**obj["metadata"], "stage":"pilot-R-guard"}}):
                with self.assertRaisesRegex(ValueError, "does not match"):
                    recover_pilot(db, row, "resp_test", canonical({**obj, **replacement}), {})
            self.assertEqual(used(db), 50)
            raw = canonical(obj)
            recover_pilot(db, row, "resp_test", raw, {})
            with self.assertRaisesRegex(ValueError, "matching pending"):
                recover_pilot(db, row, "resp_test", raw, {})
            saved = db.execute("SELECT state,raw,provider_id,charge FROM attempts WHERE n=?", (n,)).fetchone()
            self.assertEqual(tuple(saved), ("PILOT_ACQUIRED", raw, "resp_test", 20))
            self.assertEqual(used(db), 20)
            score(db)
            self.assertEqual(pilot_status(db), dict(expected=4, acquired=1, scored=1, input_verified=0,
                                                   baseline_pass=0, guard_pass=0))
            db.execute("UPDATE attempts SET retry_at=0 WHERE route='astra'")
            collect_input_items(db, "sentinel", lambda *args: (429, {"retry-after":"3600"}, b"{}"))
            self.assertGreater(provider_reset(db, "astra"), 0)
            self.assertEqual(used(db), 20)

    def test_shared_cooldown_preserves_one_post_per_arm(self):
        calls = []
        def throttled(route, key, method, path, wire=None):
            calls.append(json.loads(wire)["metadata"]["stage"])
            return 429, {"retry-after": "3600"}, b'{}'
        with closing(open_db(":memory:", "test")) as db, redirect_stdout(io.StringIO()):
            db.execute("INSERT INTO attempts(route,state,retry_at) VALUES ('astra','THROTTLED',9999999999)")
            acquire(db, "sentinel", throttled)
            self.assertEqual(calls, [])
            db.execute("UPDATE attempts SET retry_at=0 WHERE route='astra'")
            acquire(db, "sentinel", throttled)
            acquire(db, "sentinel", throttled)
            self.assertEqual(calls, ["pilot-R-baseline"])
            row = db.execute("SELECT state,http,charge,retry_at FROM attempts WHERE route='sol'").fetchone()
            self.assertEqual(tuple(row[:3]), ("RATE_LIMIT_EXHAUSTED", 429, 0))
            self.assertGreater(row["retry_at"], 0)
            db.execute("UPDATE attempts SET retry_at=0 WHERE route='sol'")
            acquire(db, "sentinel", throttled)
            self.assertEqual(calls, ["pilot-R-baseline", "pilot-R-guard"])

    def test_missing_cache_details_reserve_long_write_price(self):
        usage = {"input_tokens": 11, "output_tokens": 7}
        # At Sol's long-write price all 11 inputs could cost 5 micro-USD each.
        self.assertEqual(measured_micro_usd(ROUTES["sol"], usage), 11 * 5 + 7 * 10)
        # A reported zero write count with zero reads gives the standard rate.
        usage["input_tokens_details"] = {"cache_write_tokens": 0, "cached_tokens": 0}
        self.assertEqual(measured_micro_usd(ROUTES["sol"], usage), 11 * 2 + 7 * 10)

    def test_budget_and_ambiguous_send(self):
        def lost(*args):
            raise OSError("ambiguous")
        with closing(open_db(":memory:", "test")) as db, redirect_stdout(io.StringIO()):
            db.execute("INSERT INTO attempts(route,reserve) VALUES('astra',49999999)")
            acquire(db,"sentinel",lost)
            self.assertEqual(db.execute("SELECT count(*) FROM attempts").fetchone()[0], 1)
        with closing(open_db(":memory:", "test")) as db, redirect_stdout(io.StringIO()):
            acquire(db,"sentinel",lost)
            acquire(db,"sentinel",lost)
            self.assertEqual(db.execute("SELECT count(*) FROM attempts WHERE state='AMBIGUOUS'").fetchone()[0],4)
            self.assertGreater(used(db), 0)

    def test_missing_or_wrong_server_input_cannot_attest_treatment(self):
        self.assertIsNone(echoed_input_sha(None))
        self.assertIsNone(echoed_input_sha(b'{"has_more":true,"data":[]}'))
        raw = b'{"has_more":false,"data":[{"role":"assistant","content":[]}]}'
        self.assertIsNone(echoed_input_sha(raw))


if __name__ == "__main__":
    unittest.main()
