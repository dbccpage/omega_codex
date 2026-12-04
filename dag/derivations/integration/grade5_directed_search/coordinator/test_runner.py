"""Offline verification with a fake provider and an isolated receipt journal."""

import contextlib
import io
import json
import os
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

from . import providers
from .__main__ import add_evidence, checkpoint, import_index, recover
from .packet import digest, encode, object_id, resolve_blob
from .runner import finish, make_request, run
from .state import begin, bind_input, exclusive, incoming, open_db, record, used


def job(id, parents=()):
    return {
        "id": id,
        "requires": list(parents),
        "source_group": "math",
        "task": "Find test",
        "check": "Fixture",
        "falsifier": "Wrong parity",
    }


def candidate(route, verdict=None):
    out = {
        "claim": "one scoped claim",
        "artifact": "candidate proof",
        "falsifier": "mutant",
        "remaining": ["upstream term"],
    }
    if verdict:
        out["verdict"] = verdict
    return {
        "id": "resp_test",
        "status": "completed",
        "model": route.model,
        "usage": {"input_tokens": 17, "output_tokens": 35},
        "output": [
            {
                "type": "message",
                "role": "assistant",
                "content": [{"type": "output_text", "text": encode(out).decode()}],
            }
        ],
    }


class CampaignTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.db = open_db(self.root / "test.sqlite", "sha")
        self.addCleanup(self.db.close)
        self.jobs = {
            x["id"]: x
            for x in [job("05-A"), job("05-B", ["05-A"]), job("05-C", ["05-A"])]
        }
        self.graph = {
            "source_groups": {
                "math": {"sources": [], "terms": "terms", "existing_controls": "one"}
            }
        }
        self.keys = {n: "example-fake" for n in providers.ROUTES}

    def run_fake(self, send, limit=50000000, minutes=1):
        def catalog(route, key):
            return {r.model for r in providers.ROUTES.values() if r.host == route.host}

        with contextlib.redirect_stdout(io.StringIO()):
            run(
                self.db,
                self.root,
                self.root,
                self.graph,
                self.jobs,
                self.keys,
                limit,
                3,
                100,
                set(),
                time.time() + 60 * minutes,
                send,
                catalog,
            )

    def receipt(self, raw, **update):
        return {
            "job": "05-A",
            "graph_sha256": "sha",
            "artifact_sha256": digest(raw),
            "checker": "host",
            "checker_version": "1",
            "command": ["host", "test"],
            "exit_code": 0,
            "statement": "test",
            "remaining": [],
            "evidence": "finite-check",
            **update,
        }

    def test_propose_challenge_repair_stop_and_resume(self):
        calls = []

        def send(route, key, method, path, wire):
            request = json.loads(wire)
            stage = request["metadata"]["stage"]
            calls.append((route.name, stage, request["metadata"]["request_binding"]))
            return (
                200,
                {},
                encode(candidate(route, "repair" if stage == "challenge" else None)),
            )

        self.run_fake(send)
        self.run_fake(send)
        self.assertEqual([s for _, s, _ in calls], ["propose", "challenge", "repair"])
        self.assertNotEqual(calls[0][0], calls[1][0])
        self.assertEqual(calls[0][0], calls[2][0])
        self.assertEqual(len({d for _, _, d in calls}), 3)
        for r in self.db.execute("SELECT * FROM attempts"):
            self.assertEqual(digest(r["raw"]), r["raw_sha"])
            self.assertEqual(digest(r["request"]), r["prompt_sha"])
        self.assertIsNone(incoming(self.db, self.jobs["05-B"]))

    def test_ambiguous_send_never_retried_and_budget_held(self):
        self.keys["fugu"] = None
        calls = []

        def interrupted(*args):
            calls.append(1)
            raise TimeoutError()

        self.run_fake(interrupted)
        self.run_fake(interrupted)
        self.assertEqual(len(calls), 1)
        self.assertEqual(
            self.db.execute("SELECT state FROM attempts").fetchone()[0], "AMBIGUOUS"
        )
        self.assertGreater(used(self.db), 0)

    def test_budget_reserves_all_in_flight_and_handles_zero(self):
        self.keys["fugu"] = None
        self.jobs = {k: job(k) for k in ("05-A", "10-A", "350-A", "10702-F")}

        def unexpected(*args):
            self.fail("network under zero cap")

        self.run_fake(unexpected, limit=0)
        self.assertEqual(used(self.db), 0)
        for id in self.jobs:
            begin(self.db, id, "propose", providers.ROUTES["astra"], b"{}", id, 8, 20)
        self.assertEqual(used(self.db), 16)

    def test_crash_after_write_ahead_and_sqlite_reopen(self):
        n = begin(
            self.db, "05-A", "propose", providers.ROUTES["sol"], b"{}", "c", 400, 500
        )
        self.run_fake(lambda *a: self.fail("ambiguous send repeated"))
        self.assertEqual(
            self.db.execute("SELECT state FROM attempts WHERE n=?", (n,)).fetchone()[0],
            "AMBIGUOUS",
        )
        with contextlib.closing(open_db(self.root / "test.sqlite", "sha")) as second:
            self.assertEqual(used(second), 400)
        with self.assertRaisesRegex(ValueError, "graph changed"):
            open_db(self.root / "test.sqlite", "changed")

    def test_malformed_and_incomplete_cannot_make_receipt(self):
        route = providers.ROUTES["astra"]
        for payload in [
            b"bad",
            encode({**candidate(route), "status": "incomplete"}),
            encode({**candidate(route), "model": "other"}),
            encode([]),
        ]:
            n = begin(self.db, "05-A", "propose", route, b"{}", "d", 800, 1000000)
            finish(self.db, n, 200, {}, payload)
            self.assertEqual(
                self.db.execute(
                    "SELECT state FROM attempts WHERE n=?", (n,)
                ).fetchone()[0],
                "NEEDS_INSPECTION",
            )
        self.assertIsNone(incoming(self.db, self.jobs["05-B"]))

    def test_status_429_honors_deadline(self):
        n = begin(
            self.db, "05-A", "propose", providers.ROUTES["astra"], b"{}", "c", 100, 500
        )
        finish(self.db, n, 429, {"retry-after": "120"}, b"busy")
        r = self.db.execute("SELECT * FROM attempts WHERE n=?", (n,)).fetchone()
        self.assertEqual(r["state"], "THROTTLED")
        self.assertGreater(r["retry_at"], time.time() + 110)
        self.assertEqual(used(self.db), 0)
        self.assertEqual(
            providers.retry_after(
                {"retry-after": "Thu, 01 Jan 1970 00:02:01 GMT"}, b"", 100
            ),
            121,
        )
        self.assertEqual(
            providers.retry_after(
                {}, b"Try again after 1970-01-01T00:02:01+00:00", 100
            ),
            126,
        )

    def test_no_credential_never_invokes_catalog_or_post(self):
        self.keys = {}
        with contextlib.redirect_stdout(io.StringIO()):
            run(
                self.db,
                self.root,
                self.root,
                self.graph,
                self.jobs,
                self.keys,
                1,
                1,
                100,
                set(),
                time.time() + 1,
                lambda *a: self.fail("POST"),
                lambda *a: self.fail("catalog"),
            )

    def test_invalid_receipt_preserves_original_state(self):
        raw = b"abc"
        receipt = self.receipt(raw)
        wrong = dict(receipt, artifact_sha256="wrong")
        with self.assertRaises(ValueError):
            add_evidence(self.db, self.jobs, "sha", "05-A", raw, encode(wrong))
        add_evidence(self.db, self.jobs, "sha", "05-A", raw, encode(receipt))
        add_evidence(self.db, self.jobs, "sha", "05-A", raw, encode(receipt))
        self.assertIsNotNone(incoming(self.db, self.jobs["05-B"]))
        with self.assertRaises(ValueError):
            add_evidence(
                self.db,
                self.jobs,
                "sha",
                "05-A",
                raw,
                encode(dict(receipt, statement="changed")),
            )

    def test_residual_only_unlocks_explicit_direct_edge(self):
        raw = b"residual"
        receipt = self.receipt(
            raw,
            evidence="checked-residual",
            remaining=["coverage"],
            conditional_for=["05-B"],
        )
        add_evidence(self.db, self.jobs, "sha", "05-A", raw, encode(receipt))
        got = incoming(self.db, self.jobs["05-B"])
        self.assertEqual(got[0]["receipt"]["remaining"], ["coverage"])
        self.assertIsNone(incoming(self.db, self.jobs["05-C"]))
        with self.assertRaises(ValueError):
            add_evidence(
                self.db,
                self.jobs,
                "sha",
                "05-A",
                raw,
                encode(dict(receipt, conditional_for=["PFP-A"])),
            )

    def test_input_gate_and_index_rollback(self):
        pfp = job("PFP-A")
        pfp.update(source_group="pfp", required_inputs=["task + fixtures"])
        self.jobs["PFP-A"] = pfp
        self.assertIsNone(incoming(self.db, pfp))
        bind_input(self.db, self.jobs, "PFP-A", 0, "05-A", b"fixture bytes")
        self.assertEqual(incoming(self.db, pfp)[0]["leaf"], "05-A")
        raw = b"abc"
        (self.root / "proof.md").write_bytes(raw)
        one = {"job": "05-A", "receipt": self.receipt(raw), "artifact": "proof.md"}
        path = self.root / "index.json"
        path.write_bytes(encode([one, dict(one, artifact=".ENV")]))
        with self.assertRaises((OSError, ValueError)):
            import_index(self.db, self.jobs, "sha", path, self.root)
        self.assertFalse(self.db.execute("SELECT 1 FROM receipts").fetchone())
        path.write_bytes(encode([one]))
        import_index(self.db, self.jobs, "sha", path, self.root)
        self.assertTrue(self.db.execute("SELECT 1 FROM receipts").fetchone())

    def test_credentials_data_only_no_route_redirect(self):
        file = self.root / ".ENV"
        file.write_text(
            "export OPENAI_API_KEY='abc' # inline\nSAKANA_API_KEY=test\nOPENAI_BASE_URL=bogus\n"
        )
        with patch.dict(os.environ, {}, clear=True):
            self.assertEqual(
                providers.credentials([file]),
                {"sol": "abc", "astra": "abc", "fugu": "test"},
            )
        self.assertEqual(providers.ROUTES["astra"].host, "api.openai.com")

    def test_wrong_blob_and_lock(self):
        data = b"payload"
        sha = object_id(data)
        (self.root / sha).write_bytes(b"wrong")
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            resolve_blob(
                self.root,
                self.root,
                {
                    "git_blob": sha,
                    "url": "https://github.com/dbccpage/omega_codex/blob/"
                    + "c" * 40
                    + "/file",
                },
            )
        with (
            exclusive(self.root),
            self.assertRaisesRegex(ValueError, "already active"),
            exclusive(self.root),
        ):
            self.fail("second coordinator acquired lock")

    def test_fugu_extra_usage_and_reservation(self):
        usage = {
            "input_tokens": 10,
            "output_tokens": 10,
            "input_tokens_details": {"orchestration_input_tokens": 40},
            "output_tokens_details": {"orchestration_output_tokens": 80},
        }
        self.assertEqual(
            providers.measured_micro_usd(providers.ROUTES["fugu"], usage),
            50 * 5 + 90 * 30,
        )
        self.assertIsNone(
            providers.measured_micro_usd(
                providers.ROUTES["fugu"], {"input_tokens": 0, "output_tokens": 0}
            )
        )

        for key in ("input_tokens_details", "output_tokens_details"):
            with self.subTest(key=key):
                self.assertIsNone(
                    providers.measured_micro_usd(
                        providers.ROUTES["fugu"], {**usage, key: ["malformed"]}
                    )
                )

    def test_redirect_and_dated_model_rules(self):
        self.assertIsNone(
            providers.NoRedirect().redirect_request(
                None, None, 307, "", {}, "https://untrusted.example"
            )
        )
        self.assertTrue(
            providers.matches_model(
                providers.ROUTES["astra"], "gpt-6.2-astra-2026-10-28"
            )
        )
        self.assertFalse(
            providers.matches_model(providers.ROUTES["astra"], "gpt-6.2-sol-2026-10-28")
        )
        self.assertFalse(
            providers.matches_model(providers.ROUTES["fugu"], "fugu-ultra")
        )

    def test_one_provider_backoff_leaves_other_providers_working(self):
        n = begin(
            self.db, "05-A", "propose", providers.ROUTES["fugu"], b"{}", "x", 100, 500
        )
        finish(self.db, n, 429, {"retry-after": "30"}, b"throttled")
        self.jobs["350-A"] = job("350-A")
        self.jobs["10702-F"] = job("10702-F")
        calls = []

        def send(route, key, method, path, wire):
            req = json.loads(wire)
            calls.append((req["metadata"]["task_id"], route.name))
            return (
                200,
                {},
                encode(
                    candidate(
                        route,
                        "pass" if req["metadata"]["stage"] == "challenge" else None,
                    )
                ),
            )

        self.run_fake(send, minutes=0.003)
        self.assertTrue(all(r in {"sol", "astra"} for _, r in calls))
        self.assertEqual({j for j, _ in calls}, {"350-A", "10702-F"})

    def test_checkpoint_preserves_inflight_reservation(self):
        begin(
            self.db, "05-A", "propose", providers.ROUTES["astra"], b"{}", "d", 600, 1000
        )
        destination = self.root / "persistent" / "journal.sqlite"
        checkpoint(self.db, destination)
        self.assertEqual(destination.stat().st_mode & 0o777, 0o600)
        with self.assertRaises(FileExistsError):
            checkpoint(self.db, destination)
        with contextlib.closing(open_db(destination, "sha")) as copy:
            self.assertEqual(used(copy), 600)
            self.assertEqual(
                copy.execute("SELECT state FROM attempts").fetchone()[0], "SENT"
            )

    def test_recovery_rejects_wrong_campaign(self):
        route = providers.ROUTES["astra"]
        wire, con = make_request(route, "05-A", {}, [], [], "propose", 100, "unique")
        n = begin(self.db, "05-A", "propose", route, wire, con, 200, 100000)
        record(self.db, n, "AMBIGUOUS")
        wrong = {**candidate(route), "metadata": {"stage": "propose"}}
        with (
            patch.object(providers, "transport", return_value=(200, {}, encode(wrong))),
            self.assertRaisesRegex(ValueError, "bound"),
        ):
            recover(self.db, n, "resp_test", self.keys)
        good = dict(wrong, metadata=json.loads(wire)["metadata"])
        with patch.object(providers, "transport", return_value=(200, {}, encode(good))):
            recover(self.db, n, "resp_test", self.keys)
        self.assertEqual(
            self.db.execute("SELECT state FROM attempts").fetchone()[0], "CANDIDATE"
        )


if __name__ == "__main__":
    unittest.main()
