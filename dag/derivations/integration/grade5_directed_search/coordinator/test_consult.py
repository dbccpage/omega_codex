"""No network calls; exercise truncation, one-off spend, and concurrency."""

import contextlib
import io
import json
import threading
import time
import unittest

from . import providers
from . import test_runner as fixtures
from .consult import consult
from .packet import digest, encode
from .runner import finish, make_request
from .state import begin, import_receipt, phase, record, used
from .test_runner import candidate, job


class ConsultationTests(unittest.TestCase):
    # Reuse only the shared database/fixture lifecycle.
    setUp = fixtures.CampaignTests.setUp
    run_fake = fixtures.CampaignTests.run_fake
    receipt = fixtures.CampaignTests.receipt

    def seed(self, cap=3000):
        route = providers.ROUTES["astra"]
        cid = self.db.execute("select v from meta where k='campaign_id'").fetchone()[0]
        wire, contract = make_request(route, "05-A", {}, [], [], "propose", cap, cid)
        n = begin(self.db, "05-A", "propose", route, wire, contract, 25000, 50_000_000)
        result = {
            **candidate(route),
            "status": "incomplete",
            "incomplete_details": {"reason": "max_output_tokens"},
            "id": "resp_truncated",
        }
        finish(self.db, n, 200, {}, encode(result))
        return n

    def ask(self, n, send, cap=10000, limit=50_000_000, local=None, effort="xhigh"):
        def catalog(route, key):
            return {route.model}

        with contextlib.redirect_stdout(io.StringIO()):
            return consult(
                self.db,
                self.root,
                self.root,
                self.graph,
                self.jobs,
                self.keys,
                "05-A",
                n,
                "astra",
                effort,
                cap,
                limit,
                local,
                send,
                catalog,
            )

    def test_explicit_continuation_keeps_original_binding_and_meter(self):
        n = self.seed()
        old = used(self.db)
        seen = []

        def send(route, key, method, path, wire):
            req = json.loads(wire)
            seen.append(req)
            return 200, {}, encode(candidate(route))

        m = self.ask(n, send)
        self.assertEqual(seen[0]["metadata"]["parent_attempt"], str(n))
        self.assertEqual(
            json.loads(seen[0]["input"])["prior_terminal"]["response_id"],
            "resp_truncated",
        )
        self.assertEqual(
            dict(self.db.execute("select * from consultations").fetchone()),
            {"job": "05-A", "n": m, "parent_n": n},
        )
        self.assertGreater(used(self.db), old)
        self.assertIsNone(phase(self.db, "05-A")[0])
        with self.assertRaisesRegex(ValueError, "already recorded"):
            self.ask(n, send)
        self.assertEqual(len(seen), 1)

    def test_budget_and_ambiguous_gate_precede_paid_post(self):
        n = self.seed()
        count = used(self.db)

        def unsent(*args):
            self.fail("POST should have been refused")

        with self.assertRaisesRegex(ValueError, "ceiling"):
            self.ask(n, unsent, limit=count)
        with self.assertRaisesRegex(ValueError, "larger output cap"):
            self.ask(n, unsent, cap=3000)
        with self.assertRaisesRegex(
            ValueError, "invalid consultation output or spend cap"
        ):
            self.ask(n, unsent, limit=50_000_001)
        record(self.db, n, "AMBIGUOUS")
        with self.assertRaisesRegex(ValueError, "measured terminal"):
            self.ask(n, unsent)
        self.assertFalse(self.db.execute("select 1 from consultations").fetchone())

    def test_fresh_and_changed_evidence_are_scoped_only(self):
        artifact = b"checked residual"
        receipt = self.receipt(
            artifact, evidence="checked-residual", remaining=["selector"]
        )
        import_receipt(self.db, "05-A", "sha", artifact, encode(receipt))
        new = b"subsequent residual"
        new_r = self.receipt(
            new, evidence="checked-residual", remaining=["new missing term"]
        )
        fresh = {"artifact": new, "receipt": encode(new_r)}

        def check(route, key, method, path, wire):
            req = json.loads(wire)
            context = json.loads(req["input"])
            self.assertEqual(
                context["local_consultation_evidence"]["artifact_sha256"], digest(new)
            )
            return 200, {}, encode(candidate(route))

        n = self.ask(None, check, local=fresh)
        self.assertEqual(
            self.db.execute("select artifact from receipts").fetchone()[0], artifact
        )
        self.assertEqual(
            self.db.execute(
                "select parent_n from consultations where n=?", (n,)
            ).fetchone()[0],
            None,
        )

    def test_known_usage_and_stop_controls(self):
        n = self.seed()
        row = self.db.execute("select raw from attempts where n=?", (n,)).fetchone()
        reply = json.loads(row[0])
        reply["incomplete_details"] = {"reason": "content_filter"}
        finish(self.db, n, 200, {}, encode(reply))
        with self.assertRaisesRegex(ValueError, "exact model"):
            self.ask(n, lambda *args: self.fail("POST"))
        reply["incomplete_details"] = {"reason": "max_output_tokens"}
        reply["usage"] = {}
        finish(self.db, n, 200, {}, encode(reply))
        with self.assertRaisesRegex(ValueError, "measured terminal"):
            self.ask(n, lambda *args: self.fail("POST"))

    def test_concurrency_and_initial_effort(self):
        self.jobs = {f"{i}-A": job(f"{i}-A") for i in range(25)}
        count = {r: 0 for r in providers.ROUTES}
        peak = count.copy()
        lock = threading.Lock()

        def send(route, key, method, path, wire):
            req = json.loads(wire)
            if req["metadata"]["stage"] == "propose":
                self.assertEqual(req["reasoning"]["effort"], "xhigh")
            elif route.name == "astra":
                self.assertEqual(req["reasoning"]["effort"], "max")
            with lock:
                count[route.name] += 1
                peak[route.name] = max(peak[route.name], count[route.name])
            time.sleep(0.008)
            with lock:
                count[route.name] -= 1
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

        self.run_fake(send)
        self.assertEqual(peak["astra"], 1)
        self.assertTrue(0 < peak["sol"] <= 2 and 0 < peak["fugu"] <= 2)
        self.assertEqual(
            self.db.execute(
                "select count(*) from attempts where state='CANDIDATE'"
            ).fetchone()[0],
            50,
        )
