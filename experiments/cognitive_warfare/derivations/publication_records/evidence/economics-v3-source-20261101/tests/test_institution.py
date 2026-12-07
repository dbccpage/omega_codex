import copy
import subprocess
import unittest
from unittest.mock import patch
from witnessed_decisions.core import digest
from witnessed_decisions.institution import (
    Ledger,
    reserve_request,
    observation,
    evaluate,
    compare,
    retrospective_breach,
)
from witnessed_decisions.institution_checker import check
from witnessed_decisions.institution_cli import demo
from witnessed_decisions import proofs


class InstitutionTests(unittest.TestCase):
    def request(self, b=None):
        r = reserve_request()
        r["observations"] = [observation(r, "t", "total", 100)]
        if b is not None:
            r["observations"].append(observation(r, "b", "b", b))
        return r

    def test_frozen_branches(self):
        for b, verdict, counts, auth in [
            (None, "underdetermined", {"true": 101, "false": 20}, "denied"),
            (20, "supported", {"true": 1, "false": 0}, "authorized_simulation"),
            (-20, "refuted", {"true": 0, "false": 1}, "denied"),
        ]:
            r = self.request(b)
            out = evaluate(r)
            self.assertEqual(out["result"]["verdict"], verdict)
            self.assertEqual(out["result"]["counts"], counts)
            self.assertEqual(out["result"]["authorization"], auth)
            self.assertEqual(out["result"]["proof"]["status"], "checked")
            self.assertTrue(check(r, out))
            self.assertEqual(evaluate(r), out)

    def test_scope_rejected_without_discharge(self):
        for field in ("snapshot", "units", "source", "adapter"):
            r = self.request(20)
            o = r["observations"][-1]
            o["scope"][field] = "other"
            o["sha256"] = digest({k: v for k, v in o.items() if k != "sha256"})
            out = evaluate(r)
            self.assertEqual(out["result"]["verdict"], "underdetermined")
            self.assertEqual(out["result"]["obligations"][0]["state"], "open")
            self.assertTrue(check(r, out))

    def test_inconsistent_and_empty(self):
        r = self.request(20)
        r["observations"].append(observation(r, "bad", "b", -20))
        for req in (
            r,
            self.request() | {"model": {"id": "empty", "states": [], "assumptions": ["empty"]}},
        ):
            out = evaluate(req)
            self.assertEqual(out["result"]["verdict"], "inconsistent_evidence_or_model")
            self.assertTrue(check(req, out))

    def test_proof_does_not_promote_or_smuggle_premise(self):
        r = self.request()
        r["proof"]["premises"] = ["target is true"]
        out = evaluate(r)
        self.assertEqual(out["result"]["proof"]["status"], "rejected")
        self.assertEqual(out["result"]["verdict"], "underdetermined")
        self.assertTrue(check(r, out))

    def test_wrong_actor_and_waiver(self):
        r = self.request(20)
        r["policy"]["actor"] = "stranger"
        out = evaluate(r)
        self.assertEqual(out["result"]["verdict"], "supported")
        self.assertEqual(out["result"]["authorization"], "denied")
        r = self.request()
        r["waivers"] = [
            {
                "obligation": "evidence",
                "actor": "reviewer",
                "policy_version": "policy/1",
                "reason": "recorded exception",
            }
        ]
        out = evaluate(r)
        self.assertEqual(out["result"]["obligations"][0]["state"], "waived")
        self.assertEqual(out["result"]["authorization"], "denied")
        self.assertTrue(check(r, out))

    def test_bad_integrity_types_and_budget(self):
        for mutation in ("integrity", "bool", "duplicate", "budget", "predicate"):
            r = self.request(20)
            if mutation == "integrity":
                r["observations"][1]["value"] = -20
            if mutation == "bool":
                r["compute_limit"] = True
            if mutation == "duplicate":
                r["observations"].append(copy.deepcopy(r["observations"][0]))
            if mutation == "budget":
                r["compute_limit"] = 0
            if mutation == "predicate":
                r["claim"]["predicate"] = "eval(input)"
            out = evaluate(r)
            self.assertEqual(out["result"]["verdict"], "not_evaluated")
            self.assertFalse(check(r, out))

    def test_timeout_is_not_refutation(self):
        proofs._CACHE.clear()
        with patch.object(
            proofs.subprocess, "run", side_effect=subprocess.TimeoutExpired("lean", 1)
        ):
            out = evaluate(self.request(20))
            self.assertEqual(out["result"]["verdict"], "not_evaluated")

    def test_tampered_receipt_even_rehashed(self):
        r = self.request()
        original = evaluate(r)
        for field, value in [
            ("verdict", "supported"),
            ("authorization", "authorized_simulation"),
            ("counts", {"true": 121, "false": 0}),
            ("witnesses", {}),
            ("obligations", []),
        ]:
            out = copy.deepcopy(original)
            out["result"][field] = value
            out["sha256"] = digest({k: v for k, v in out.items() if k != "sha256"})
            self.assertFalse(check(r, out))

    def test_revision_withdrawal_revocation_and_replay(self):
        initial = self.request(20)
        ledger = Ledger(initial)
        receipt = evaluate(ledger.request)
        ledger.append("evaluate", receipt)
        ledger.append("authorize", receipt["sha256"])
        history = ledger.events
        ledger.append("withdraw", "b")
        with self.assertRaises(ValueError):
            ledger.append("authorize", receipt["sha256"])
        self.assertEqual(evaluate(ledger.request)["result"]["verdict"], "underdetermined")
        ledger.append("observe", observation(initial, "new-local-id", "b", 20))
        policy = ledger.request["policy"]
        policy["enabled"] = False
        policy["version"] = "policy/2"
        ledger.append("revise", {"policy": policy})
        self.assertEqual(evaluate(ledger.request)["result"]["authorization"], "denied")
        self.assertEqual(ledger.events[: len(history)], history)
        replay = Ledger.replay(initial, ledger.events, ledger.events[-1]["sha256"])
        self.assertEqual(replay.request, ledger.request)
        bad = ledger.events
        bad[0]["data"]["result"]["authorization"] = "denied"
        with self.assertRaises(ValueError):
            Ledger.replay(initial, bad, ledger.events[-1]["sha256"])

    def test_model_checker_changes_supersession(self):
        l = Ledger(self.request(20))
        old = evaluate(l.request)
        l.append("evaluate", old)
        l.append("supersede", {"old": "b", "new": observation(l.request, "new", "b", -20)})
        self.assertEqual(evaluate(l.request)["result"]["verdict"], "refuted")
        l.append(
            "revise",
            {
                "model": {
                    "id": "enlarged",
                    "states": [[80, 20], [120, -20], [-1, 20]],
                    "assumptions": ["explicit changed domain"],
                }
            },
        )
        l.append("revise", {"checker": "unavailable/2"})
        self.assertEqual(evaluate(l.request)["result"]["verdict"], "not_evaluated")
        with self.assertRaises(ValueError):
            l.append("authorize", old["sha256"])

    def test_enlargement_destroys_support(self):
        r = self.request()
        r["observations"].append(observation(r, "sign", "b_nonnegative", True))
        l = Ledger(r)
        old = evaluate(l.request)
        self.assertEqual(old["result"]["verdict"], "supported")
        l.append("evaluate", old)
        model = l.request["model"]
        model["states"].append([-1, 101])
        model["id"] = "reserves/2"
        model["assumptions"] = ["domain enlarged; negative a admitted"]
        l.append("revise", {"model": model})
        self.assertEqual(evaluate(l.request)["result"]["verdict"], "underdetermined")
        with self.assertRaises(ValueError):
            l.append("authorize", old["sha256"])

    def test_statement_registry_rejects_source_drift(self):
        with patch.object(proofs, "EXPECTED_SOURCE_SHA256", "0" * 64):
            self.assertEqual(
                proofs.check_proof({"theorem": "total_threshold", "premises": []})["status"],
                "rejected",
            )

    def test_transfer_correspondence_no_hindsight(self):
        left = Ledger(self.request(20))
        right = Ledger(self.request() | {"institution": "other"})
        right.append("testimony", {"receipt": evaluate(left.request), "authority": "authorized"})
        with self.assertRaises(ValueError):
            right.append("authorize", evaluate(left.request)["sha256"])
        self.assertEqual(compare(left, right, {})["status"], "correspondence_unresolved")
        right.append("observe", observation(right.request, "different", "b", 20))
        self.assertEqual(
            compare(left, right, {"t": "t", "b": "different"})["status"], "matched_within_scope"
        )
        self.assertFalse(retrospective_breach(None, {"checked_violation": True}))
        self.assertTrue(
            retrospective_breach(
                {
                    "applicable": True,
                    "capable": True,
                    "role": "r",
                    "snapshot": "s",
                    "required_by": 1,
                },
                {
                    "responsible_role": "r",
                    "event_snapshot": "s",
                    "event_time": 1,
                    "checked_violation": True,
                },
            )
        )

    def test_complete_demo(self):
        out = demo()
        self.assertTrue(out["historical_events_retained"])
        self.assertEqual(out["withdrawn"]["result"]["verdict"], "underdetermined")

    def test_frozen_comparison(self):
        from witnessed_decisions.comparison import run

        out = run()
        for row in out["rows"]:
            self.assertEqual(row["outputs"]["B_checklist"], row["expected"])
            self.assertEqual(row["outputs"]["C_obligations"], row["expected"])
        for row in out["obligation_checks"]:
            self.assertTrue(row["obligation_correct"])
            self.assertTrue(row["authorization_correct"])
            self.assertTrue(row["reproducible"])

    def test_checker_independence(self):
        r = self.request(20)
        out = evaluate(r)
        with patch(
            "witnessed_decisions.institution.evaluate",
            side_effect=AssertionError("producer called"),
        ):
            self.assertTrue(check(r, out))

    def test_proof_receipt_cannot_mutate_registry_cache(self):
        r = self.request(20)
        out = evaluate(r)
        out["result"]["proof"]["axioms"].append("sorryAx")
        out["sha256"] = digest({k: v for k, v in out.items() if k != "sha256"})
        self.assertFalse(check(r, out))
        self.assertNotIn("sorryAx", evaluate(r)["result"]["proof"]["axioms"])

    def test_checker_rejects_unavailable_proof_even_if_rehashed(self):
        r = self.request(20)
        out = evaluate(r)
        unavailable = {"status": "not_evaluated", "reason": "TimeoutExpired"}
        out["result"]["proof"] = unavailable
        out["sha256"] = digest({k: v for k, v in out.items() if k != "sha256"})
        with patch("witnessed_decisions.institution_checker.check_proof", return_value=unavailable):
            self.assertFalse(check(r, out))
            with self.assertRaises(ValueError):
                Ledger(r).append("evaluate", out)

    def test_malformed_receipt_shapes_fail_closed(self):
        r = self.request(20)
        original = evaluate(r)
        for field in ("counts", "proof", "witnesses", "compatible", "obligations", "failures"):
            out = copy.deepcopy(original)
            out["result"][field] = [] if field in ("counts", "proof", "witnesses") else None
            out["sha256"] = digest({k: v for k, v in out.items() if k != "sha256"})
            self.assertFalse(check(r, out), field)
        self.assertFalse(check(r, None))

    def test_numeric_witness_and_history_types_are_exact(self):
        r = self.request()
        r["model"]["states"] = [[0, 1]]
        r["observations"] = []
        out = evaluate(r)
        for state in ([False, True], [0.0, 1.0]):
            bad = copy.deepcopy(out)
            bad["result"]["compatible"] = [state]
            bad["result"]["witnesses"] = {"true": state}
            bad["sha256"] = digest({k: v for k, v in bad.items() if k != "sha256"})
            self.assertFalse(check(r, bad))
        ledger = Ledger(r)
        ledger.append("testimony", {"claim": "unverified"})
        events = ledger.events
        events[0]["sequence"] = False
        with self.assertRaises(ValueError):
            Ledger.replay(r, events, ledger.events[-1]["sha256"])

    def test_historical_breach_requires_complete_typed_correspondence(self):
        self.assertFalse(
            retrospective_breach({"applicable": True, "capable": True}, {"checked_violation": True})
        )
        obligation = {
            "applicable": True,
            "capable": True,
            "role": "r",
            "snapshot": "s",
            "required_by": 1,
        }
        discovery = {
            "responsible_role": "r",
            "event_snapshot": "s",
            "event_time": 1,
            "checked_violation": True,
        }
        for field in ("role", "snapshot", "required_by"):
            bad = dict(obligation)
            bad.pop(field)
            self.assertFalse(retrospective_breach(bad, discovery))
        self.assertFalse(retrospective_breach(obligation, dict(discovery, event_time=True)))
        self.assertFalse(retrospective_breach([], discovery))

    def test_request_shapes_and_receipt_input_isolation(self):
        for key in ("model", "claim", "scope", "policy"):
            r = self.request(20)
            r[key] = []
            self.assertEqual(evaluate(r)["result"]["verdict"], "not_evaluated")
        r = self.request(20)
        r["model"]["assumptions"] = "unstructured"
        self.assertEqual(evaluate(r)["result"]["verdict"], "not_evaluated")
        r = self.request(20)
        out = evaluate(r)
        saved = copy.deepcopy(out)
        r["scope"]["snapshot"] = "changed"
        r["model"]["states"][80][0] = -99
        self.assertEqual(out, saved)


if __name__ == "__main__":
    unittest.main()
