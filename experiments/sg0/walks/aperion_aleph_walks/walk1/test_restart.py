"""Offline only. No provider credentials required."""
import json
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path

import restart as walk
from omega_engine_nano.code.providers import ModelReply


class Fixture:
    model = "fixture"

    def __init__(self):
        self.requests = []

    def complete(self, request):
        data = json.loads(request["prompt"])
        self.requests.append(data)
        record = deepcopy(walk.SHAPE)
        record.update(claim={"statement": "fixture", "status": "OPEN"},
                      derivation="fixture", source_ids=list(data["source_excerpts"]),
                      progress="STALLED", delta="fixture")
        record["state"]["protected_demand"] = "test"
        n = data["assignment"]["step"]
        record["state"]["next_test"] = f"test substitution under {n} nested binders"
        record["continuation"] = dict(mode="BREAK", source_ids=["CONTEXT"],
                                      expected="free variable preserved", falsifier="capture")
        record.update(operads=[], antibodies=[], uses=[])
        if n in (1, 3):
            record["operads"] = [dict(name="pair", inputs="p,d", output="q",
                guard="shared domain", operation="q(x)=(p(x),d(x))",
                composition="project first coordinate to recover p",
                scope="finite maps", witness="p=00,d=01 gives 00,01")]
        if n == 2:
            record["antibodies"] = [dict(name="missing witness",
                invalid_inference="search failure implies absence", trigger="partial search",
                counterexample="only first point inspected in p=00,d=01",
                spared_control="exhaustive enumeration", scope="finite maps",
                recovery="check remaining pairs")]
        if n > 1:
            record["uses"] = [{"id": next(iter(data["candidate_memory"]["operads"])),
                               "action": "apply", "reason": "retain both coordinates"}]
        return ModelReply(json.dumps(record), self.model, 10, 20, "0")


class RestartTests(unittest.TestCase):
    def test_provider_prompt_after_resume(self):
        with tempfile.TemporaryDirectory() as tmp:
            ledger = Path(tmp) / "restart.jsonl"
            first, resumed = Fixture(), Fixture()
            for provider, end in [(first, 4), (resumed, 5)]:
                walk.run(provider, ledger, self.steps, self.cards, end, "1", "0.1", 32000)
            calls = walk.replay(ledger)
            outgoing = resumed.requests[0]
            self.assertNotIn("2", outgoing["working_records"])
            self.assertEqual(first.requests[0]["candidate_memory"], {"operads": {}, "antibodies": {}})
            self.assertFalse(first.requests[1]["candidate_memory"]["antibodies"])
            self.assertTrue(first.requests[2]["candidate_memory"]["antibodies"])
            for kind, born in [("operads", [1, 3]), ("antibodies", [2])]:
                items = outgoing["candidate_memory"][kind]
                self.assertEqual(len(items), 1)
                item = next(iter(items.values()))
                self.assertEqual(item["candidate"], calls[born[0]-1][1]["record"][kind][0])
                self.assertEqual(item["origins"], [
                    {"step": i, "prompt_sha256": walk.prompt_hash(calls[i-1][0]["request"])}
                    for i in born])
            _, history = walk.restore(ledger, self.steps, self.cards, "fixture", 32000, 5)
            fields = walk.package(self.steps[4], self.cards, history)[1]
            self.assertEqual(fields["prompt"], calls[4][0]["request"]["prompt"])
            # Capture the actual JSON HTTP body without contacting a provider.
            from unittest.mock import patch
            with patch("omega_engine_nano.code.providers.urllib.request.urlopen") as send:
                send.return_value.__enter__.return_value.read.return_value = b'{"choices":[]}'
                walk.OpenRouterProvider("fixture", api_key="offline").complete(calls[4][0]["request"])
                messages = json.loads(send.call_args.args[0].data)["messages"]
                self.assertEqual(messages[0]["content"], fields["system"])
                self.assertEqual(json.loads(messages[1]["content"]), outgoing)
            bad = deepcopy(calls[4][1])
            bad["record"]["uses"][0]["id"] = "invented"
            with self.assertRaisesRegex(ValueError, "candidate reference"):
                walk.accept(self.steps[4], bad, history, fields)

    def setUp(self):
        self.steps, self.cards = walk.load_inputs()

    def test_bindings(self):
        from omega_engine_nano.code.prompts import build_prompt
        task, req = walk.package(self.steps[0], self.cards, {})
        with self.assertRaisesRegex(ValueError, "Legacy prompt disabled"):
            build_prompt("q", walk.Step(6, task.basin, "[AA-006 | ASCEND]", "q"), [], 10000)
        with self.assertRaisesRegex(ValueError, "preceding receipt"):
            walk.package(self.steps[5], self.cards, {})
        self.assertNotIn("crusader", req["system"])
        self.assertIn("eta", json.loads(req["prompt"])["assignment"]["demand"])
        with self.assertRaises(KeyError):
            walk.package(self.steps[0], {}, {})

    def test_counterfactual(self):
        step = self.steps[0]
        _, req = walk.package(step, self.cards, {})
        record = json.loads(Fixture().complete(req).text)
        children = []
        for mode in ("BREAK", "MEASURE"):
            history = {}
            r = deepcopy(record)
            r["progress"] = "ADVANCE"
            r["continuation"]["mode"] = mode
            r["state"]["next_test"] = mode + " the eta certificate"
            walk.accept(step, dict(status="answered", record=r, response=json.dumps(r)), history, req)
            _, child = walk.package(self.steps[1], self.cards, history)
            assignment = json.loads(child["prompt"])["assignment"]
            self.assertEqual(assignment["demand"], r["state"]["next_test"])
            self.assertEqual(assignment["mode"], mode)
            self.assertEqual(assignment["parent_prompt"], walk.prompt_hash(req))
            children.append(child)
        self.assertNotEqual(children[0]["system"], children[1]["system"])
        self.assertNotEqual(children[0]["prompt"], children[1]["prompt"])

    def test_resume_and_stop(self):
        with tempfile.TemporaryDirectory() as tmp:
            ledger = Path(tmp) / "restart.jsonl"
            provider = Fixture()

            def run(n):
                walk.run(provider, ledger, self.steps, self.cards, n, "1", "0.1", 32000)

            run(1)
            run(3)
            self.assertEqual(len(walk.replay(ledger)), 3)
            self.assertEqual(provider.requests[2]["working_records"]["1"]["derivation"], "fixture")
            self.assertTrue((Path(tmp) / "restart_expedition/TR-003/response.md").exists())
            for _ in range(2):
                with self.assertRaisesRegex(ValueError, "stagnant"):
                    run(9)
            self.assertEqual(len(provider.requests), 6)


if __name__ == "__main__":
    unittest.main()
