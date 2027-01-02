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
        return ModelReply(json.dumps(record), self.model, 10, 20, "0")


class RestartTests(unittest.TestCase):
    def setUp(self):
        self.steps, self.cards = walk.load_inputs()

    def test_bindings(self):
        systems = set()
        for step in self.steps:
            _, request = walk.package(step, self.cards, {})
            systems.add(request["system"])
            data = json.loads(request["prompt"])
            self.assertEqual(set(data["source_excerpts"]), set(step["source_cards"]))
            for key, source in data["source_excerpts"].items():
                self.assertEqual(source["segments"], self.cards[key]["segments"])
        self.assertEqual(len(systems), 4)
        with self.assertRaises(KeyError):
            walk.package(self.steps[0], {}, {})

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
