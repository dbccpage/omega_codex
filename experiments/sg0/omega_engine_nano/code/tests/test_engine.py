import hashlib
import json
import tempfile
import unittest
from pathlib import Path

from omega_engine_nano.code.engine import NanoEngine, RunConfig, replay
from omega_engine_nano.code.export_walk import export_walk
from omega_engine_nano.code.prompts import Step, repetition_warning
from omega_engine_nano.code.providers import ModelReply, ScriptedProvider
from omega_engine_nano.code.records import Basin


class MalformedProvider(ScriptedProvider):
    def complete(self, request):
        return ModelReply("malformed", self.model, 0, 0, None)


class EngineTests(unittest.TestCase):
    def test_live_evidence_and_repeat_warning(self):
        class Recorded(ScriptedProvider):
            def complete(self, request):
                reply = super().complete(request)
                return ModelReply(reply.text, reply.model, 3, 5, "0.01", {
                    "provider": "openrouter", "latency_s": 1.5,
                    "response": {"id": "gen", "model": self.model,
                                 "choices": [{"finish_reason": "stop"}],
                                 "usage": {"completion_tokens_details": {"reasoning_tokens": 2}}}})
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            ledger = root / "run.jsonl"
            engine = NanoEngine(Recorded(), ledger, RunConfig("Test."))
            engine.call(Step(1, Basin.SYMBOL_GAME, "Attack.", "Claim."))
            evidence = root / "run_expedition" / "TR-001"
            self.assertEqual(len(list(evidence.iterdir())), 5)
            raw = json.loads((evidence / "raw.json").read_text())
            usage = json.loads((evidence / "usage.json").read_text())
            self.assertEqual(raw["provider_response"]["id"], "gen")
            self.assertEqual((usage["finish"], usage["reasoning_tokens"], usage["latency_s"]), ("stop", 2, 1.5))
            replay(ledger)
        findings = [{"step": 1, "proposal": {"statement": "Unavailable witnesses do not demonstrate absence of obstruction"}},
                    {"step": 2, "proposal": {"statement": "Unavailable witnesses do not demonstrate absence of obstruction"}}]
        self.assertEqual(repetition_warning(findings)["matching_steps"], [1, 2])

    def test_response_replays_a_scoped_collision(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "ledger.jsonl"
            engine = NanoEngine(ScriptedProvider(), path, RunConfig("Attack witnessed difference."))
            step = Step(1, Basin.SYMBOL_GAME, "Find a collision.", "Return a finite table.")
            receipt = engine.call(step)
            self.assertEqual(receipt.status, "answered")
            self.assertFalse(receipt.verification["factors"])
            self.assertEqual(replay(path)[0][1]["verification"]["scope"], "finite table on realized reports")

    def test_malformed_dispatch_counts_toward_basin_streak(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "ledger.jsonl"
            engine = NanoEngine(MalformedProvider(), path, RunConfig("Attack witnessed difference."))
            step = Step(1, Basin.SYMBOL_GAME, "Find a collision.", "Return a finite table.")
            for _ in range(3):
                self.assertEqual(engine.call(step).status, "malformed")
            with self.assertRaisesRegex(ValueError, "rotate basin"):
                engine.call(step)
            self.assertEqual(len(replay(path)), 3)

    def test_walk_export_preserves_evidence_and_nulls(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            ledger = root / "ledger.jsonl"
            config = RunConfig("Test evidence.")
            NanoEngine(ScriptedProvider(), ledger, config).call(
                Step(1, Basin.SYMBOL_GAME, "Find a collision.", "Return a finite table."))
            # Use the same model ID, but a malformed result in the second round.
            NanoEngine(MalformedProvider(), ledger, config).call(
                Step(2, Basin.ANTIBODY, "Attack.", "Return a trigger and control."))
            before = ledger.read_bytes()
            out = root / "expedition_i"
            summary = export_walk(ledger, out)
            self.assertEqual(summary["source_ledger_sha256"], hashlib.sha256(before).hexdigest())
            self.assertEqual(summary["statuses"], {"answered": 1, "malformed": 1})
            self.assertEqual(summary["missing_cost_records"], 1)
            for reservation, settlement in replay(ledger):
                round_dir = out / f"TR-{reservation['step']:03d}"
                self.assertEqual({p.name for p in round_dir.iterdir()},
                                 {"prompt.txt", "response.md", "raw.json", "record.json", "usage.json"})
                self.assertEqual((round_dir / "response.md").read_text(), settlement["response"])
                raw = json.loads((round_dir / "raw.json").read_text())
                self.assertEqual(raw["reservation"], reservation)
                self.assertEqual(raw["settlement"], settlement)
                self.assertIsNone(raw["provider_response"])
                usage = json.loads((round_dir / "usage.json").read_text())
                self.assertIsNone(usage["finish"])
                self.assertIsNone(usage["latency_s"])
            self.assertEqual(ledger.read_bytes(), before)
            with self.assertRaisesRegex(ValueError, "already exists"):
                export_walk(ledger, out)
