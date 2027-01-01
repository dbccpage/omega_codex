import tempfile
import unittest
from pathlib import Path

from omega_engine_nano.code.engine import NanoEngine, RunConfig, replay
from omega_engine_nano.code.prompts import Step
from omega_engine_nano.code.providers import ModelReply, ScriptedProvider
from omega_engine_nano.code.records import Basin


class MalformedProvider(ScriptedProvider):
    def complete(self, request):
        return ModelReply("malformed", self.model, 0, 0, None)


class EngineTests(unittest.TestCase):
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
