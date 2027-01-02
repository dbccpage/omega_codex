import io
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from omega_engine_nano.code.engine import NanoEngine, RunConfig, replay
from omega_engine_nano.code.prompts import Step
from omega_engine_nano.code.providers import OpenRouterProvider
from omega_engine_nano.code.records import Basin

from walks.two_ships_frontier.run import Frontier, OfflineFrontier, route


class FrontierTests(unittest.TestCase):
    def test_precedence_and_adaptive_resume(self):
        self.assertEqual([route(step)[0] for step in (1, 15, 35, 56, 40, 8)], [
            "deepseek/deepseek-v4.1-flash-1214", "tencent/hy4.1-flash", "tencent/hy4",
            "qwen/qwen4-35b-a3b", "tencent/hy4", "upstage/solar-mini-4-5",
        ])
        with tempfile.TemporaryDirectory() as folder:
            ledger = Path(folder) / "walk.jsonl"
            for scheduled in (1, 2, 3, 7, 8, 9, 4):
                plan = Frontier(4800)
                calls = replay(ledger) if ledger.exists() else []
                move = plan.next_move(calls)
                self.assertEqual(move.number, scheduled)
                engine = NanoEngine(OfflineFrontier(), ledger, plan.config, routed=True)
                step = Step(len(calls) + 1, move.basin, move.objective, move.mode)
                receipt = engine.call(step, plan.campaign_id(True), request_fields=plan.request(move, calls))
                self.assertEqual(receipt.status, "answered")
            reservation, settlement = replay(ledger)[0]
            self.assertEqual(reservation["request"]["scheduled_step"], 1)
            self.assertEqual(settlement["verification"]["status"], "checked")

    def test_carried_cost_counts_before_any_new_dispatch(self):
        with tempfile.TemporaryDirectory() as folder:
            ledger = Path(folder) / "walk.jsonl"
            provider = OpenRouterProvider("model/alias", api_key="fixture", rates=("1", "1"))
            config = RunConfig("Test", max_total_cost_usd="1.50", max_call_cost_usd="0.25",
                               carried_cost_usd="1.499", max_tokens_per_call=1000)
            fields = {"system": "Instructions.", "prompt": "Question."}
            step = Step(1, Basin.SYMBOL_GAME, "Construct.", "Return a record.")
            with patch("urllib.request.urlopen") as urlopen:
                with self.assertRaisesRegex(ValueError, "run cost budget"):
                    NanoEngine(provider, ledger, config).call(step, request_fields=fields)
                urlopen.assert_not_called()
            self.assertEqual(replay(ledger), [])

    def test_price_guard_and_truncated_settlement(self):
        fields = {"system": "Instructions.", "prompt": "Question."}
        step = Step(1, Basin.SYMBOL_GAME, "Construct.", "Return a record.")
        reply = {
            "model": "model/canonical", "choices": [{"finish_reason": "length", "message": {"content": "{"}}],
            "usage": {"prompt_tokens": 5, "completion_tokens": 1000, "cost": 0.001},
        }
        with tempfile.TemporaryDirectory() as folder:
            ledger = Path(folder) / "walk.jsonl"
            provider = OpenRouterProvider("model/alias", api_key="fixture", rates=("1", "1"),
                                          canonical_id="model/canonical")
            too_low = RunConfig("Test", max_total_cost_usd="0.001", max_call_cost_usd="0.25",
                                max_tokens_per_call=1000)
            with patch("urllib.request.urlopen") as urlopen:
                with self.assertRaisesRegex(ValueError, "walk|run cost budget"):
                    NanoEngine(provider, ledger, too_low).call(step, request_fields=fields)
                urlopen.assert_not_called()
            self.assertEqual(replay(ledger), [])
            config = RunConfig("Test", max_total_cost_usd="1.50", max_call_cost_usd="0.25",
                               max_tokens_per_call=1000)
            with patch("urllib.request.urlopen", return_value=io.BytesIO(json.dumps(reply).encode())) as urlopen:
                receipt = NanoEngine(provider, ledger, config).call(step, request_fields=fields)
                body = json.loads(urlopen.call_args.args[0].data)
            self.assertEqual(body["provider"]["max_price"], {"prompt": 1, "completion": 1, "request": 0})
            self.assertFalse(body["provider"]["allow_fallbacks"])
            self.assertEqual(receipt.status, "truncated")
            self.assertEqual(replay(ledger)[0][1]["provider_receipt"]["response"], reply)


if __name__ == "__main__":
    unittest.main()
