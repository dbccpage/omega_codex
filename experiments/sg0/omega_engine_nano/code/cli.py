"""Preview or execute the research campaign and replay a saved ledger."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from .engine import NanoEngine, RunConfig, replay
from .ledger import canonical, sha256_text
from .prompts import build_prompt, load_plan
from .providers import OpenRouterProvider, RelayProvider, ScriptedProvider

DEFAULT_PLAN = Path(__file__).resolve().parents[2] / "the_two_rules" / "plan.md"
DEFAULT_QUESTION = "Can Aleph and Aperion survive a replacement of witnessed difference and a two-rule world?"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("preview", "offline", "relay", "openrouter", "replay"))
    parser.add_argument("--plan", type=Path, default=DEFAULT_PLAN)
    parser.add_argument("--ledger", type=Path)
    parser.add_argument("--question", default=DEFAULT_QUESTION)
    parser.add_argument("--relay", help="operator-configured native relay executable")
    parser.add_argument("--model", help="exact relay model ID")
    parser.add_argument("--max-usd")
    parser.add_argument("--max-call-usd")
    parser.add_argument("--max-output-tokens", type=int, default=393216)
    parser.add_argument("--steps", type=int, default=1, help="number of upcoming steps to attempt")
    args = parser.parse_args()
    if args.max_output_tokens < 1:
        parser.error("--max-output-tokens must be positive")
    if args.steps < 1:
        parser.error("--steps must be positive")
    if args.action != "preview" and args.ledger is None:
        parser.error("--ledger is required")
    if args.action == "relay" and not all((args.relay, args.model, args.max_usd, args.max_call_usd)):
        parser.error("relay mode requires --relay, --model, --max-usd and --max-call-usd")
    try:
        if args.action == "replay":
            for reservation, settlement in replay(args.ledger):
                status = settlement["status"] if settlement else "outcome_unknown"
                verification = (settlement or {}).get("verification") or {}
                print(json.dumps({"step": reservation["step"], "basin": reservation["basin"],
                                  "status": status, "host_check": verification.get("status")}))
            return
        steps = load_plan(args.plan)
        if args.action == "preview":
            for step in steps[:args.steps]:
                print(build_prompt(args.question, step, [], 10000))
            return
        context_limit = max(10000, len(steps) * 1500)
        if args.action == "openrouter":
            provider = OpenRouterProvider(args.model or "deepseek/deepseek-v4.1-flash-1214")
            config = RunConfig(args.question, max_calls=len(steps),
                               max_total_cost_usd=args.max_usd,
                               max_call_cost_usd=args.max_call_usd,
                               max_tokens_per_call=args.max_output_tokens,
                               max_context_chars=context_limit)
        elif args.action == "relay":
            provider = RelayProvider(args.relay, args.model)
            config = RunConfig(args.question, max_calls=len(steps),
                               max_total_cost_usd=args.max_usd,
                               max_call_cost_usd=args.max_call_usd,
                               max_tokens_per_call=args.max_output_tokens,
                               max_context_chars=context_limit)
        else:
            provider = ScriptedProvider()
            config = RunConfig(args.question, max_calls=len(steps),
                               max_total_cost_usd="1", max_call_cost_usd="0.05",
                               max_context_chars=context_limit)
        campaign = sha256_text(canonical([args.plan.read_text(encoding="utf-8"), vars(config)]))
        previous = replay(args.ledger) if args.ledger.exists() else []
        pending = steps[len(previous):len(previous) + args.steps]
        if not pending:
            print("Campaign has no remaining steps.")
        engine = NanoEngine(provider, args.ledger, config)
        for step in pending:
            receipt = engine.call(step, campaign)
            print(canonical(receipt.as_json()))
            if receipt.status in {"cost_overrun", "model_mismatch", "output_overrun"}:
                raise ValueError(f"relay contract breached at step {step.number}")
    except (ValueError, OSError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
