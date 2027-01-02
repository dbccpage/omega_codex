"""Preview or execute the research campaign and replay a saved ledger."""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .engine import NanoEngine, RunConfig, replay
from .ledger import canonical, sha256_text
from .prompts import build_prompt_package, load_plan, load_plan_metadata
from .providers import OpenRouterProvider, RelayProvider, ScriptedProvider, openrouter_endpoints
from .walk_bundle import build_bundle_from_ledger

DEFAULT_PLAN = Path(__file__).resolve().parents[2] / "the_two_rules" / "plan.md"
DEFAULT_QUESTION = "Can Aleph and Aperion survive a replacement of witnessed difference and a two-rule world?"
DEFAULT_CONTEXT_CHARS = 10000


def _campaign_id(plan_path: Path, config: RunConfig, metadata: dict) -> str:
    payload = [
        plan_path.read_text(encoding="utf-8"),
        metadata.get("schema"),
        {key: value for key, value in vars(config).items() if key != "carried_cost_usd"},
    ]
    return sha256_text(canonical(payload))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "action",
        choices=("preview", "preview-next", "offline", "relay", "openrouter", "replay"),
    )
    parser.add_argument("--plan", type=Path, default=DEFAULT_PLAN)
    parser.add_argument("--ledger", type=Path)
    parser.add_argument("--question", default=None)
    parser.add_argument("--relay", help="operator-configured native relay executable")
    parser.add_argument("--model", help="exact relay model ID")
    parser.add_argument("--max-usd")
    parser.add_argument("--max-call-usd")
    parser.add_argument("--max-output-tokens", type=int, help="optional completion ceiling")
    parser.add_argument("--max-context-chars", type=int, default=None)
    parser.add_argument("--steps", type=int, default=1, help="number of upcoming steps to attempt")
    parser.add_argument("--bundle-dir", type=Path, default=None, help="optional directory to emit walk bundle (ddc.jsonl, uts.jsonl, uns.md, category folders, lean4/)")
    parser.add_argument("--bundle-prefix", default="nanowalk", help="filename prefix for --bundle-dir artifacts")
    parser.add_argument("--lean-package", default="NanoWalkObligations", help="Lean package/namespace name for --bundle-dir scaffold")
    parser.add_argument("--no-lean-scaffold", action="store_true", help="skip generating lean4/ obligation scaffold in --bundle-dir")
    args = parser.parse_args()
    if args.max_output_tokens is not None and args.max_output_tokens < 1:
        parser.error("--max-output-tokens must be positive")
    if args.max_context_chars is not None and args.max_context_chars < 1:
        parser.error("--max-context-chars must be positive")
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
            if args.bundle_dir is not None:
                summary = build_bundle_from_ledger(
                    args.ledger,
                    args.bundle_dir,
                    prefix=args.bundle_prefix,
                    with_lean=not args.no_lean_scaffold,
                    lean_package=args.lean_package,
                )
                print(canonical({"mode": "walk_bundle", **summary}))
            return
        metadata = load_plan_metadata(args.plan)
        question = args.question or metadata.get("question") or DEFAULT_QUESTION
        context_limit = (
            args.max_context_chars
            if args.max_context_chars is not None
            else int(metadata.get("max_context_chars", DEFAULT_CONTEXT_CHARS))
        )
        steps = load_plan(args.plan)
        if args.action == "preview":
            for step in steps[:args.steps]:
                pkg = build_prompt_package(question, step, [], context_limit)
                print(canonical({
                    "mode": "static_preview",
                    "step": step.number,
                    "basin": step.basin.value,
                    "blind": pkg.blind,
                    "declared_dependencies": list(pkg.required_steps),
                    "max_context_chars": context_limit,
                    "prompt_chars": len(pkg.prompt),
                    "prompt": pkg.prompt,
                }))
            return
        if args.action == "preview-next":
            previous = replay(args.ledger) if args.ledger.exists() else []
            pending = steps[len(previous):len(previous) + args.steps]
            if not pending:
                print(canonical({"mode": "ledger_backed_preview", "pending": 0}))
                return
            findings = [dict(result or {}, step=row["step"]) for row, result in previous]
            for step in pending:
                pkg = build_prompt_package(question, step, findings, context_limit)
                print(canonical({
                    "mode": "ledger_backed_preview",
                    "step": step.number,
                    "basin": step.basin.value,
                    "blind": pkg.blind,
                    "declared_dependencies": list(pkg.required_steps),
                    "included_steps": list(pkg.included_steps),
                    "omitted_optional_steps": list(pkg.omitted_optional_steps),
                    "omitted_required_steps": list(pkg.omitted_required_steps),
                    "max_context_chars": context_limit,
                    "prompt_chars": len(pkg.prompt),
                    "prompt": pkg.prompt,
                }))
            return
        previous = replay(args.ledger) if args.ledger.exists() else []
        output_limit = args.max_output_tokens or 393216
        if args.action == "openrouter":
            model = args.model or "deepseek/deepseek-v4.1-flash-1214"
            previous_request = previous[0][0]["request"] if previous else {}
            bounded = bool(args.max_usd and args.max_call_usd)
            use_endpoint_limits = bounded and (not previous or "budget_quote" in previous_request)
            if use_endpoint_limits:
                output_limit = args.max_output_tokens or sys.maxsize
            endpoints = openrouter_endpoints(model) if use_endpoint_limits else ()
            provider = OpenRouterProvider(model, endpoints=endpoints)
            config = RunConfig(question, max_calls=len(steps),
                               max_total_cost_usd=args.max_usd,
                               max_call_cost_usd=args.max_call_usd,
                               max_tokens_per_call=output_limit,
                               max_context_chars=context_limit)
        elif args.action == "relay":
            provider = RelayProvider(args.relay, args.model)
            config = RunConfig(question, max_calls=len(steps),
                               max_total_cost_usd=args.max_usd,
                               max_call_cost_usd=args.max_call_usd,
                               max_tokens_per_call=output_limit,
                               max_context_chars=context_limit)
        else:
            provider = ScriptedProvider()
            config = RunConfig(question, max_calls=len(steps),
                               max_total_cost_usd="1", max_call_cost_usd="0.05",
                               max_context_chars=context_limit)
        campaign = _campaign_id(args.plan, config, metadata)
        pending = steps[len(previous):len(previous) + args.steps]
        if not pending:
            print("Campaign has no remaining steps.")
        engine = NanoEngine(provider, args.ledger, config)
        for step in pending:
            receipt = engine.call(step, campaign)
            print(canonical(receipt.as_json()))
            if receipt.status in {"cost_overrun", "model_mismatch", "output_overrun"}:
                raise ValueError(f"relay contract breached at step {step.number}")
        if args.bundle_dir is not None:
            summary = build_bundle_from_ledger(
                args.ledger,
                args.bundle_dir,
                prefix=args.bundle_prefix,
                with_lean=not args.no_lean_scaffold,
                lean_package=args.lean_package,
            )
            print(canonical({"mode": "walk_bundle", **summary}))
    except (ValueError, OSError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
