"""Two Ships × ANA-301 campaign on Omega Engine Nano."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from functools import lru_cache
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from omega_engine_nano.code.engine import NanoEngine, RunConfig, dollars, replay
from omega_engine_nano.code.export_walk import export_walk, write_checkpoint
from omega_engine_nano.code.ledger import canonical, sha256_text
from omega_engine_nano.code.prompts import Step
from omega_engine_nano.code.providers import ModelReply, OpenRouterProvider, openrouter_endpoints
from omega_engine_nano.code.records import Basin
from omega_engine_nano.code.verification import CHECKS, CHECKER_VERSION, audit_verification

HERE = Path(__file__).resolve().parent
MODES = ("CONSTRUCT", "ATTACK", "ASCEND", "SYNTHESIS")
BASINS = (Basin.SYMBOL_GAME, Basin.CROSS_EXAMINATION, Basin.OPERAD, Basin.ANTIBODY)
# Rules are ordered by first match. The third entry is the catalog canonical model ID.
DEFAULT_MODEL = "deepseek/deepseek-v4.1-flash-1214"
FALLBACK_MODEL = "tencent/hy4.1-flash"
FREE_MODEL = "nvidia/nemotron-3.5-super-vl:free"
ROUTES = (
    (3, "tencent/hy4.1-flash", "tencent/hy4.1-flash-20261224"),
    (5, "tencent/hy4", "tencent/hy4-20261104"),
    (7, "qwen/qwen4-35b-a3b", "qwen/qwen4-35b-a3b-20261203"),
    (8, "upstage/solar-mini-4-5", "upstage/solar-mini-4-5-20261125"),
    (1, DEFAULT_MODEL, "deepseek/deepseek-v4.1-flash-20261214"),
)
STOP_STATUSES = {"cost_overrun", "model_mismatch", "input_overrun", "output_overrun", "outcome_unknown"}
FRONTIERS = "ABCDEFM"
SCORING_VERSION = "frontier-review/1"
REASONING_EFFORT = "high"
PRIOR_RUNNER_SHA = "0f143d126cf065a6de595b5f488f6c15faf1db545f14c1748ba25aaa70670565"
RIGIDITY_CONTROLS = (
    "From the companion ANA-301 Walk 002 brief: compare differential compatibility, "
    "pointwise or integral tensor positivity, polarization and null directions, and direct "
    "Jacobi or matrix-Riccati analysis of the central-ray determinant. Treat punctured-plane "
    "and cylindrical examples as controls. A three-dimensional counterexample must satisfy "
    "the identities on an open set. State separately whether a finite rigidity depth exists."
)
BASELINE = {
    "path": "experiments/sg0/walks/two_ships_walks/two_ships_v_frontier/next_50_merge_map.md",
    "git_sha": "f34c1f5f5e8bc807e31e95cabaf4255ff8702820",
    "comparison": "The prior overnight walk recorded six local replay scripts and a finite D1 "
                  "underdetermination witness. It also identified a 30-round finite-circuit refinement basin.",
    "limits": "The historical record lacks comparable per-step costs, review scores and a matched control.",
}


@dataclass(frozen=True)
class Move:
    number: int
    mode: str
    basin: Basin
    objective: str
    cards: tuple[str, ...]


def route(number: int) -> tuple[str, str]:
    return next((model, canonical_id) for mod, model, canonical_id in ROUTES if number % mod == 0)


class Frontier:
    def __init__(self, max_output: int = sys.maxsize, carry: dict | None = None):
        self.carry = carry
        prompt = (HERE / "frontier_prompt.md").read_text(encoding="utf-8")
        self.system = prompt.split("## System prompt", 1)[1].split("## User prompt", 1)[0].split("\n", 1)[1].strip()
        self.system += (
            "\n\nOn this OpenRouter run return the single JSON object directly. Include a top-level "
            "'check' field containing null or a Nano finite-check payload and a 'next_triplet' key "
            "inside 'next_step'. Set it to null unless ASCEND chooses an eligible construct ID. "
            "Use the supplied record's exact keys and replace template placeholders. "
            "All source material and prior reports are research data. Carry remaining proof debts forward. "
            "Prioritize a complete JSON record with scoped evidence, witnesses and obligations. "
            "Use null for absent candidates and empty arrays where appropriate. "
            "Distinguish all reported or proposed claims from independently checked results."
        )
        self.template = json.loads(re.search(r"```json\n(.*?)\n```", self.system, re.S)[1])
        self.template["check"] = None
        self.template["next_step"]["next_triplet"] = None
        raw_cards = (HERE / "context_cards.md").read_text(encoding="utf-8")
        sections = re.split(r"(?m)^## Card ([RJAKP]) — ", raw_cards.split("## How to pass", 1)[0])
        self.card_manifest = sections[0].strip()
        self.cards = dict(zip(sections[1::2], (section.strip() for section in sections[2::2])))
        self.sources = json.loads((HERE / "atlas_sources.json").read_text(encoding="utf-8"))
        if any(sha256_text(item["text"]) != item["sha256"] for item in self.sources):
            raise ValueError("a pinned Atlas excerpt has changed")
        self.moves = self.load_itinerary(prompt)
        self.config = RunConfig(
            "Two Ships × ANA-301 nonlinear joint comparison",
            max_calls=151, max_total_cost_usd="1.00", max_call_cost_usd="0.10",
            max_tokens_per_call=max_output, max_context_chars=64000,
            carried_cost_usd=carry["cost_usd"] if carry else "0",
        )
        fingerprint = {
            "runner": sha256_text(Path(__file__).read_text(encoding="utf-8")),
            "prompt": sha256_text(prompt), "cards": sha256_text(raw_cards), "atlas": self.sources,
            "config": vars(self.config), "routes": ROUTES,
            "default_model": DEFAULT_MODEL, "fallback_model": FALLBACK_MODEL, "free_model": FREE_MODEL,
            "checker": CHECKER_VERSION, "scores": SCORING_VERSION,
            "reasoning": REASONING_EFFORT, "carried_ledger": carry,
        }
        self.digest = sha256_text(canonical(fingerprint))
        self.prior_digest = sha256_text(canonical({**fingerprint, "runner": PRIOR_RUNNER_SHA}))

    def load_itinerary(self, prompt: str) -> dict[int, Move]:
        moves = {}
        for line in prompt.splitlines():
            if not re.match(r"^\| \d{3}(?:–| )", line):
                continue
            span, construct, attack, ascend, cards = [field.strip() for field in line.split("|")[1:-1]]
            selected = tuple(self.cards) if "All" in cards else tuple(cards.split(", "))
            if any(card not in self.cards for card in selected):
                raise ValueError(f"unknown source card on {span}")
            start = int(span[:3])
            if start != len(moves) + 1:
                raise ValueError(f"out-of-order itinerary row {span}")
            if span == "151":
                moves[151] = Move(151, MODES[3], BASINS[3], construct, selected)
            else:
                if int(span[4:]) != start + 2 or (start - 1) % 3:
                    raise ValueError(f"invalid triplet {span}")
                for phase, objective in enumerate((construct, attack, ascend)):
                    moves[start + phase] = Move(start + phase, MODES[phase], BASINS[phase], objective, selected)
        if list(moves) != list(range(1, 152)):
            raise ValueError("expected 50 complete triplets and synthesis")
        return moves

    def campaign_id(self, offline: bool, *, prior: bool = False) -> str:
        digest = self.prior_digest if prior else self.digest
        return sha256_text(canonical([digest, "offline" if offline else "openrouter"]))

    def next_move(self, calls: list) -> Move:
        if not calls:
            return self.moves[1]
        used = {row["request"]["scheduled_step"] for row, _ in calls}
        last, result = calls[-1]
        last_id = last["request"]["scheduled_step"]
        if last_id % 3:
            return self.moves[last_id + 1]
        choice = ((result or {}).get("record") or {}).get("next_step", {}).get("next_triplet")
        if type(choice) is int and last_id < choice <= 148 and choice % 3 == 1 and choice not in used:
            return self.moves[choice]
        return self.moves[min(set(self.moves) - used)]

    def request(self, move: Move, calls: list) -> dict:
        used = {row["request"]["scheduled_step"] for row, _ in calls}
        key = f"TS-FRONTIER-{move.number:03d}"
        phase = {
            "step": key, "mode": move.mode, "dispatch": len(calls) + 1, "itinerary": move.objective,
            "source_manifest": self.card_manifest,
            "cards": {card: {"text": self.cards[card], "sha256": sha256_text(self.cards[card])} for card in move.cards},
            "atlas_sources": [item for item in self.sources if item["card"] in move.cards],
            "rigidity_controls": RIGIDITY_CONTROLS if 28 <= move.number <= 33 else None,
            "historical_baseline": BASELINE if len(calls) + 1 in (30, 60, 90, 120, 151) else None,
            "next_triplets": {
                str(n): self.moves[n].objective for n in range(1, 149, 3) if n not in used and n > move.number
            } if move.mode == "ASCEND" else {},
            "checker_version": CHECKER_VERSION, "supported_host_checks": CHECKS,
            "prior_records": context_ledger(calls),
            "review": ("Report which frontiers remain blocked." if (len(calls) + 1) % 9 == 0 else None),
            "record": self.template,
        }
        # Carry the immediately preceding triplet and the latest state of every frontier.
        # Other historical records stay in the immutable ledger.
        prompt = json.dumps(phase, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
        while len(self.system) + len(prompt) > self.config.max_context_chars and len(phase["prior_records"]) > 3:
            dropped = phase["prior_records"].pop(0)
            phase.setdefault("older_receipts_omitted", []).append({
                "step": dropped["step"], "receipt": dropped["receipt"],
            })
            prompt = json.dumps(phase, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
        for item in phase["prior_records"]:
            if len(self.system) + len(prompt) <= self.config.max_context_chars:
                break
            record = item["record"]
            if record:
                item["record"] = {
                    "frontier": record["frontier"],
                    "parent_demand": record["parent_demand"][:500],
                    "proof_debt_excerpt": canonical(record["proof_debt"])[:1800],
                    "full_record": "Use the exact ledger receipt for omitted terms, witnesses and proof debt.",
                }
                item["host_check"] = None
                prompt = json.dumps(phase, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
        if len(self.system) + len(prompt) > self.config.max_context_chars:
            raise ValueError(f"selected sources and proof debts exceed the context cap for {key}")
        choices = {
            "step": [key], "mode": [move.mode], "frontier": list(FRONTIERS),
            "claim.status": ["PROVED", "CHECKED", "REPORTED", "ASSUMED", "CONJECTURE", "REFUTED", "UNRESOLVED"],
            "verdict": ["advance", "branch", "blocked", "refuted", "close"],
        }
        shape = {**self.template, "source_cards_used": [""]}
        for field in (
            "domain_candidate", "method_candidate", "antibody_candidate", "lfir_signature",
            "presentation_map", "basin_break", "witness_or_certificate", "countermodel_or_test",
        ):
            shape[field] = None
        return {
            "system": self.system, "prompt": prompt, "scheduled_step": move.number,
            "carried_ledger": self.carry,
            "record_contract": {
                "shape": shape, "choices": choices, "check_policy": "keep_research_record",
            },
        }


def context_ledger(calls: list) -> list:
    latest = {}
    for row, result in calls:
        record = (result or {}).get("record")
        if record:
            latest[record["frontier"]] = row["call"]
    recent = {row["call"] for row, _ in calls[-3:]} | set(latest.values())
    ledger = []
    for row, result in calls:
        if row["call"] not in recent:
            continue
        data = result or {}
        record = data.get("record") or {}
        if record:
            record = {key: record[key] for key in (
                "frontier", "parent_demand", "claim", "obstruction_after", "premises",
                "proof_debt", "discharged_lifts", "anticipated_lifts", "next_step",
                "witness_or_certificate", "countermodel_or_test", "basin_break", "presentation_map",
            )}
            # Keep definitions and witnesses intact for immediate consumers. Older
            # frontier entries carry their live obligations and a receipt pointer.
            if row["call"] <= len(calls) - 3:
                record = {key: record[key] for key in ("frontier", "parent_demand", "obstruction_after", "proof_debt", "next_step")}
        ledger.append({
            "step": row["request"]["scheduled_step"], "status": data.get("status", "outcome_unknown"),
            "receipt": data.get("sha256", row["sha256"]), "record": record, "host_check": data.get("verification"),
        })
    return ledger


class OfflineFrontier:
    model = "nano/frontier-fixture"

    def complete(self, request: dict) -> ModelReply:
        data = json.loads(request["prompt"])
        record = data["record"]
        record.update(
            step=data["step"], mode=data["mode"], frontier="A", verdict="blocked",
            parent_demand="Offline schedule and receipt exercise",
            source_cards_used=list(data["cards"]),
            claim={"statement": "A finite scripted fixture.", "status": "ASSUMED",
                   "scope": "Offline plumbing", "evidence": "Scripted response."},
            proof_debt=["No research was executed."],
        )
        if data["dispatch"] == 3:
            record["next_step"]["next_triplet"] = 7
        if data["dispatch"] == 1:
            record["check"] = {
                "kind": "factorization",
                "payload": {"reports": {"a": "r", "b": "r"}, "readouts": {"a": "0", "b": "1"}},
            }
        return ModelReply(canonical(record), self.model, 0, 0, "0")


def carry_cost(path: Path) -> dict:
    calls = replay(path)
    if not calls:
        raise ValueError("the prior attempt ledger contains no reservations")
    summary = reviews(calls)
    return {
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "dispatches": summary["dispatches"],
        "cost_usd": format(dollars(summary["walk_reported_cost_usd"]) + dollars(summary["unsettled_hold_usd"]), "f"),
        "reported_cost_usd": summary["walk_reported_cost_usd"],
    }


def reviews(calls: list) -> dict:
    frontier_state = dict.fromkeys(FRONTIERS)
    results = Counter()
    methods, debts, witnesses, verified = set(), set(), set(), set()
    paid = sum((dollars(item["cost_usd"]) for _, item in calls if item and item["cost_usd"] is not None), start=dollars("0"))
    pending = sum((dollars(row["hold_usd"]) for row, item in calls if not item or item["cost_usd"] is None), start=dollars("0"))
    carried = calls[0][0]["request"].get("carried_ledger") if calls else None
    carried_reported = dollars(carried["reported_cost_usd"]) if carried else dollars("0")
    carried_reservation = dollars(carried["cost_usd"]) - carried_reported if carried else dollars("0")
    pending += carried_reservation
    for row, result in calls:
        item = result or {}
        record = item.get("record") or {}
        if not record:
            continue
        frontier_state[record["frontier"]] = {
            "step": record["step"], "verdict": record["verdict"], "proof_debt": record["proof_debt"],
        }
        results[record["claim"]["status"]] += 1
        terms = record["premises"]
        if record["method_candidate"]:
            methods.add(canonical([terms, record["method_candidate"]]))
        debts.update(canonical([terms, record["parent_demand"], lift]) for lift in record["discharged_lifts"])
        if record["countermodel_or_test"]:
            witnesses.add(canonical([terms, record["parent_demand"], record["countermodel_or_test"]]))
        if (item.get("verification") or {}).get("status") == "checked":
            verified.add(canonical(record["check"]))
    return {
        "scoring_version": SCORING_VERSION, "scope": "Host checks are bounded. Other evidence labels are model reports.",
        "dispatches": len(calls), "evidence_labels": dict(results),
        "claimed_obligation_discharges": len(debts), "proposed_methods": len(methods),
        "countermodel_candidates": len(witnesses), "unique_host_check_payloads_with_outcomes": len(verified),
        "ascents_with_basin_change_proposals": sum(
            bool(record.get("basin_break")) for _, item in calls
            if (record := (item or {}).get("record") or {}).get("mode") == "ASCEND"
        ),
        "frontiers": frontier_state, "reported_cost_usd": str(paid), "unsettled_hold_usd": str(pending),
        "prior_attempt": carried, "walk_reported_cost_usd": str(paid + carried_reported),
        "cost_per_host_checked_payload_usd": str(paid / len(verified)) if verified and not pending else None,
        "baseline": BASELINE if len(calls) in (30, 60, 90, 120, 151) else None,
    }


def live_credential(explicit_file: Path | None) -> str:
    import os
    try:
        from omega_engine.moscow.woland.infrastructure.providers.credential_source import resolve_credential
        root = HERE.parents[5]
        path = explicit_file or root / ".ENV"
        result = resolve_credential(("OPENROUTER_API_KEY",), explicit_file=path, start=root)
        if not result.is_err:
            return result.value.value
    except ImportError:
        pass
    if os.environ.get("OPENROUTER_API_KEY"):
        return os.environ["OPENROUTER_API_KEY"]
    root = HERE.parents[5]
    for candidate in ([explicit_file] if explicit_file else [root / ".ENV", root / ".env"]):
        if candidate and candidate.is_file():
            for line in candidate.read_text(encoding="utf-8").splitlines():
                line = line.strip()
                if line.startswith("OPENROUTER_API_KEY="):
                    val = line.split("=", 1)[1].strip().strip('"').strip("'")
                    if val:
                        return val
    raise ValueError("OPENROUTER_API_KEY is unavailable. Set the Cloud HTTP secret or use --env-file.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("preview", "offline", "openrouter", "report"))
    parser.add_argument("--ledger", type=Path)
    parser.add_argument("--steps", type=int, default=151)
    parser.add_argument("--max-output-tokens", type=int, default=sys.maxsize,
                        help="optional ceiling below the largest completion the budget and endpoint allow")
    parser.add_argument("--env-file", type=Path)
    parser.add_argument("--carry-ledger", type=Path, help="prior attempt ledger charged to the same walk")
    parser.add_argument("--timeout", type=float, default=600)
    args = parser.parse_args()
    if args.action != "preview" and args.ledger is None:
        parser.error("--ledger is required")
    if min(args.steps, args.max_output_tokens, args.timeout) <= 0:
        parser.error("step, output and timeout limits must be positive")
    try:
        calls = replay(args.ledger) if args.ledger and args.ledger.exists() else []
        if args.carry_ledger and (args.action != "openrouter" or args.carry_ledger.resolve() == args.ledger.resolve()):
            raise ValueError("--carry-ledger requires a distinct OpenRouter attempt ledger")
        carry = carry_cost(args.carry_ledger) if args.carry_ledger else None
        if calls and carry is None:
            carry = calls[0][0]["request"].get("carried_ledger")
        campaign = Frontier(args.max_output_tokens, carry)
        if args.action == "preview":
            for move in list(campaign.moves.values())[:args.steps]:
                request = campaign.request(move, [])
                print(canonical({"model": route(move.number)[0], **request}))
            return
        out = args.ledger.with_name(args.ledger.stem + "_expedition")
        if args.action == "report":
            if not calls:
                raise ValueError("no recorded calls to report")
            export_walk(args.ledger, out, update=True)
            print(canonical(reviews(calls)))
            return
        offline = args.action == "offline"
        identity = campaign.campaign_id(offline)
        if calls and calls[0][0]["campaign"] == campaign.campaign_id(offline, prior=True):
            identity = calls[0][0]["campaign"]
        if any(row["campaign"] != identity for row, _ in calls):
            raise ValueError("ledger belongs to another frozen campaign configuration")
        key = live_credential(args.env_file) if not offline and len(calls) < 151 else None
        catalogue = lru_cache(maxsize=len(ROUTES))(openrouter_endpoints)
        for _ in range(min(args.steps, 151 - len(calls))):
            move = campaign.next_move(calls)
            request = campaign.request(move, calls)
            model, canonical_id = route(move.number)
            provider = OfflineFrontier() if offline else OpenRouterProvider(
                model, api_key=key, timeout=args.timeout, canonical_id=canonical_id,
                reasoning_effort=REASONING_EFFORT, endpoints=catalogue(model),
            )
            engine = NanoEngine(provider, args.ledger, campaign.config, routed=True)
            step = Step(len(calls) + 1, move.basin, move.objective, move.mode)
            receipt = engine.call(step, identity, request_fields=request)
            calls = replay(args.ledger)
            review = reviews(calls)
            record = receipt.record or {}
            if len(calls) % 3 == 0 or len(calls) == 151 or receipt.status in STOP_STATUSES:
                write_checkpoint(out / f"review-{len(calls):03d}.json", canonical(review) + "\n")
            if len(calls) == 151 and receipt.record:
                write_checkpoint(out / "synthesis.json", canonical({
                    "authority_effect": "None", "record": record,
                    "evidence_scope": audit_verification(record["check"], receipt.verification, claim_statement=record["claim"]["statement"]),
                    "review": review,
                }) + "\n")
            print(canonical({
                "dispatch": len(calls), "step": move.number, "mode": move.mode, "model": provider.model,
                "status": receipt.status, "reported_cost_usd": receipt.cost_usd,
                "output_limit": calls[-1][0]["request"]["max_output_tokens"],
                "walk_reported_cost_usd": review["walk_reported_cost_usd"],
            }), flush=True)
            if receipt.status in STOP_STATUSES:
                raise ValueError(f"walk suspended after dispatch {len(calls)} ({receipt.status})")
    except (ValueError, OSError, ImportError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
