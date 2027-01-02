"""Dispatch, check, and replay a single stream of research calls."""
from __future__ import annotations

import json
import re
import subprocess
from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path
from typing import Protocol

from .basins import validate_basin_streak
from .ledger import append_event, canonical, locked_ledger, paired_calls, read_events, sha256_text
from .prompts import SYSTEM, Step, build_prompt
from .providers import ModelReply
from .records import Basin, Proposal, Receipt
from .verification import check_payload


class Provider(Protocol):
    model: str

    def complete(self, request: dict) -> ModelReply: ...


def dollars(value: str) -> Decimal:
    if not isinstance(value, str) or re.fullmatch(r"\d{1,16}(?:\.\d{1,12})?", value) is None:
        raise ValueError("expected a nonnegative USD amount in decimal notation")
    return Decimal(value)


@dataclass(frozen=True)
class RunConfig:
    question: str
    max_calls: int = 20
    max_total_cost_usd: str = "1.00"
    max_call_cost_usd: str = "0.05"
    max_tokens_per_call: int = 1400
    max_context_chars: int = 10000


def inspect_reply(text: str) -> tuple[str, Proposal | None, dict | None]:
    try:
        proposal = Proposal.from_json(json.loads(text))
    except (ValueError, KeyError, RecursionError):
        return "malformed", None, None
    return "answered", proposal, check_payload(proposal.check)


class NanoEngine:
    def __init__(self, provider: Provider, ledger_path: Path, config: RunConfig):
        self.provider = provider
        self.ledger_path = ledger_path
        self.config = config
        if min(config.max_calls, config.max_tokens_per_call, config.max_context_chars) < 1:
            raise ValueError("run limits must be positive")
        self.cap = dollars(config.max_total_cost_usd) if config.max_total_cost_usd else None
        self.hold = dollars(config.max_call_cost_usd) if config.max_call_cost_usd else None

    def call(self, step: Step, campaign: str | None = None) -> Receipt:
        with locked_ledger(self.ledger_path) as stream:
            events = read_events(stream)
            calls = paired_calls(events)
            if len(calls) >= self.config.max_calls:
                raise ValueError("run call budget exhausted")
            if campaign is not None and step.number != len(calls) + 1:
                raise ValueError("campaign step must follow the previous dispatch")
            if calls and any(
                row["campaign"] != campaign or row["model"] != self.provider.model
                for row, _ in calls
            ):
                raise ValueError("ledger already belongs to another campaign or model")
            if any(result and result["status"] in {"cost_overrun", "model_mismatch", "output_overrun"}
                   for _, result in calls):
                raise ValueError("relay contract breached on an earlier call")
            history = [Basin(row["basin"]) for row, _ in calls]
            validate_basin_streak(history, step.basin)
            held_or_spent = sum(
                dollars(row["hold_usd"] if result is None or result["cost_usd"] is None
                        else result["cost_usd"])
                for row, result in calls
            )
            if self.hold is not None and self.cap is not None and held_or_spent + self.hold > self.cap:
                raise ValueError("run cost budget would be exceeded")
            findings = [dict(result or {}, step=row["step"]) for row, result in calls]
            prompt = build_prompt(self.config.question, step, findings, self.config.max_context_chars)
            request = {
                "model": self.provider.model, "system": SYSTEM, "prompt": prompt,
                "max_output_tokens": self.config.max_tokens_per_call,
                "max_cost_usd": format(self.hold, "f") if self.hold is not None else None,
            }
            number = len(calls) + 1
            append_event(
                stream, events, type="reserve", call=number, step=step.number,
                basin=step.basin.value, campaign=campaign, model=self.provider.model,
                hold_usd=format(self.hold, "f") if self.hold is not None else "0", request=request,
                request_sha256=sha256_text(canonical(request)),
            )
            receipt = self._dispatch(number, request)
            append_event(stream, events, type="settle", **receipt.as_json())
            from .export_walk import export_walk
            export_walk(self.ledger_path, self.ledger_path.parent / (self.ledger_path.stem + "_expedition"), update=True)
            return receipt

    def _dispatch(self, number: int, request: dict) -> Receipt:
        try:
            reply = self.provider.complete(request)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError):
            return Receipt(number, "outcome_unknown")
        try:
            cost = dollars(reply.cost_usd) if reply.cost_usd is not None else None
        except (TypeError, ValueError):
            cost = None
        bounded = len(reply.text) <= 8_000_000
        if cost is not None and self.hold is not None and cost > self.hold:
            status = "cost_overrun"
        elif reply.model != self.provider.model:
            status = "model_mismatch"
        elif reply.output_tokens is not None and reply.output_tokens > request["max_output_tokens"]:
            status = "output_overrun"
        elif not bounded:
            status = "malformed"
        else:
            status, proposal, result = inspect_reply(reply.text)
            return Receipt(
                number, status, proposal, result, reply.text, sha256_text(reply.text),
                reply.input_tokens, reply.output_tokens, format(cost, "f") if cost is not None else None,
                reply.provider_receipt,
            )
        return Receipt(
            number, status, response=reply.text if bounded else None, response_sha256=sha256_text(reply.text),
            input_tokens=reply.input_tokens, output_tokens=reply.output_tokens,
            cost_usd=format(cost, "f") if cost is not None else None,
            provider_receipt=reply.provider_receipt,
        )


def replay(path: Path) -> list[tuple[dict, dict | None]]:
    with path.open(encoding="utf-8") as stream:
        events = read_events(stream)
    history = []
    calls = paired_calls(events)
    for reservation, result in calls:
        basin = Basin(reservation["basin"])
        validate_basin_streak(history, basin)
        history.append(basin)
        if sha256_text(canonical(reservation["request"])) != reservation["request_sha256"]:
            raise ValueError("stored request hash mismatch")
        if result is None or result["response"] is None:
            continue
        if sha256_text(result["response"]) != result["response_sha256"]:
            raise ValueError("stored response hash mismatch")
        if result["status"] in {"answered", "malformed"}:
            status, proposal, verification = inspect_reply(result["response"])
            reconstructed = Receipt(reservation["call"], status, proposal, verification).as_json()
            if any(canonical(result[field]) != canonical(reconstructed[field])
                   for field in ("status", "proposal", "verification")):
                raise ValueError(f"check no longer replays for call {reservation['call']}")
    return calls
