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
from .providers import ModelReply, ProviderFailure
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
    carried_cost_usd: str = "0"


def inspect_reply(text: str) -> tuple[str, Proposal | None, dict | None]:
    try:
        proposal = Proposal.from_json(json.loads(text))
    except (ValueError, KeyError, RecursionError):
        return "malformed", None, None
    return "answered", proposal, check_payload(proposal.check)


def inspect_record(text: str, contract: dict) -> tuple[str, dict | None, dict | None]:
    """Replay a campaign's declarative shape and any supported finite check."""
    try:
        text = text.strip()
        if text.startswith("```json\n") and text.endswith("\n```"):
            text = text.removeprefix("```json\n").removesuffix("\n```")
        record = json.loads(text)
        canonical(record)  # Reject non-JSON constants accepted by json.loads.
        validate_shape(record, contract["shape"])
        for path, choices in contract["choices"].items():
            field = record
            for key in path.split("."):
                field = field[key]
            if field not in choices:
                raise ValueError(f"unexpected value in {path}")
        check = record.get("check")
        if check is not None:
            try:
                validate_shape(check, {"kind": "", "payload": None})
                if not isinstance(check["payload"], dict):
                    raise ValueError("check payload must be an object")
            except ValueError:
                if contract.get("check_policy") != "keep_research_record":
                    raise
                return "answered", record, {"status": "unverified", "reason": "unsupported check payload shape"}
        return "answered", record, check_payload(check)
    except (TypeError, ValueError, KeyError, RecursionError):
        return "malformed", None, None


def validate_shape(value: object, shape: object) -> None:
    if shape is None:  # Extension fields owned by the campaign.
        return
    if type(value) is not type(shape):
        raise ValueError("unexpected record field type")
    if isinstance(shape, dict):
        if set(value) != set(shape):
            raise ValueError("unexpected record fields")
        for key, child in shape.items():
            validate_shape(value[key], child)
    if isinstance(shape, list) and len(shape) == 1:
        for item in value:
            validate_shape(item, shape[0])


class NanoEngine:
    def __init__(self, provider: Provider, ledger_path: Path, config: RunConfig, *, routed: bool = False):
        self.provider = provider
        self.ledger_path = ledger_path
        self.config = config
        self.routed = routed
        if min(config.max_calls, config.max_tokens_per_call, config.max_context_chars) < 1:
            raise ValueError("run limits must be positive")
        self.carried_cost = dollars(config.carried_cost_usd)
        self.cap = dollars(config.max_total_cost_usd) if config.max_total_cost_usd else None
        self.hold = dollars(config.max_call_cost_usd) if config.max_call_cost_usd else None

    def call(self, step: Step, campaign: str | None = None, *, request_fields: dict | None = None) -> Receipt:
        if self.routed and not campaign:
            raise ValueError("routed dispatch requires a frozen campaign ID")
        with locked_ledger(self.ledger_path) as stream:
            events = read_events(stream)
            calls = paired_calls(events)
            if len(calls) >= self.config.max_calls:
                raise ValueError("run call budget exhausted")
            if campaign is not None and step.number != len(calls) + 1:
                raise ValueError("campaign step must follow the previous dispatch")
            if calls and any(
                row["campaign"] != campaign or (not self.routed and row["model"] != self.provider.model)
                for row, _ in calls
            ):
                raise ValueError("ledger already belongs to another campaign or model")
            if any(result and result["status"] in {"cost_overrun", "model_mismatch", "output_overrun", "input_overrun"}
                   for _, result in calls):
                raise ValueError("relay contract breached on an earlier call")
            history = [Basin(row["basin"]) for row, _ in calls]
            validate_basin_streak(history, step.basin)
            held_or_spent = sum(
                dollars(row["hold_usd"] if result is None or result["cost_usd"] is None
                        else result["cost_usd"])
                for row, result in calls
            ) + self.carried_cost
            if request_fields is None:
                findings = [dict(result or {}, step=row["step"]) for row, result in calls]
                prompt = build_prompt(self.config.question, step, findings, self.config.max_context_chars)
                request_fields = {"system": SYSTEM, "prompt": prompt}
            request = {
                **request_fields, "model": self.provider.model,
                "max_output_tokens": self.config.max_tokens_per_call,
                "max_cost_usd": format(self.hold, "f") if self.hold is not None else None,
            }
            reserve = self.hold
            prepare = getattr(self.provider, "prepare", None)
            if prepare is not None:
                available = min(self.hold, self.cap - held_or_spent) if self.hold is not None and self.cap is not None else None
                quote = prepare(request, available_usd=available)
                if quote is not None:
                    reserve = dollars(quote["cost_usd"])
                    if self.hold is None or self.cap is None or reserve > self.hold:
                        raise ValueError("priced dispatch would exceed the call cap or is missing a spend limit")
                    request["max_output_tokens"] = quote["max_output_tokens"]
                    request["budget_quote"] = quote
            if reserve is not None and self.cap is not None and held_or_spent + reserve > self.cap:
                raise ValueError("run cost budget would be exceeded")
            number = len(calls) + 1
            append_event(
                stream, events, type="reserve", call=number, step=step.number,
                basin=step.basin.value, campaign=campaign, model=self.provider.model,
                hold_usd=format(reserve, "f") if reserve is not None else "0", request=request,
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
        except ProviderFailure as failure:
            return Receipt(number, "outcome_unknown", provider_receipt=failure.receipt)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError):
            return Receipt(number, "outcome_unknown")
        try:
            cost = dollars(reply.cost_usd) if reply.cost_usd is not None else None
        except (TypeError, ValueError):
            cost = None
        bounded = len(reply.text) <= 8_000_000
        quote = request.get("budget_quote")
        ceiling = dollars(quote["cost_usd"]) if quote else self.hold
        if cost is not None and ceiling is not None and cost > ceiling:
            status = "cost_overrun"
        elif not reply.model and (reply.provider_receipt or {}).get("provider") == "openrouter":
            status = "outcome_unknown"
        elif reply.model not in (quote["served_model_ids"] if quote else [self.provider.model]):
            status = "model_mismatch"
        elif reply.output_tokens is not None and reply.output_tokens > request["max_output_tokens"]:
            status = "output_overrun"
        elif quote and reply.input_tokens is not None and reply.input_tokens > quote["max_input_tokens"]:
            status = "input_overrun"
        elif reply.finish_reason == "length":
            status = "truncated"
        elif not bounded:
            status = "malformed"
        else:
            contract = request.get("record_contract")
            if contract:
                status, record, result = inspect_record(reply.text, contract)
                proposal = None
            else:
                status, proposal, result = inspect_reply(reply.text)
                record = None
            return Receipt(
                number, status, proposal, result, reply.text, sha256_text(reply.text),
                reply.input_tokens, reply.output_tokens, format(cost, "f") if cost is not None else None,
                reply.provider_receipt, record,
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
            contract = reservation["request"].get("record_contract")
            if contract:
                status, record, verification = inspect_record(result["response"], contract)
                reconstructed = {"status": status, "record": record, "verification": verification}
            else:
                status, proposal, verification = inspect_reply(result["response"])
                reconstructed = Receipt(reservation["call"], status, proposal, verification).as_json()
                reconstructed = {field: reconstructed[field] for field in ("status", "proposal", "verification")}
            if any(canonical(result.get(field)) != canonical(value) for field, value in reconstructed.items()):
                raise ValueError(f"check no longer replays for call {reservation['call']}")
    return calls
