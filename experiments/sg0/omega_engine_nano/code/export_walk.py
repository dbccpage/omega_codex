"""Read-only ledger replay and Regge expedition-style evidence export.

No provider calls. raw.json includes the recorded Nano event pair and any retained provider response.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from tempfile import NamedTemporaryFile
from collections import Counter
from decimal import Decimal
from pathlib import Path

from .engine import replay
from .records import Proposal


def _json(value: object) -> str:
    return json.dumps(value, indent=2, ensure_ascii=True, sort_keys=True, allow_nan=False) + "\n"


def write_checkpoint(path: Path, value: str) -> None:
    """Publish a complete checkpoint file after the ledger has settled."""
    if path.exists() and path.read_text(encoding="utf-8") == value:
        return
    with NamedTemporaryFile(mode="w", encoding="utf-8", newline="\n", dir=path.parent, delete=False) as stream:
        pending = Path(stream.name)
        try:
            stream.write(value)
            stream.flush()
            os.fsync(stream.fileno())
            stream.close()
            pending.replace(path)
        finally:
            pending.unlink(missing_ok=True)


def _diagnostic(response: str | None) -> tuple[str | None, object]:
    if response is None:
        return "response unavailable", None
    try:
        value = json.loads(response)
    except ValueError as exc:
        return f"invalid JSON: {exc}", None
    try:
        Proposal.from_json(value)
    except (ValueError, KeyError, RecursionError, TypeError) as exc:
        return f"proposal schema rejected: {exc}", value
    return None, None


def export_walk(ledger: Path, out: Path, *, update: bool = False) -> dict:
    calls = replay(ledger)
    if out.resolve().exists() and not update:
        raise ValueError("export destination already exists; preserve historical evidence")
    out.mkdir(parents=True, exist_ok=update)
    costs, rows = [], []
    for reservation, settlement in calls:
        n = reservation["step"]
        name = f"TR-{reservation['call']:03d}"
        folder = out / name
        folder.mkdir(exist_ok=update)
        request = reservation["request"]
        result = settlement or {}
        response = result.get("response")
        status = result.get("status", "outcome_unknown")
        verification = result.get("verification")
        contract = request.get("record_contract")
        diagnostic, rejected = (None, None)
        if status == "malformed":
            diagnostic, rejected = ("campaign record rejected", None) if contract else _diagnostic(response)
        provider_receipt = result.get("provider_receipt") or {}
        provider_response = provider_receipt.get("response")
        raw = {
            "schema": "nano.recorded-event-pair/v1",
            "provider_response": provider_response,
            "provenance": "Exact recorded Nano ledger events; provider response is included when retained.",
            "reservation": reservation,
            "settlement": settlement,
        }
        prompt = "SYSTEM\n\n" + request["system"] + "\n\nUSER\n\n" + request["prompt"]
        # No invented response text; an absent response is distinct in record/raw/usage.
        write_checkpoint(folder / "prompt.txt", prompt)
        write_checkpoint(folder / "response.md", response if response is not None else "")
        write_checkpoint(folder / "raw.json", _json(raw))
        record = {
            "round": name,
            "step": n,
            "basin": reservation["basin"],
            "status": status,
            "authority_effect": "None",
            "proposal": result.get("proposal"),
            "verification": verification,
            "parse_diagnostic": diagnostic,
            "rejected_response_json": rejected,
            "request_sha256": reservation["request_sha256"],
            "response_sha256": result.get("response_sha256"),
            "reservation_sha256": reservation["sha256"],
            "settlement_sha256": result.get("sha256"),
        }
        if contract:
            record["campaign_record"] = result.get("record")
            record["scheduled_step"] = request.get("scheduled_step")
        write_checkpoint(folder / "record.json", _json(record))
        cost = result.get("cost_usd")
        if cost is not None:
            costs.append(Decimal(cost))
        provider_usage = (provider_response or {}).get("usage") or {}
        choices = (provider_response or {}).get("choices") or []
        usage = {
            "round": name, "model_requested": reservation["model"],
            "prompt_tokens": result.get("input_tokens"), "completion_tokens": result.get("output_tokens"),
            "cost_usd": cost, "record_parsed": (result.get("proposal") is not None or result.get("record") is not None),
            "finish": choices[0].get("finish_reason") if choices else None,
            "reasoning_tokens": (provider_usage.get("completion_tokens_details") or {}).get("reasoning_tokens"),
            "latency_s": provider_receipt.get("latency_s"), "provider": provider_receipt.get("provider"),
            "generation_id": (provider_response or {}).get("id"), "model_served": (provider_response or {}).get("model"),
            "metadata_note": "Null means not preserved by this run; not zero, stop, or a verified provider identity.",
        }
        write_checkpoint(folder / "usage.json", _json(usage))
        rows.append({
            "round": name, "basin": reservation["basin"], "status": status,
            "host_status": (verification or {}).get("status"),
            "known_cost_usd": cost, "prompt_tokens": usage["prompt_tokens"],
            "completion_tokens": usage["completion_tokens"],
            "response_sha256": record["response_sha256"],
            "statement": ((record.get("campaign_record") or {}).get("claim") or
                          record["proposal"] or {}).get("statement"),
        })
    summary = {
        "authority_effect": "None",
        "source_ledger_sha256": hashlib.sha256(ledger.read_bytes()).hexdigest(),
        "calls": len(rows), "settled_calls": sum(s is not None for _, s in calls),
        "statuses": dict(Counter(row["status"] for row in rows)),
        "host_statuses": dict(Counter(row["host_status"] or "not_run" for row in rows)),
        "known_cost_usd": format(sum(costs, Decimal(0)), "f"),
        "missing_cost_records": len(rows) - len(costs),
        "known_prompt_tokens": sum(row["prompt_tokens"] or 0 for row in rows),
        "known_completion_tokens": sum(row["completion_tokens"] or 0 for row in rows),
        "rounds": rows,
        "limitations": ["Provider metadata is unavailable for calls whose receipts were not retained."] if any(not (s or {}).get("provider_receipt") for _, s in calls) else [],
    }
    write_checkpoint(out / "summary.json", _json(summary))
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    summary = export_walk(args.ledger, args.out)
    print(_json({k: v for k, v in summary.items() if k != "rounds"}), end="")


if __name__ == "__main__":
    main()
