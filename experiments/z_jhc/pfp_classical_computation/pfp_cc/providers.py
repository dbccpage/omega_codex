"""Multi-provider transport adapter with fail-closed budget reservation and Seam 2 logit_bias support.

AuthorityEffect: None. Never logs or prints secret values from `.env`.
"""

from __future__ import annotations

import json
import os
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from dotenv import dotenv_values
from openai import APITimeoutError, BadRequestError, OpenAI, RateLimitError

from .canonical import canonical_json_bytes, sha256_bytes

REPO_ROOT = Path(__file__).resolve().parents[4]


@dataclass(frozen=True)
class ProviderSpec:
    name: str
    base_url: str
    env_key: str
    api_mode: str  # "responses" or "chat"
    fallback_env_key: str = ""
    billable_work_bounded: bool = True


PROVIDERS: dict[str, ProviderSpec] = {
    "openai": ProviderSpec("openai", "https://api.openai.com/v1", "OPENAI_API_KEY", "responses", billable_work_bounded=True),
    "sakana": ProviderSpec(
        "sakana",
        "https://api.sakana.ai/v1",
        "FUGU_API_KEY",
        "responses",
        "SAKANA_API_KEY",
        billable_work_bounded=False,
    ),
    "nvidia": ProviderSpec(
        "nvidia", "https://integrate.api.nvidia.com/v1", "NVIDIA_API_KEY", "chat", billable_work_bounded=False
    ),
    "groq": ProviderSpec("groq", "https://api.groq.com/openai/v1", "GROQ_API_KEY", "chat", billable_work_bounded=False),
    "cerebras": ProviderSpec(
        "cerebras", "https://api.cerebras.ai/v1", "CEREBRAS_API_KEY", "chat", billable_work_bounded=False
    ),
}

PARTIAL_COST_SOURCES = frozenset({"PUBLISHED_TOOL_RATE_ONLY"})

# Standard published short-context integer micro-USD rates per 1M tokens (`Fraction` / int exact).
RATES_PER_M: dict[str, tuple[int, int] | None] = {
    "gpt-4o-mini": (150_000, 600_000),
    "gpt-6.2-sol": (2_000_000, 10_000_000),
    "gpt-6.2-astra": (8_000_000, 40_000_000),
    "fugu-max": (5_000_000, 30_000_000),
    "fugu-ultra-v2.0": (5_000_000, 30_000_000),
}


def resolve_secret_in_memory(provider: str) -> str:
    """Resolve API credential from environment/.env without persisting or printing it."""
    spec = PROVIDERS[provider]
    env_file = REPO_ROOT / ".env"
    values = dotenv_values(env_file) if env_file.is_file() else {}
    val = os.environ.get(spec.env_key) or values.get(spec.env_key) or ""
    if not val and spec.fallback_env_key:
        val = os.environ.get(spec.fallback_env_key) or values.get(spec.fallback_env_key) or ""
    if not val:
        raise RuntimeError(f"Missing credential env var for provider {provider}")
    return str(val)


def estimate_usage_microusd(
    model: str,
    usage: dict[str, Any] | None,
    *,
    file_search_calls: int = 0,
) -> tuple[int | None, str]:
    """Compute conservative upper-bound integer micro-USD when pricing is declared; else UNREPORTED."""
    tool_microusd = file_search_calls * 2_500  # Published OpenAI $2.50 / 1,000 file_search calls
    if not isinstance(usage, dict):
        return (tool_microusd, "PUBLISHED_TOOL_RATE_ONLY") if file_search_calls > 0 else (None, "PROVIDER_UNREPORTED")
    # Extract input/output tokens across responses or chat completions schemas
    in_tok = usage.get("input_tokens") if "input_tokens" in usage else usage.get("prompt_tokens")
    out_tok = usage.get("output_tokens") if "output_tokens" in usage else usage.get("completion_tokens")
    if type(in_tok) is not int or type(out_tok) is not int:
        return (tool_microusd, "PUBLISHED_TOOL_RATE_ONLY") if file_search_calls > 0 else (None, "PROVIDER_UNREPORTED")
    rate = RATES_PER_M.get(model)
    if rate is None:
        return None, "PROVIDER_UNREPORTED"
    extra_in = 0
    extra_out = 0
    in_det = usage.get("input_tokens_details")
    out_det = usage.get("output_tokens_details")
    if isinstance(in_det, dict) and type(in_det.get("orchestration_input_tokens")) is int:
        extra_in = in_det["orchestration_input_tokens"]
    if isinstance(out_det, dict) and type(out_det.get("orchestration_output_tokens")) is int:
        extra_out = out_det["orchestration_output_tokens"]
    microusd = ((in_tok + extra_in) * rate[0] + (out_tok + extra_out) * rate[1] + 999_999) // 1_000_000 + tool_microusd
    return microusd, "PUBLISHED_RATE_UPPER_BOUND"


class BudgetLedger:
    """Durable pre-dispatch expenditure threshold and reservation tracker across all providers."""

    def __init__(
        self,
        path: Path,
        cap_microusd: int = 4_000_000,
        *,
        allow_unreported_providers: bool = False,
    ) -> None:
        self.path = path
        self.cap_microusd = cap_microusd
        self.allow_unreported_providers = allow_unreported_providers
        self.path.parent.mkdir(parents=True, exist_ok=True)
        if not self.path.exists():
            init_doc = {
                "cap_microusd": cap_microusd,
                "cap_mode": (
                    "ESTIMATE_THRESHOLD_WITH_UNREPORTED_PROVIDERS"
                    if allow_unreported_providers
                    else "PRICED_PROVIDERS_RESERVED_BOUND"
                ),
                "spent_microusd": 0,
                "unreported_cost_attempts": 0,
                "cap_exceeded_after_settlement": False,
                "attempts": [],
            }
            self.path.write_text(json.dumps(init_doc, indent=2) + "\n", encoding="utf-8")

    @staticmethod
    def _attempt_held_microusd(row: dict[str, Any]) -> int:
        if row.get("state") == "RESERVED" and type(row.get("reserved_microusd")) is int:
            return row["reserved_microusd"]
        if type(row.get("unresolved_liability_microusd")) is int:
            return row["unresolved_liability_microusd"]
        return 0

    def has_attempt(self, run_name: str) -> bool:
        data = json.loads(self.path.read_text(encoding="utf-8"))
        return any(row.get("run_name") == run_name for row in data.get("attempts", []))

    def open_reserved_microusd(self) -> int:
        data = json.loads(self.path.read_text(encoding="utf-8"))
        return sum(BudgetLedger._attempt_held_microusd(row) for row in data.get("attempts", []))

    def reserve(
        self,
        *,
        run_name: str,
        provider: str,
        model: str,
        est_microusd: int | None,
        reservation_is_bound: bool = True,
    ) -> int:
        data = json.loads(self.path.read_text(encoding="utf-8"))
        if est_microusd is None:
            if not self.allow_unreported_providers:
                raise RuntimeError(f"UNREPORTED_PROVIDER_RATE_REFUSED for {run_name} ({provider}/{model})")
            reserved_amt = 0
            is_bound = False
        else:
            reserved_amt = int(est_microusd)
            spec = PROVIDERS.get(provider)
            is_bound = bool(reservation_is_bound) and (spec.billable_work_bounded if spec is not None else False)

        open_reserved = sum(BudgetLedger._attempt_held_microusd(row) for row in data.get("attempts", []))
        spent = int(data.get("spent_microusd", 0))
        cap = int(data.get("cap_microusd", self.cap_microusd))
        if data.get("cap_exceeded_after_settlement") or spent >= cap or (spent + open_reserved + reserved_amt > cap):
            raise RuntimeError(
                f"Budget cap exceeded for {run_name}: spent={spent}, open_reserved={open_reserved}, est={reserved_amt}, cap={cap}"
            )
        attempt_id = len(data["attempts"]) + 1
        data["attempts"].append(
            {
                "attempt_id": attempt_id,
                "run_name": run_name,
                "provider": provider,
                "model": model,
                "state": "RESERVED",
                "reservation_kind": "RESERVED_BOUND" if is_bound else "ESTIMATE_ONLY",
                "reserved_microusd": reserved_amt,
                "partial_settled_microusd": 0,
                "unresolved_liability_microusd": 0,
                "actual_microusd": None,
                "settlement_complete": False,
                "rate_known": est_microusd is not None,
            }
        )
        if est_microusd is None:
            data["unreported_cost_attempts"] = int(data.get("unreported_cost_attempts", 0)) + 1
            data["cap_mode"] = "ESTIMATE_THRESHOLD_WITH_UNREPORTED_PROVIDERS"
        elif not is_bound:
            data["estimate_only_attempts"] = int(data.get("estimate_only_attempts", 0)) + 1
            if data.get("cap_mode") == "PRICED_PROVIDERS_RESERVED_BOUND":
                data["cap_mode"] = "ESTIMATE_THRESHOLD_WITH_UNBOUNDED_BILLABLE_WORK"
        self.path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
        return attempt_id

    def settle(
        self,
        attempt_id: int,
        *,
        state: str,
        actual_microusd: int | None,
        cost_source: str,
        settlement_complete: bool | None = None,
    ) -> None:
        data = json.loads(self.path.read_text(encoding="utf-8"))
        row = data["attempts"][attempt_id - 1]
        if row.get("settlement_complete") is True:
            raise RuntimeError(f"Attempt {attempt_id} already settled completely")
        is_complete = (
            type(actual_microusd) is int and cost_source not in PARTIAL_COST_SOURCES
            if settlement_complete is None
            else bool(settlement_complete)
        )
        if is_complete and type(actual_microusd) is not int:
            raise ValueError(f"Complete settlement requires integer actual_microusd, got {actual_microusd!r}")

        prev_partial = int(row.get("partial_settled_microusd", 0))
        reserved_amt = int(row.get("reserved_microusd", 0))
        row["state"] = state
        row["actual_microusd"] = actual_microusd
        row["cost_source"] = cost_source

        if is_complete:
            delta = int(actual_microusd) - prev_partial
            data["spent_microusd"] = int(data.get("spent_microusd", 0)) + delta
            row["partial_settled_microusd"] = 0
            row["unresolved_liability_microusd"] = 0
            row["settlement_complete"] = True
            row["settlement_exceeded_reservation"] = int(actual_microusd) > reserved_amt
        else:
            if type(actual_microusd) is int:
                delta = int(actual_microusd) - prev_partial
                data["spent_microusd"] = int(data.get("spent_microusd", 0)) + delta
                row["partial_settled_microusd"] = int(actual_microusd)
                partial_amt = int(actual_microusd)
            else:
                partial_amt = prev_partial
            row["settlement_complete"] = False
            row["settlement_exceeded_reservation"] = partial_amt > reserved_amt
            if row.get("rate_known", True):
                row["unresolved_liability_microusd"] = max(0, reserved_amt - partial_amt)
                if not row.get("unresolved_counted"):
                    data["unresolved_cost_attempts"] = int(data.get("unresolved_cost_attempts", 0)) + 1
                    row["unresolved_counted"] = True
            else:
                row["unresolved_liability_microusd"] = 0
        data["cap_exceeded_after_settlement"] = int(data.get("spent_microusd", 0)) > int(data.get("cap_microusd", self.cap_microusd))
        self.path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def _dump(obj: Any) -> Any:
    if obj is None:
        return None
    if hasattr(obj, "model_dump"):
        return obj.model_dump()
    if isinstance(obj, (dict, list, str, int, bool)):
        return obj
    return str(obj)


def call_provider(
    *,
    provider: str,
    model: str,
    system_prompt: str,
    user_prompt: str,
    schema_cfg: dict[str, Any],
    effort: str = "high",
    temperature: str = "0",
    max_output_tokens: int = 4096,
    timeout_s: float = 900.0,
    api_mode_override: str | None = None,
    logit_bias: dict[str, int] | None = None,
    vector_store_ids: list[str] | None = None,
) -> dict[str, Any]:
    """Execute one standalone provider request with max_retries=0 and return raw text + metadata."""
    spec = PROVIDERS[provider]
    mode = api_mode_override or spec.api_mode
    key = resolve_secret_in_memory(provider)
    client = OpenAI(base_url=spec.base_url, api_key=key, timeout=timeout_s, max_retries=0)

    started = time.perf_counter()
    try:
        if mode == "responses":
            kwargs: dict[str, Any] = {
                "model": model,
                "input": [
                    {"role": "system", "content": system_prompt},
                    {"role": "user", "content": user_prompt},
                ],
                "text": {
                    "format": {
                        "type": "json_schema",
                        "name": schema_cfg["name"],
                        "schema": schema_cfg["schema"],
                        "strict": bool(schema_cfg.get("strict", True)),
                    }
                },
                "max_output_tokens": max_output_tokens,
            }
            if effort and effort != "none":
                kwargs["reasoning"] = {"effort": effort}
            if vector_store_ids and provider == "openai":
                kwargs["tools"] = [
                    {
                        "type": "file_search",
                        "vector_store_ids": vector_store_ids,
                        "max_num_results": 8,
                    }
                ]
                kwargs["include"] = ["file_search_call.results"]
            try:
                resp = client.responses.create(**kwargs)
            except BadRequestError:
                if vector_store_ids and "text" in kwargs:
                    # Fallback if file_search + strict json_schema triggers 400: pass schema in instructions
                    kwargs.pop("text", None)
                    kwargs["input"][0]["content"] = (
                        system_prompt
                        + "\n\nReturn ONLY a single valid JSON object matching this exact JSON Schema:\n"
                        + json.dumps(schema_cfg["schema"], indent=2)
                    )
                    resp = client.responses.create(**kwargs)
                else:
                    raise
            elapsed_ms = int((time.perf_counter() - started) * 1000)
            raw_text = getattr(resp, "output_text", "") or ""
            usage = _dump(getattr(resp, "usage", None))
            file_search_citations: list[dict[str, Any]] = []
            for item in getattr(resp, "output", []) or []:
                item_d = _dump(item)
                if isinstance(item_d, dict) and item_d.get("type") == "file_search_call":
                    hits = []
                    for r in item_d.get("results") or []:
                        if isinstance(r, dict):
                            hits.append(
                                {
                                    "file_id": r.get("file_id"),
                                    "filename": r.get("filename"),
                                    "score": r.get("score"),
                                }
                            )
                    file_search_citations.append(
                        {
                            "id": item_d.get("id"),
                            "status": item_d.get("status"),
                            "queries": item_d.get("queries"),
                            "results": hits,
                        }
                    )
            return {
                "status": getattr(resp, "status", "unknown"),
                "http_error": None,
                "response_id": getattr(resp, "id", None),
                "model_returned": getattr(resp, "model", model),
                "elapsed_ms": elapsed_ms,
                "usage": usage,
                "raw_text": raw_text,
                "file_search_citations": file_search_citations,
            }

        # Chat Completions path (used by NVIDIA, Groq, Cerebras, and Seam 2 logit_bias)
        schema_note = (
            "\n\nReturn ONLY a single valid JSON object matching this exact JSON Schema (no markdown text outside JSON):\n"
            + json.dumps(schema_cfg["schema"], indent=2)
        )
        chat_kwargs: dict[str, Any] = {
            "model": model,
            "messages": [
                {"role": "system", "content": system_prompt + schema_note},
                {"role": "user", "content": user_prompt},
            ],
            "max_tokens": max_output_tokens,
        }
        if temperature == "0":
            chat_kwargs["temperature"] = 0
        # OpenAI strict json_schema works cleanly on gpt-4o-mini chat completions!
        if provider == "openai":
            chat_kwargs["response_format"] = {
                "type": "json_schema",
                "json_schema": {
                    "name": schema_cfg["name"],
                    "schema": schema_cfg["schema"],
                    "strict": True,
                },
            }
        elif provider in ("nvidia", "groq"):
            chat_kwargs["response_format"] = {"type": "json_object"}
        if logit_bias:
            chat_kwargs["logit_bias"] = logit_bias
        comp = client.chat.completions.create(**chat_kwargs)
        elapsed_ms = int((time.perf_counter() - started) * 1000)
        raw_text = (comp.choices[0].message.content or "") if comp.choices else ""
        usage = _dump(getattr(comp, "usage", None))
        return {
            "status": comp.choices[0].finish_reason if comp.choices else "empty",
            "http_error": None,
            "response_id": getattr(comp, "id", None),
            "model_returned": getattr(comp, "model", model),
            "elapsed_ms": elapsed_ms,
            "usage": usage,
            "raw_text": raw_text,
        }
    except (APITimeoutError, RateLimitError, BadRequestError) as exc:
        elapsed_ms = int((time.perf_counter() - started) * 1000)
        return {
            "status": f"ERROR_{type(exc).__name__}",
            "http_error": str(exc)[:400],
            "response_id": None,
            "model_returned": None,
            "elapsed_ms": elapsed_ms,
            "usage": None,
            "raw_text": "",
        }
    except Exception as exc:
        elapsed_ms = int((time.perf_counter() - started) * 1000)
        return {
            "status": f"ERROR_{type(exc).__name__}",
            "http_error": str(exc)[:400],
            "response_id": None,
            "model_returned": None,
            "elapsed_ms": elapsed_ms,
            "usage": None,
            "raw_text": "",
        }

