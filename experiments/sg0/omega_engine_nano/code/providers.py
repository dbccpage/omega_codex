"""Scripted provider and adapter for an operator-configured native relay."""
from __future__ import annotations

import json
import os
import subprocess
import time
import urllib.error
import urllib.request
from dataclasses import dataclass
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, InvalidOperation

from .ledger import canonical


@dataclass(frozen=True)
class ModelReply:
    text: str
    model: str
    input_tokens: int | None = None
    output_tokens: int | None = None
    cost_usd: str | None = None
    provider_receipt: dict | None = None

    @property
    def finish_reason(self) -> str | None:
        response = (self.provider_receipt or {}).get("response") or {}
        choices = response.get("choices") or []
        return choices[0].get("finish_reason") if choices else None


class ProviderFailure(RuntimeError):
    """A dispatch failed after a reservation, with safe transport metadata."""

    def __init__(self, receipt: dict):
        super().__init__("provider did not return a usable completion")
        self.receipt = receipt


class ScriptedProvider:
    model = "nano/offline-fixture"

    def complete(self, request: dict) -> ModelReply:
        reply = {
            "kind": "counterexample",
            "statement": "A report merges two states with different readouts.",
            "evidence": "The scripted fixture uses two states with the same report.",
            "assumptions": ["The supplied table is the comparison domain."],
            "next_attack": "Try a repair that preserves the protected readout.",
            "check": {"kind": "factorization", "payload": {
                "reports": {"a": "r", "b": "r"},
                "readouts": {"a": "0", "b": "1"},
            }},
        }
        basin = json.loads(request["prompt"])["basin"]
        if basin == "antibody":
            before, mapping = {"a": "0"}, {"a": "b"}
            reply.update(statement="The protected readout is lost on the trigger and preserved on the control.",
                         check={"kind": "antibody", "payload": {
                             "trigger": {"before": before, "mapping": mapping, "after": {"b": "1"}},
                             "control": {"before": before, "mapping": mapping, "after": {"b": "0"}},
                         }})
        elif basin == "operad":
            reply.update(kind="conjecture", statement="Both steps and their composite preserve the readout.",
                         check={"kind": "compose", "payload": {
                             "before": {"a": "0"}, "middle": {"b": "0"}, "after": {"c": "0"},
                             "first": {"a": "b"}, "second": {"b": "c"},
                         }})
        return ModelReply(canonical(reply), self.model, 0, 0, "0")


class RelayProvider:
    """Delegate one bounded request to the configured relay, with no shell or retries."""

    def __init__(self, executable: str, model: str, timeout: float = 90):
        self.executable = executable
        self.model = model
        self.timeout = timeout

    def complete(self, request: dict) -> ModelReply:
        result = subprocess.run(
            [self.executable], input=canonical(request), text=True, capture_output=True,
            timeout=self.timeout, check=True,
        )
        reply = json.loads(result.stdout, parse_float=Decimal)
        if not isinstance(reply, dict) or not isinstance(reply.get("text"), str):
            raise ValueError("relay response requires text")
        if not isinstance(reply.get("model"), str):
            raise ValueError("relay response requires the effective model")
        cost = reply.get("cost_usd")
        if isinstance(cost, Decimal):
            cost = format(cost, "f")
        for field in ("input_tokens", "output_tokens"):
            value = reply.get(field)
            if value is not None and (type(value) is not int or value < 0):
                raise ValueError(f"invalid relay {field}")
        return ModelReply(
            reply["text"], reply["model"], reply.get("input_tokens"),
            reply.get("output_tokens"), str(cost) if cost is not None else None,
            {"provider": "relay", "response": reply},
        )


@dataclass(frozen=True)
class OpenRouterEndpoint:
    tag: str
    context: int
    max_output: int
    prompt: Decimal
    completion: Decimal
    max_prompt: int | None = None


def openrouter_endpoints(model: str) -> tuple[OpenRouterEndpoint, ...]:
    """Read advertised text limits and worst published tariff for one exact model."""
    query = f"https://openrouter.ai/api/v1/models/{model}/endpoints"
    with urllib.request.urlopen(query, timeout=20) as response:
        data = json.load(response)["data"]
    if data.get("id") != model:
        raise ValueError(f"OpenRouter returned endpoint metadata for a different model than {model}")
    endpoints = []
    accepted_billing = {"prompt", "completion", "input_cache_read", "discount", "overrides"}
    for item in data["endpoints"]:
        price = item.get("pricing") or {}
        tag = item.get("tag")
        context = item.get("context_length")
        max_output = item.get("max_completion_tokens")
        max_prompt = item.get("max_prompt_tokens")
        if not isinstance(tag, str) or type(context) is not int or type(max_output) is not int:
            continue
        if not {"max_tokens", "response_format", "reasoning"} <= set(item.get("supported_parameters") or []):
            continue
        if set(price) - accepted_billing:
            continue
        overrides = price.get("overrides") or []
        try:
            prompt = max(Decimal(tier.get("prompt", price["prompt"])) for tier in [price, *overrides])
            completion = max(Decimal(tier.get("completion", price["completion"])) for tier in [price, *overrides])
            cache_read = max(Decimal(tier.get("input_cache_read", "0")) for tier in [price, *overrides])
        except (KeyError, TypeError, InvalidOperation):
            continue
        if all(value.is_finite() for value in (prompt, completion, cache_read)) and prompt > 0 and completion > 0:
            endpoints.append(OpenRouterEndpoint(
                tag, context, max_output, max(prompt, cache_read), completion,
                max_prompt if type(max_prompt) is int and max_prompt > 0 else None,
            ))
    if not endpoints:
        raise ValueError(f"OpenRouter supplies no compatible priced endpoint for {model}")
    return tuple(endpoints)


class OpenRouterProvider:
    """Direct OpenRouter adapter, with optional pre-dispatch price ceilings."""

    def __init__(
        self, model: str, *, api_key: str | None = None, timeout: float = 600,
        rates: tuple[str, str] | None = None, canonical_id: str | None = None,
        reasoning_effort: str = "high", endpoints: tuple[OpenRouterEndpoint, ...] = (),
    ):
        self.model = model
        self.api_key = api_key or os.environ.get("OPENROUTER_API_KEY")
        if not self.api_key:
            raise RuntimeError("OPENROUTER_API_KEY is not configured")
        self.timeout = timeout
        self.reasoning_effort = reasoning_effort
        self.endpoints = endpoints
        self.served_ids = [model, canonical_id] if canonical_id and canonical_id != model else [model]
        self.rates = tuple(map(Decimal, rates)) if rates is not None else None
        if self.rates is not None and not all(rate.is_finite() and rate > 0 for rate in self.rates):
            raise ValueError("price ceilings must be positive and finite")

    def prepare(self, request: dict, *, available_usd: Decimal | None = None) -> dict | None:
        if self.rates is None and not self.endpoints:
            return None
        # Budget text at a token per UTF-8 byte plus chat-template overhead.
        input_bound = sum(len(request[key].encode("utf-8")) for key in ("system", "prompt")) + 1024
        limit = request["max_output_tokens"]
        if self.endpoints:
            if available_usd is None:
                raise ValueError("maximum completion requires call and walk spend limits")
            candidates = []
            for endpoint in self.endpoints:
                if endpoint.max_prompt is not None and input_bound > endpoint.max_prompt:
                    continue
                remaining = available_usd - input_bound * endpoint.prompt
                affordable = int((remaining / endpoint.completion).to_integral_value(rounding=ROUND_FLOOR))
                tokens = min(limit, endpoint.max_output, endpoint.context - input_bound, affordable)
                if tokens > 0:
                    cost = input_bound * endpoint.prompt + tokens * endpoint.completion
                    candidates.append((-tokens, cost, endpoint.tag, endpoint))
            if not candidates:
                raise ValueError("remaining walk budget cannot cover the next priced request")
            negative_tokens, cost, tag, endpoint = min(candidates, key=lambda entry: entry[:3])
            return self._quote(input_bound, -negative_tokens, cost, endpoint.prompt, endpoint.completion, tag)
        prompt_rate, completion_rate = (rate / 1_000_000 for rate in self.rates)
        cost = input_bound * prompt_rate + limit * completion_rate
        return self._quote(input_bound, limit, cost, prompt_rate, completion_rate, None)

    def _quote(
        self, input_bound: int, output: int, cost: Decimal, prompt: Decimal, completion: Decimal, tag: str | None,
    ) -> dict:
        return {
            "max_input_tokens": input_bound, "max_output_tokens": output,
            "served_model_ids": self.served_ids, "endpoint": tag,
            "reasoning": {"effort": self.reasoning_effort, "exclude": True},
            "cost_usd": format(cost.quantize(Decimal("0.000000000001"), rounding=ROUND_CEILING), "f"),
            "max_price": {
                "prompt": str(prompt * 1_000_000), "completion": str(completion * 1_000_000), "request": "0",
            },
        }

    def complete(self, request: dict) -> ModelReply:
        routing = {"require_parameters": True}
        parameters = {}
        if self.rates is not None or self.endpoints:
            quote = request.get("budget_quote")
            if quote is None or quote != self.prepare(request, available_usd=Decimal(quote["cost_usd"])):
                raise ValueError("bounded OpenRouter request requires its reserved price quote")
            routing.update(
                allow_fallbacks=False,
                max_price={key: float(value) for key, value in quote["max_price"].items()},
            )
            if quote["endpoint"]:
                routing["only"] = [quote["endpoint"]]
            else:
                routing["sort"] = "latency"
            parameters.update(transforms=[], reasoning=quote["reasoning"])
        body = json.dumps({
            "model": self.model, "messages": [
                {"role": "system", "content": request["system"]},
                {"role": "user", "content": request["prompt"]},
            ],
            "max_tokens": request["max_output_tokens"], "usage": {"include": True},
            "provider": routing, "response_format": {"type": "json_object"}, **parameters,
        }).encode()
        call = urllib.request.Request(
            "https://openrouter.ai/api/v1/chat/completions", data=body,
            headers={"Authorization": f"Bearer {self.api_key}", "Content-Type": "application/json"}, method="POST",
        )
        started = time.monotonic()
        try:
            with urllib.request.urlopen(call, timeout=self.timeout) as response:
                result = json.load(response)
        except urllib.error.HTTPError as error:
            error.close()
            raise ProviderFailure({
                "provider": "openrouter", "http_status": error.code, "latency_s": time.monotonic() - started,
            }) from None
        except (urllib.error.URLError, TimeoutError, ValueError, OSError) as error:
            raise ProviderFailure({
                "provider": "openrouter", "error_type": type(error).__name__, "latency_s": time.monotonic() - started,
            }) from None
        if not isinstance(result, dict):
            raise ProviderFailure({"provider": "openrouter", "error_type": "InvalidResponse"})
        choices = result.get("choices") or []
        first = choices[0] if choices else {}
        message = first.get("message") or {}
        text = message.get("content")
        usage = result.get("usage") or {}
        cost = usage.get("cost", usage.get("total_cost"))
        try:
            cost = format(Decimal(str(cost)), "f") if cost is not None else None
        except InvalidOperation:
            cost = None
        return ModelReply(
            text if isinstance(text, str) else "", result.get("model", ""),
            usage.get("prompt_tokens"), usage.get("completion_tokens"), cost,
            {"provider": "openrouter", "response": result, "latency_s": time.monotonic() - started},
        )
