"""Scripted provider and adapter for an operator-configured native relay."""
from __future__ import annotations

import json
import os
import subprocess
import time
import urllib.error
import urllib.request
from dataclasses import dataclass
from decimal import Decimal

from .ledger import canonical


@dataclass(frozen=True)
class ModelReply:
    text: str
    model: str
    input_tokens: int | None = None
    output_tokens: int | None = None
    cost_usd: str | None = None
    provider_receipt: dict | None = None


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


class OpenRouterProvider:
    """Direct OpenRouter calls using the configured task secret."""

    def __init__(self, model: str):
        self.model = model
        self.api_key = os.environ.get("OPENROUTER_API_KEY")
        if not self.api_key:
            raise RuntimeError("OPENROUTER_API_KEY is not configured")

    def complete(self, request: dict) -> ModelReply:
        body = json.dumps({"model": self.model, "messages": [
            {"role": "system", "content": request["system"]},
            {"role": "user", "content": request["prompt"]}],
            "max_tokens": request["max_output_tokens"], "usage": {"include": True},
            "provider": {"require_parameters": True},
            "response_format": {"type": "json_object"}}).encode()
        call = urllib.request.Request(
            "https://openrouter.ai/api/v1/chat/completions", data=body,
            headers={"Authorization": f"Bearer {self.api_key}", "Content-Type": "application/json"}, method="POST")
        started = time.monotonic()
        try:
            with urllib.request.urlopen(call, timeout=600) as response:
                result = json.load(response)
        except urllib.error.HTTPError as error:
            detail = error.read(300).decode("utf-8", "replace")
            raise RuntimeError(f"OpenRouter HTTP {error.code}: {detail}") from error
        except (urllib.error.URLError, TimeoutError) as error:
            raise RuntimeError(f"OpenRouter request failed: {error}") from error
        choices = result.get("choices") or []
        if not choices:
            raise ValueError("OpenRouter response has no choices")
        text = choices[0].get("message", {}).get("content")
        if not isinstance(text, str):
            raise ValueError("OpenRouter response has no text content")
        usage = result.get("usage") or {}
        cost = usage.get("cost", usage.get("total_cost"))
        return ModelReply(text, result.get("model", ""), usage.get("prompt_tokens"),
                          usage.get("completion_tokens"), str(cost) if cost is not None else None,
                          {"provider": "openrouter", "response": result,
                           "latency_s": time.monotonic() - started})
