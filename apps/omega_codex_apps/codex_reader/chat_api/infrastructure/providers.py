"""Provider-agnostic LLM adapters (OpenAI, OpenRouter, Anthropic, NVIDIA NIM, deterministic local index)."""

from __future__ import annotations

import json
import os
from pathlib import Path
from typing import Iterator
import urllib.error
import urllib.request

from ..domain.models import (
    ChatEventKind,
    ChatRequest,
    ChatStreamEvent,
    GroundedPacket,
    ProviderDescriptor,
)


def load_dotenv_into_map(dotenv_path: Path) -> dict[str, str]:
    """Read key=value pairs from .env without ever printing or exposing secret values."""
    env: dict[str, str] = dict(os.environ)
    if not dotenv_path.is_file():
        return env
    for raw_line in dotenv_path.read_text(encoding="utf-8", errors="replace").splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        k, v = line.split("=", 1)
        key = k.strip()
        val = v.strip().strip('"').strip("'")
        if key and key not in env:
            env[key] = val
    return env


class OpenAICompatibleProviderAdapter:
    """Streaming SSE adapter for OpenAI, OpenRouter, and NVIDIA NIM chat/completions APIs."""

    def __init__(
        self,
        provider_id: str,
        label: str,
        api_key: str,
        base_url: str,
        default_model: str,
        extra_headers: dict[str, str] | None = None,
        timeout_seconds: float = 45.0,
    ) -> None:
        self._descriptor = ProviderDescriptor(
            id=provider_id,
            label=label,
            available=bool(api_key.strip()),
            default_model=default_model,
            kind="external_llm",
        )
        self._api_key = api_key.strip()
        self._endpoint = base_url.rstrip("/") + "/chat/completions"
        self._extra_headers = extra_headers or {}
        self._timeout = timeout_seconds

    @property
    def descriptor(self) -> ProviderDescriptor:
        return self._descriptor

    def stream_answer(
        self,
        request: ChatRequest,
        packet: GroundedPacket,
        system_prompt: str,
    ) -> Iterator[ChatStreamEvent]:
        messages: list[dict[str, str]] = [{"role": "system", "content": system_prompt}]
        for turn in request.history[-8:]:
            if turn.role in ("user", "assistant") and turn.content.strip():
                messages.append({"role": turn.role, "content": turn.content})
        messages.append({"role": "user", "content": request.query})

        body = json.dumps(
            {
                "model": request.model or self._descriptor.default_model,
                "messages": messages,
                "temperature": 0.2,
                "stream": True,
            }
        ).encode("utf-8")

        headers = {
            "Authorization": f"Bearer {self._api_key}",
            "Content-Type": "application/json",
            "Accept": "text/event-stream",
            **self._extra_headers,
        }
        req = urllib.request.Request(self._endpoint, data=body, headers=headers, method="POST")

        with urllib.request.urlopen(req, timeout=self._timeout) as resp:
            for raw_line in resp:
                line = raw_line.decode("utf-8", errors="replace").strip()
                if not line or not line.startswith("data:"):
                    continue
                data_str = line[5:].strip()
                if data_str == "[DONE]":
                    break
                try:
                    chunk = json.loads(data_str)
                except json.JSONDecodeError:
                    continue
                choices = chunk.get("choices") or []
                if not choices:
                    continue
                delta = choices[0].get("delta") or {}
                reasoning = delta.get("reasoning_content") or delta.get("reasoning")
                if isinstance(reasoning, str) and reasoning:
                    yield ChatStreamEvent(
                        kind=ChatEventKind.THOUGHT,
                        payload={"text": reasoning},
                    )
                content = delta.get("content")
                if isinstance(content, str) and content:
                    yield ChatStreamEvent(
                        kind=ChatEventKind.FINAL_RESPONSE,
                        payload={"text": content},
                    )


class AnthropicProviderAdapter:
    """Streaming SSE adapter for Anthropic Messages API."""

    def __init__(
        self,
        api_key: str,
        default_model: str = "claude-sonnet-4-20250514",
        timeout_seconds: float = 45.0,
    ) -> None:
        self._descriptor = ProviderDescriptor(
            id="anthropic",
            label="Anthropic Claude",
            available=bool(api_key.strip()),
            default_model=default_model,
            kind="external_llm",
        )
        self._api_key = api_key.strip()
        self._timeout = timeout_seconds

    @property
    def descriptor(self) -> ProviderDescriptor:
        return self._descriptor

    def stream_answer(
        self,
        request: ChatRequest,
        packet: GroundedPacket,
        system_prompt: str,
    ) -> Iterator[ChatStreamEvent]:
        messages: list[dict[str, str]] = []
        for turn in request.history[-8:]:
            if turn.role in ("user", "assistant") and turn.content.strip():
                messages.append({"role": turn.role, "content": turn.content})
        messages.append({"role": "user", "content": request.query})

        body = json.dumps(
            {
                "model": request.model or self._descriptor.default_model,
                "max_tokens": 1400,
                "system": system_prompt,
                "messages": messages,
                "stream": True,
            }
        ).encode("utf-8")

        headers = {
            "x-api-key": self._api_key,
            "anthropic-version": "2023-06-01",
            "Content-Type": "application/json",
            "Accept": "text/event-stream",
        }
        req = urllib.request.Request(
            "https://api.anthropic.com/v1/messages",
            data=body,
            headers=headers,
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=self._timeout) as resp:
            for raw_line in resp:
                line = raw_line.decode("utf-8", errors="replace").strip()
                if not line or not line.startswith("data:"):
                    continue
                data_str = line[5:].strip()
                try:
                    evt = json.loads(data_str)
                except json.JSONDecodeError:
                    continue
                if evt.get("type") == "content_block_delta":
                    delta = evt.get("delta") or {}
                    dtype = delta.get("type")
                    if dtype == "thinking_delta" and delta.get("thinking"):
                        yield ChatStreamEvent(
                            kind=ChatEventKind.THOUGHT,
                            payload={"text": str(delta["thinking"])},
                        )
                    elif dtype == "text_delta" and delta.get("text"):
                        yield ChatStreamEvent(
                            kind=ChatEventKind.FINAL_RESPONSE,
                            payload={"text": str(delta["text"])},
                        )


class DeterministicSnapshotProviderAdapter:
    """Offline deterministic index responder — transparently labelled, zero LLM fabrication."""

    def __init__(self) -> None:
        self._descriptor = ProviderDescriptor(
            id="local_index",
            label="Local Snapshot Index (Deterministic)",
            available=True,
            default_model="deterministic-fts-v1",
            kind="deterministic_local",
        )

    @property
    def descriptor(self) -> ProviderDescriptor:
        return self._descriptor

    def stream_answer(
        self,
        request: ChatRequest,
        packet: GroundedPacket,
        system_prompt: str,
    ) -> Iterator[ChatStreamEvent]:
        del system_prompt
        yield ChatStreamEvent(
            kind=ChatEventKind.THOUGHT,
            payload={
                "text": "Formatting deterministic Markdown summary directly from pinned snapshot records."
            },
        )
        parts: list[str] = [
            f"### Snapshot Summary (`{packet.snapshot_revision[:12]}`)\n\n"
            f"_Mode: deterministic local snapshot index (no external LLM call)._\n\n"
        ]
        if request.history:
            parts.append(
                f"Follow-up turn #{len(request.history) // 2 + 1} for query: **{request.query}**\n\n"
            )
        if not packet.claims and not packet.atlas_excerpts:
            parts.append(
                "No direct claim cards or atlas passages matched your query in this snapshot. "
                "Try an explicit claim ID such as `DER-52`, `OWE-05`, or `OWE-203`, or browse the Open Queue."
            )
        else:
            if packet.claims:
                parts.append("| ID | Place | Status | Title |\n|---|---|---|---|\n")
                for c in packet.claims:
                    parts.append(
                        f"| `{c.id}` | `{c.place}` | `{c.status_detail}` | {c.title} |\n"
                    )
                parts.append("\n#### Recorded Statements & Terms\n\n")
                for c in packet.claims[:4]:
                    terms = ", ".join(f"`{t}`" for t in c.holds_on[:6]) or "_none listed_"
                    stmt = c.statement.replace("\n", " ")[:320]
                    parts.append(
                        f"- **`{c.id}`** (`{c.bucket}` / `{c.status_detail}`): {stmt}\n"
                        f"  - *Holds on:* {terms}\n"
                    )
            if packet.atlas_excerpts:
                parts.append("\n#### Matching Atlas Passages\n\n")
                for heading, excerpt in packet.atlas_excerpts[:3]:
                    parts.append(f"- **{heading}**: {excerpt[:240]}...\n")

        for chunk in parts:
            yield ChatStreamEvent(
                kind=ChatEventKind.FINAL_RESPONSE,
                payload={"text": chunk},
            )


def build_provider_registry(env: dict[str, str]) -> dict[str, OpenAICompatibleProviderAdapter | AnthropicProviderAdapter | DeterministicSnapshotProviderAdapter]:
    nvidia_base = env.get("NVIDIA_BASE_URL") or "https://integrate.api.nvidia.com/v1"
    nvidia_model = (
        env.get("NVIDIA_MODEL_NEMOTRON_3_5_SUPER_VL_120B_A12B")
        or env.get("NVIDIA_MODEL_KIMI_K3_1_PRO")
        or "meta/llama-3.3-70b-instruct"
    )
    return {
        "openrouter": OpenAICompatibleProviderAdapter(
            provider_id="openrouter",
            label="OpenRouter",
            api_key=env.get("OPENROUTER_API_KEY", ""),
            base_url="https://openrouter.ai/api/v1",
            default_model=env.get("CODEX_READER_OPENROUTER_MODEL", "openai/gpt-4o-mini"),
            extra_headers={"X-Title": "Omega Codex Reader"},
        ),
        "openai": OpenAICompatibleProviderAdapter(
            provider_id="openai",
            label="OpenAI",
            api_key=env.get("OPENAI_API_KEY", ""),
            base_url="https://api.openai.com/v1",
            default_model=env.get("CODEX_READER_OPENAI_MODEL", "gpt-4o-mini"),
        ),
        "anthropic": AnthropicProviderAdapter(
            api_key=env.get("ANTHROPIC_API_KEY", ""),
            default_model=env.get(
                "CODEX_READER_ANTHROPIC_MODEL", "claude-sonnet-4-20250514"
            ),
        ),
        "nvidia": OpenAICompatibleProviderAdapter(
            provider_id="nvidia",
            label="NVIDIA NIM",
            api_key=env.get("NVIDIA_API_KEY", ""),
            base_url=nvidia_base,
            default_model=nvidia_model,
        ),
        "local_index": DeterministicSnapshotProviderAdapter(),
    }
