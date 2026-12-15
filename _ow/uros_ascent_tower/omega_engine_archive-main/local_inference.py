"""
--- yaml
title: local_inference
file_name: local_inference.py
file_location: ~/anomalon/anomalon_kernel/application/services/local_inference.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Local Inference Engine -- Sprint 121, STORY-121-002.

Wraps the Ollama HTTP API for local model inference with retry logic and
exponential backoff.  Supports three task types:

- ``reason``:    DeepSeek-R1-8B for complex reasoning.
- ``summarize``: Qwen2.5-0.5B for lightweight summarisation.
- ``code``:      DeepSeek-Coder-6.7B for code generation.

Follows ADR-034-001 (Unified Engine Architecture).

Sprint 127 upgrades: Tier 2 handler support, OLLAMA_HOST env var override,
and convenience ``generate()`` method for direct text generation.
"""

from __future__ import annotations

import asyncio
import logging
import os
import time
from dataclasses import dataclass
from typing import Any

import httpx

from anomalon_kernel.application.services.service_lib.events.sprint_events import (
    EventType,
    InMemoryEventStore,
    SprintEvent,
)
from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LocalInferenceConfig:
    """Immutable configuration for the local inference provider."""

    ollama_base_url: str = "http://localhost:11434"
    reason_model: str = "deepseek-r1:8b"
    summarize_model: str = "qwen2.5:0.5b"
    code_model: str = "deepseek-coder:6.7b"
    default_timeout: float = 120.0
    max_retries: int = 3


@dataclass(frozen=True)
class InferenceTask:
    """Immutable description of an inference request."""

    task_type: str  # "reason", "summarize", "code"
    prompt: str
    context: dict[str, Any] | None = None
    temperature: float = 0.7
    max_tokens: int = 2048


@dataclass(frozen=True)
class InferenceResult:
    """Immutable result from a local inference call."""

    text: str
    model_used: str
    tokens_generated: int
    latency_ms: float
    success: bool
    error: str | None = None


_VALID_TASK_TYPES = frozenset({"reason", "summarize", "code"})


# ---------------------------------------------------------------------------
# Engine
# ---------------------------------------------------------------------------


class LocalInferenceEngine(Engine):
    """Local inference provider wrapping the Ollama HTTP API.

    Provides retry with exponential backoff (``2**attempt`` seconds) and
    per-request latency tracking.

    Follows ADR-034-001.
    """

    name = "local_inference"

    def __init__(
        self,
        config: LocalInferenceConfig | None = None,
        event_store: InMemoryEventStore | None = None,
        **kwargs: Any,
    ) -> None:
        super().__init__(**kwargs)
        self.config = config or LocalInferenceConfig()
        self.event_store = event_store or InMemoryEventStore()

        # Allow OLLAMA_HOST env var to override config
        resolved_url = os.environ.get("OLLAMA_HOST", self.config.ollama_base_url)
        if resolved_url != self.config.ollama_base_url:
            # Create new config with env var URL
            self.config = LocalInferenceConfig(
                ollama_base_url=resolved_url,
                reason_model=self.config.reason_model,
                summarize_model=self.config.summarize_model,
                code_model=self.config.code_model,
                default_timeout=self.config.default_timeout,
                max_retries=self.config.max_retries,
            )

    # -- helpers -------------------------------------------------------------

    def _emit(self, phase: str, event_type: EventType, **metadata: object) -> None:
        self.event_store.append(
            SprintEvent(
                event_type=event_type,
                sprint_id="local_inference",
                phase=phase,
                metadata=dict(metadata),
            )
        )

    def _model_for_task(self, task_type: str) -> str:
        return {
            "reason": self.config.reason_model,
            "summarize": self.config.summarize_model,
            "code": self.config.code_model,
        }[task_type]

    async def _call_ollama(
        self,
        model: str,
        prompt: str,
        temperature: float = 0.7,
        max_tokens: int = 2048,
    ) -> dict[str, Any]:
        """POST to Ollama ``/api/generate`` with retry + exponential backoff.

        Raises:
            RuntimeError: After all retries are exhausted.
        """
        last_error: Exception | None = None
        for attempt in range(self.config.max_retries):
            try:
                async with httpx.AsyncClient(
                    base_url=self.config.ollama_base_url,
                    timeout=self.config.default_timeout,
                ) as client:
                    resp = await client.post(
                        "/api/generate",
                        json={
                            "model": model,
                            "prompt": prompt,
                            "stream": False,
                            "options": {
                                "temperature": temperature,
                                "num_predict": max_tokens,
                            },
                        },
                    )
                    resp.raise_for_status()
                    return resp.json()
            except (httpx.ConnectError, httpx.TimeoutException, httpx.HTTPStatusError) as exc:
                last_error = exc
                if attempt < self.config.max_retries - 1:
                    await asyncio.sleep(2**attempt)

        raise RuntimeError(f"All retries exhausted after {self.config.max_retries} attempts: {last_error}")

    async def check_ollama_health(self) -> bool:
        """Check whether the Ollama server is reachable."""
        try:
            async with httpx.AsyncClient(
                base_url=self.config.ollama_base_url,
                timeout=5.0,
            ) as client:
                resp = await client.get("/api/tags")
                return resp.status_code == 200
        except (httpx.ConnectError, httpx.TimeoutException):
            return False

    # -- convenience ---------------------------------------------------------

    async def generate(
        self,
        prompt: str,
        system_prompt: str | None = None,
        *,
        model: str | None = None,
        temperature: float = 0.7,
        max_tokens: int = 2048,
    ) -> str:
        """Convenience method for direct text generation.

        Wraps _call_ollama for simpler usage outside the Engine pipeline.

        Args:
            prompt: The user prompt.
            system_prompt: Optional system prompt prepended to the request.
            model: Model name override. Defaults to reason_model.
            temperature: Sampling temperature.
            max_tokens: Maximum tokens to generate.

        Returns:
            Generated text string.

        Raises:
            RuntimeError: If all retries are exhausted.
        """
        model = model or self.config.reason_model
        full_prompt = f"{system_prompt}\n\n{prompt}" if system_prompt else prompt
        data = await self._call_ollama(model, full_prompt, temperature, max_tokens)
        return data.get("response", "")

    # -- Engine interface ----------------------------------------------------

    async def process(self, input: EngineInput) -> EngineOutput:
        """Run a local inference task.

        ``input.content`` must be a dict with keys:
        - ``task_type`` (str): One of ``"reason"``, ``"summarize"``, ``"code"``.
        - ``prompt`` (str): The prompt text.
        - ``temperature`` (float, optional): Sampling temperature.
        - ``max_tokens`` (int, optional): Maximum tokens to generate.
        """
        self._emit("process", EventType.PHASE_START)

        content = input.content
        if not isinstance(content, dict):
            return EngineOutput.failure(input.request_id, "content must be a dict")

        task_type = content.get("task_type")
        prompt = content.get("prompt", "")

        if not task_type:
            return EngineOutput.failure(input.request_id, "task_type is required")

        if task_type not in _VALID_TASK_TYPES:
            return EngineOutput.failure(
                input.request_id,
                f"invalid task_type '{task_type}'; expected one of {sorted(_VALID_TASK_TYPES)}",
            )

        if not prompt:
            return EngineOutput.failure(input.request_id, "prompt must be non-empty")

        model = self._model_for_task(task_type)
        temperature = content.get("temperature", 0.7)
        max_tokens = content.get("max_tokens", 2048)

        t0 = time.perf_counter()
        try:
            data = await self._call_ollama(model, prompt, temperature, max_tokens)
        except RuntimeError as exc:
            latency_ms = (time.perf_counter() - t0) * 1000
            self._emit("process", EventType.GATE_FAILED, error=str(exc))
            return EngineOutput(
                request_id=input.request_id,
                result={
                    "text": "",
                    "model_used": model,
                    "tokens_generated": 0,
                    "latency_ms": latency_ms,
                    "success": False,
                    "error": f"retries exhausted: {exc}",
                },
                success=False,
                error=f"retries exhausted: {exc}",
            )

        latency_ms = (time.perf_counter() - t0) * 1000
        text = data.get("response", "")
        tokens = data.get("eval_count", 0)

        result = {
            "text": text,
            "model_used": model,
            "tokens_generated": tokens,
            "latency_ms": latency_ms,
            "success": True,
            "error": None,
        }

        self._emit("process", EventType.PHASE_COMPLETE, model=model, tokens=tokens)

        return EngineOutput(
            request_id=input.request_id,
            result=result,
            success=True,
            metadata={"engine": self.name},
        )
