"""
--- yaml
title: router_micro
file_name: router_micro.py
file_location: ~/anomalon/anomalon_kernel/application/services/functions/router_micro.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Micro-model router function for task tier classification.

Calls a lightweight local Ollama model (e.g. qwen2.5:0.5b) to classify
an incoming task description into one of four tiers (0-3) and a risk
level.  Designed to fail fast -- the entire round-trip is bounded by a
configurable timeout (default 2 s).

Sprint 127 -- Agent 2: The Sensor.
Sprint 132 -- VRAM Valve: hardware-aware Tier 1.5 escalation to Claude 3.5 Haiku.
"""

from __future__ import annotations

import json
import logging
from dataclasses import dataclass
from typing import Any

import httpx

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Result type
# ---------------------------------------------------------------------------

_VALID_TIERS: frozenset[int] = frozenset({0, 1, 2, 3})
_VALID_RISKS: frozenset[str] = frozenset({"low", "high"})


@dataclass(frozen=True)
class RouterMicroResult:
    """Classification result returned by the micro-model router.

    Attributes:
        tier: 0=Deterministic, 1=Simple Extraction,
              2=Drafting/Reasoning, 3=Complex/High-Risk.
        risk: ``"low"`` or ``"high"``.
        reasoning: Brief explanation produced by the model.
    """

    tier: int
    risk: str
    reasoning: str


# ---------------------------------------------------------------------------
# Prompt template
# ---------------------------------------------------------------------------

_PROMPT_TEMPLATE = """\
Analyze this task request and classify it. Return ONLY valid JSON with no other text.

Task: {description}
{context_line}

Return JSON: {{"tier": <0|1|2|3>, "risk": "<low|high>", "reasoning": "<brief explanation>"}}

Tier definitions:
- 0: Deterministic - can be solved with regex/patterns/pure Python \
(e.g., summarize log, extract JSON, format text)
- 1: Simple extraction - straightforward LLM task \
(e.g., extract entities, classify sentiment)
- 2: Drafting/Reasoning - moderate LLM task \
(e.g., write code, analyze architecture)
- 3: Complex/High-Risk - requires advanced reasoning or has high stakes \
(e.g., security review, production deployment)\
"""


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------


async def task_router_micro(
    description: str,
    context: dict[str, Any] | None = None,
    *,
    ollama_base_url: str = "http://localhost:11434",
    model: str = "qwen2.5:0.5b",
    timeout: float = 2.0,
) -> RouterMicroResult | None:
    """Classify *description* into a tier via a lightweight Ollama model.

    Parameters
    ----------
    description:
        Free-text description of the task to classify.
    context:
        Optional dictionary of additional context passed to the model.
    ollama_base_url:
        Base URL for the Ollama HTTP API.
    model:
        Ollama model tag to use for inference.
    timeout:
        Maximum seconds to wait for the Ollama response.

    Returns
    -------
    RouterMicroResult | None
        The parsed classification, or ``None`` on *any* failure (timeout,
        connection error, malformed response, validation error).
    """
    context_line = f"Context: {json.dumps(context)}" if context else ""
    prompt = _PROMPT_TEMPLATE.format(
        description=description,
        context_line=context_line,
    )

    payload: dict[str, Any] = {
        "model": model,
        "prompt": prompt,
        "stream": False,
    }

    # -- call Ollama ---------------------------------------------------------
    try:
        async with httpx.AsyncClient(
            base_url=ollama_base_url,
            timeout=timeout,
        ) as client:
            response = await client.post("/api/generate", json=payload)
            response.raise_for_status()
            data: dict[str, Any] = response.json()
    except httpx.TimeoutException:
        logger.debug("router_micro: Ollama request timed out (%.1fs)", timeout)
        return None
    except httpx.HTTPStatusError as exc:
        logger.debug("router_micro: Ollama returned HTTP %s", exc.response.status_code)
        return None
    except httpx.ConnectError:
        logger.debug("router_micro: cannot connect to Ollama at %s", ollama_base_url)
        return None
    except httpx.HTTPError as exc:
        logger.debug("router_micro: HTTP error: %s", exc)
        return None

    # -- parse model output --------------------------------------------------
    raw_text: str = data.get("response", "")
    try:
        parsed: dict[str, Any] = json.loads(raw_text)
    except (json.JSONDecodeError, TypeError) as exc:
        logger.debug("router_micro: JSON parse failed: %s | raw=%r", exc, raw_text[:200])
        return None

    # -- validate ------------------------------------------------------------
    tier = parsed.get("tier")
    risk = parsed.get("risk")
    reasoning = parsed.get("reasoning")

    if not isinstance(tier, int) or tier not in _VALID_TIERS:
        logger.debug("router_micro: invalid tier=%r", tier)
        return None

    if not isinstance(risk, str) or risk not in _VALID_RISKS:
        logger.debug("router_micro: invalid risk=%r", risk)
        return None

    if not isinstance(reasoning, str) or not reasoning.strip():
        logger.debug("router_micro: empty or invalid reasoning=%r", reasoning)
        return None

    return RouterMicroResult(tier=tier, risk=risk, reasoning=reasoning)


# ---------------------------------------------------------------------------
# VRAM Valve: Hardware-aware Tier 1.5 escalation
# ---------------------------------------------------------------------------

# Context length threshold (tokens) above which local inference is risky
CONTEXT_LENGTH_THRESHOLD = 10_000

# VRAM utilization threshold (fraction) above which local inference is offloaded
VRAM_USAGE_THRESHOLD = 0.80


@dataclass(frozen=True)
class VramValveDecision:
    """Decision from the VRAM Valve: whether to escalate to Tier 1.5 (Haiku API).

    Attributes:
        escalate: True if the task should be routed to Claude 3.5 Haiku API.
        reason: Human-readable explanation of the escalation decision.
        context_length: Estimated context length of the task.
        vram_usage: Current VRAM utilization as a fraction (0.0-1.0), or -1 if unavailable.
        ram_usage: Current RAM utilization as a fraction (0.0-1.0).
        snapshot: The raw HardwareSnapshot, if available.
    """

    escalate: bool
    reason: str
    context_length: int
    vram_usage: float
    ram_usage: float
    snapshot: Any = None


def _estimate_context_length(description: str, context: dict[str, Any] | None) -> int:
    """Estimate token count from description + context.

    Heuristic: ~4 characters per token (conservative for English text).
    """
    total_chars = len(description)
    if context:
        total_chars += len(json.dumps(context, default=str))
    return total_chars // 4


def check_vram_valve(
    description: str,
    context: dict[str, Any] | None = None,
    *,
    context_threshold: int = CONTEXT_LENGTH_THRESHOLD,
    vram_threshold: float = VRAM_USAGE_THRESHOLD,
) -> VramValveDecision:
    """Check whether local inference resources can handle this task.

    The VRAM Valve evaluates two conditions:
    1. Estimated context_length > threshold (default 10,000 tokens)
    2. Local GPU VRAM usage > threshold (default 80%)

    If EITHER condition is met, the valve opens and recommends escalation
    to Tier 1.5 (Claude 3.5 Haiku API) instead of local Ollama inference.

    Parameters
    ----------
    description:
        Task description to route.
    context:
        Optional context dictionary.
    context_threshold:
        Maximum token count before escalation.
    vram_threshold:
        Maximum VRAM utilization (fraction) before escalation.

    Returns
    -------
    VramValveDecision
        Contains escalation recommendation and supporting metrics.
    """
    from backend.functions.system.hardware_monitor import get_hardware_snapshot

    ctx_len = _estimate_context_length(description, context)
    snapshot = get_hardware_snapshot()
    vram_usage = snapshot.gpu_memory_load if snapshot.gpu_available else -1.0
    ram_usage = snapshot.ram_load

    # Condition 1: context too large for local model
    if ctx_len > context_threshold:
        return VramValveDecision(
            escalate=True,
            reason=(
                f"Context length ({ctx_len:,} tokens) exceeds threshold "
                f"({context_threshold:,}). Escalating to Tier 1.5 (Haiku API)."
            ),
            context_length=ctx_len,
            vram_usage=vram_usage,
            ram_usage=ram_usage,
            snapshot=snapshot,
        )

    # Condition 2: GPU VRAM under pressure
    if snapshot.gpu_available and vram_usage >= vram_threshold:
        return VramValveDecision(
            escalate=True,
            reason=(
                f"GPU VRAM usage ({vram_usage:.0%}) exceeds threshold "
                f"({vram_threshold:.0%}). Escalating to Tier 1.5 (Haiku API)."
            ),
            context_length=ctx_len,
            vram_usage=vram_usage,
            ram_usage=ram_usage,
            snapshot=snapshot,
        )

    # Condition 3: general system memory pressure (fallback)
    if snapshot.under_pressure:
        return VramValveDecision(
            escalate=True,
            reason=(
                f"System under memory pressure (RAM: {ram_usage:.0%}, "
                f"GPU: {vram_usage:.0%}). Escalating to Tier 1.5 (Haiku API)."
            ),
            context_length=ctx_len,
            vram_usage=vram_usage,
            ram_usage=ram_usage,
            snapshot=snapshot,
        )

    return VramValveDecision(
        escalate=False,
        reason="Local resources sufficient. Routing to local Ollama.",
        context_length=ctx_len,
        vram_usage=vram_usage,
        ram_usage=ram_usage,
        snapshot=snapshot,
    )


async def task_router_with_valve(
    description: str,
    context: dict[str, Any] | None = None,
    *,
    anthropic_api_key: str | None = None,
    haiku_model: str = "claude-3-5-haiku-20241022",
    ollama_base_url: str = "http://localhost:11434",
    ollama_model: str = "qwen2.5:0.5b",
    timeout: float = 5.0,
) -> RouterMicroResult | None:
    """Hardware-aware task router with Tier 1.5 (Haiku) escalation.

    Checks the VRAM Valve first. If escalation is needed, routes to Claude 3.5
    Haiku via the Anthropic API. Otherwise falls through to local Ollama.

    Parameters
    ----------
    description:
        Task description to classify.
    context:
        Optional context dictionary.
    anthropic_api_key:
        Anthropic API key. If None, reads from ANTHROPIC_API_KEY env var.
    haiku_model:
        Claude model ID for Tier 1.5 escalation.
    ollama_base_url:
        Ollama base URL for local inference.
    ollama_model:
        Ollama model for local inference.
    timeout:
        Request timeout in seconds.

    Returns
    -------
    RouterMicroResult | None
        Classification result, or None on failure.
    """
    valve = check_vram_valve(description, context)
    logger.info("VRAM Valve: escalate=%s | %s", valve.escalate, valve.reason)

    if valve.escalate:
        return await _route_via_haiku(
            description,
            context,
            api_key=anthropic_api_key,
            model=haiku_model,
            timeout=timeout,
        )

    # Local path: use existing Ollama router
    return await task_router_micro(
        description,
        context,
        ollama_base_url=ollama_base_url,
        model=ollama_model,
        timeout=timeout,
    )


async def _route_via_haiku(
    description: str,
    context: dict[str, Any] | None = None,
    *,
    api_key: str | None = None,
    model: str = "claude-3-5-haiku-20241022",
    timeout: float = 5.0,
) -> RouterMicroResult | None:
    """Route a task classification request via Claude 3.5 Haiku API (Tier 1.5).

    Falls back to None on any failure (same contract as task_router_micro).
    """
    import os

    resolved_key = api_key or os.environ.get("ANTHROPIC_API_KEY")
    if not resolved_key:
        logger.warning("VRAM Valve: no ANTHROPIC_API_KEY; cannot escalate to Haiku")
        return None

    context_line = f"Context: {json.dumps(context)}" if context else ""
    prompt = _PROMPT_TEMPLATE.format(
        description=description,
        context_line=context_line,
    )

    payload = {
        "model": model,
        "max_tokens": 256,
        "messages": [{"role": "user", "content": prompt}],
    }

    try:
        async with httpx.AsyncClient(timeout=timeout) as client:
            response = await client.post(
                "https://api.anthropic.com/v1/messages",
                json=payload,
                headers={
                    "x-api-key": resolved_key,
                    "anthropic-version": "2023-06-01",
                    "content-type": "application/json",
                },
            )
            response.raise_for_status()
            data = response.json()
    except httpx.TimeoutException:
        logger.debug("VRAM Valve Haiku: request timed out (%.1fs)", timeout)
        return None
    except httpx.HTTPError as exc:
        logger.debug("VRAM Valve Haiku: HTTP error: %s", exc)
        return None

    # Parse Haiku response
    raw_text = ""
    for block in data.get("content", []):
        if block.get("type") == "text":
            raw_text = block.get("text", "")
            break

    try:
        parsed = json.loads(raw_text)
    except (json.JSONDecodeError, TypeError):
        logger.debug("VRAM Valve Haiku: JSON parse failed | raw=%r", raw_text[:200])
        return None

    tier = parsed.get("tier")
    risk = parsed.get("risk")
    reasoning = parsed.get("reasoning")

    if not isinstance(tier, int) or tier not in _VALID_TIERS:
        return None
    if not isinstance(risk, str) or risk not in _VALID_RISKS:
        return None
    if not isinstance(reasoning, str) or not reasoning.strip():
        return None

    return RouterMicroResult(tier=tier, risk=risk, reasoning=reasoning)
