"""
--- yaml
title: retinue_model_router
file_name: model_router.py
file_location: ~/anomalon/anomalon_kernel/application/services/retinue/model_router.py
status: Goo
invariance_level: Tier 5
logic_system: Functor / Lambda Calculus
substrate: Python
---

MODEL ROUTER: MULTI-BACKEND LLM DISPATCH
==========================================

Routes each CosmicTier to its preferred backend (Ollama, Gemini,
Anthropic, OpenAI). Falls back to alternatives when a backend is
unavailable or API key is missing.

Cost per file estimated at ~$0.08-$0.12.
"""

from __future__ import annotations

import os
from typing import Any, Final

import httpx
import structlog

from anomalon_kernel.domain.invariants.cosmology import CosmicTier
from anomalon_kernel.domain.invariants.magic import calculate_magic_gap
from anomalon_kernel.domain.primitives.result import Err, Ok, Result
from anomalon_kernel.infrastructure.configuration.loader import load_omega_config

logger = structlog.get_logger(__name__)

# =============================================================================
# TIER -> BACKEND ROUTING TABLE (from omega_engine.yaml)
# =============================================================================

_omega = load_omega_config()
_tier_cfg = _omega.tier_routing


def _build_tier_map(yaml_map: dict[str, str]) -> dict[CosmicTier, str]:
    """Convert YAML tier_name -> model to CosmicTier -> model."""
    result: dict[CosmicTier, str] = {}
    for name, model in yaml_map.items():
        tier = getattr(CosmicTier, name.upper(), None)
        if tier is not None:
            result[tier] = model
    return result


def _build_cost_map(yaml_map: dict[str, float]) -> dict[CosmicTier, float]:
    """Convert YAML tier_name -> cost to CosmicTier -> cost."""
    result: dict[CosmicTier, float] = {}
    for name, cost in yaml_map.items():
        tier = getattr(CosmicTier, name.upper(), None)
        if tier is not None:
            result[tier] = cost
    return result


_TIER_PREFERRED_MODEL: Final[dict[CosmicTier, str]] = _build_tier_map(
    _tier_cfg.preferred_models
)

# KAN extension probe
_KAN_ELIGIBLE_TIERS: Final[frozenset[CosmicTier]] = frozenset({
    CosmicTier.KOROVIEV, CosmicTier.AZAZELLO, CosmicTier.MARGARITA,
})
_KAN_LOCAL_MODEL: Final[str] = _tier_cfg.kan_local_model
_KAN_MAGIC_GAP_THRESHOLD: Final[float] = _tier_cfg.kan_magic_gap_threshold

# Cost per call (USD)
TIER_COST_USD: Final[dict[CosmicTier, float]] = _build_cost_map(
    _tier_cfg.cost_per_call
)

# =============================================================================
# BACKEND ENUM
# =============================================================================


class _Backend:
    OLLAMA = "ollama"
    GEMINI = "gemini"
    ANTHROPIC = "anthropic"
    OPENAI = "openai"


# Tier -> preferred backend, fallback backend
_TIER_BACKENDS: Final[dict[CosmicTier, tuple[str, str | None]]] = {
    CosmicTier.HELLA: (_Backend.GEMINI, _Backend.OLLAMA),
    CosmicTier.BEHEMOTH: (_Backend.GEMINI, _Backend.OLLAMA),
    CosmicTier.KOROVIEV: (_Backend.GEMINI, _Backend.ANTHROPIC),
    CosmicTier.AZAZELLO: (_Backend.GEMINI, _Backend.ANTHROPIC),
    CosmicTier.WOLAND: (_Backend.GEMINI, _Backend.ANTHROPIC),
    CosmicTier.MARGARITA: (_Backend.GEMINI, None),
    CosmicTier.YESHUA: (_Backend.GEMINI, _Backend.ANTHROPIC),
    CosmicTier.THE_PIT: (_Backend.GEMINI, _Backend.ANTHROPIC),
}


class ModelRouter:
    """Dispatches LLM calls to the correct backend per CosmicTier."""

    def __init__(
        self,
        *,
        ollama_url: str = "http://localhost:11434",
        gemini_api_key: str | None = None,
        anthropic_api_key: str | None = None,
        openai_api_key: str | None = None,
        force_local: bool = False,
    ) -> None:
        self._ollama_url = ollama_url
        self._gemini_key = gemini_api_key or os.environ.get("GEMINI_API_KEY", "")
        self._anthropic_key = anthropic_api_key or os.environ.get("ANTHROPIC_API_KEY", "")
        self._openai_key = openai_api_key or os.environ.get("OPENAI_API_KEY", "")
        self._force_local = force_local or os.environ.get("ANOMALON_LOCAL_ONLY", "false").lower() == "true"
        self._http = httpx.Client(timeout=120.0)

    def close(self) -> None:
        """Close the HTTP client."""
        self._http.close()

    # -------------------------------------------------------------------------
    # PUBLIC API
    # -------------------------------------------------------------------------

    def _kan_probe_local(
        self,
        system_prompt: str,
        user_message: str,
    ) -> Result[str, str]:
        """Right Kan Extension probe: try local model, accept if Magic Gap <= threshold."""
        result = self._call_ollama(_KAN_LOCAL_MODEL, system_prompt, user_message)
        if result.is_err:
            return Err(f"kan_probe_ollama_fail: {result.unwrap_err()}")
        response_text = result.unwrap()
        metrics = calculate_magic_gap(response_text)
        if metrics.magic_gap <= _KAN_MAGIC_GAP_THRESHOLD:
            return Ok(response_text)
        return Err(f"kan_probe_exceeded: M_gap={metrics.magic_gap:.3f}")

    async def invoke(
        self,
        tier: CosmicTier,
        system_prompt: str,
        user_message: str,
        *,
        max_tokens: int = 4096,
    ) -> Result[str, str]:
        """Route to correct backend. Returns raw text response."""
        if tier == CosmicTier.GOD:
            return Ok("The silence that governs all.")
        if tier == CosmicTier.ANOMALON:
            return Ok("")  # Anomalon is local computation, not an LLM call

        # KAN EXTENSION PROBE: try local first for eligible tiers
        if tier in _KAN_ELIGIBLE_TIERS and not self._force_local:
            probe = self._kan_probe_local(system_prompt, user_message)
            if probe.is_ok:
                logger.info("kan_probe_accepted", tier=tier.name, model=_KAN_LOCAL_MODEL)
                return probe
            # Fall through to normal routing

        # FORCE LOCAL OVERRIDE
        if self._force_local:
            # Map high-tier agents to local models
            if tier in (CosmicTier.WOLAND, CosmicTier.YESHUA, CosmicTier.THE_PIT):
                # Judge/Reasoning -> Qwen (Hella)
                return self._call_ollama("qwen2.5:0.5b", system_prompt, user_message)
            if tier in (CosmicTier.AZAZELLO, CosmicTier.MARGARITA, CosmicTier.KOROVIEV):
                # Coding/Compression -> CodeGemma (Behemoth)
                return self._call_ollama("codegemma:2b", system_prompt, user_message)

        backends = _TIER_BACKENDS.get(tier)
        if not backends:
            return Err(f"No backend configured for tier {tier.name}")

        preferred, fallback = backends
        model = _TIER_PREFERRED_MODEL.get(tier, "")

        # Try preferred backend
        result = await self._call_backend(
            preferred,
            model,
            system_prompt,
            user_message,
            max_tokens,
            tier,
        )
        if result.is_ok:
            return result

        # Try fallback
        if fallback:
            logger.warning(
                "model_router_fallback",
                tier=tier.name,
                preferred=preferred,
                fallback=fallback,
                preferred_error=result.unwrap_err() if result.is_err else "",
            )
            fallback_model = self._fallback_model(fallback, tier)
            result = await self._call_backend(
                fallback,
                fallback_model,
                system_prompt,
                user_message,
                max_tokens,
                tier,
            )
            if result.is_ok:
                return result

        return Err(f"All backends failed for {tier.name}: {result.unwrap_err() if result.is_err else 'unknown'}")

    # -------------------------------------------------------------------------
    # BACKEND DISPATCH
    # -------------------------------------------------------------------------

    async def _call_backend(
        self,
        backend: str,
        model: str,
        system_prompt: str,
        user_message: str,
        max_tokens: int,
        tier: CosmicTier,
    ) -> Result[str, str]:
        """Dispatch to a specific backend."""
        if backend == _Backend.OLLAMA:
            return self._call_ollama(model, system_prompt, user_message)
        if backend == _Backend.GEMINI:
            return self._call_gemini(model, system_prompt, user_message, max_tokens)
        if backend == _Backend.ANTHROPIC:
            return self._call_anthropic(model, system_prompt, user_message, max_tokens)
        if backend == _Backend.OPENAI:
            return self._call_openai(model, system_prompt, user_message, max_tokens)
        return Err(f"Unknown backend: {backend}")

    def _fallback_model(self, backend: str, tier: CosmicTier) -> str:
        """Get the fallback model for a backend."""
        if backend == _Backend.GEMINI:
            return "gemini-1.5-pro"
        if backend == _Backend.ANTHROPIC:
            if tier in (CosmicTier.AZAZELLO, CosmicTier.KOROVIEV):
                return "claude-3-haiku-20240307"
            return "claude-3-sonnet-20240229"
        if backend == _Backend.OPENAI:
            return "gpt-4o"
        return ""

    # -------------------------------------------------------------------------
    # OLLAMA (T1 Hella, T2 Monkey)
    # -------------------------------------------------------------------------

    def _call_ollama(
        self,
        model: str,
        system_prompt: str,
        user_message: str,
    ) -> Result[str, str]:
        """Call Ollama local inference."""
        try:
            resp = self._http.post(
                f"{self._ollama_url}/api/generate",
                json={
                    "model": model,
                    "system": system_prompt,
                    "prompt": user_message,
                    "stream": False,
                },
            )
            resp.raise_for_status()
            data = resp.json()
            return Ok(data.get("response", ""))
        except httpx.ConnectError:
            return Err(f"Ollama not reachable at {self._ollama_url}")
        except (httpx.HTTPStatusError, httpx.TimeoutException, KeyError, ValueError) as e:
            return Err(f"Ollama error ({model}): {e}")

    # -------------------------------------------------------------------------
    # GEMINI (T3-T6)
    # -------------------------------------------------------------------------

    def _call_gemini(
        self,
        model: str,
        system_prompt: str,
        user_message: str,
        max_tokens: int,
    ) -> Result[str, str]:
        """Call Google Gemini API."""
        if not self._gemini_key:
            return Err("GEMINI_API_KEY not set")
        try:
            url = (
                f"https://generativelanguage.googleapis.com/v1beta/models/{model}"
                f":generateContent?key={self._gemini_key}"
            )
            payload: dict[str, Any] = {
                "contents": [{"parts": [{"text": user_message}]}],
                "systemInstruction": {"parts": [{"text": system_prompt}]},
                "generationConfig": {"maxOutputTokens": max_tokens},
            }
            resp = self._http.post(url, json=payload)
            resp.raise_for_status()
            data = resp.json()
            candidates = data.get("candidates", [])
            if not candidates:
                return Err(f"Gemini returned no candidates for {model}")
            parts = candidates[0].get("content", {}).get("parts", [])
            text = "".join(p.get("text", "") for p in parts)
            return Ok(text)
        except (httpx.HTTPStatusError, httpx.TimeoutException, httpx.ConnectError,
                KeyError, ValueError) as e:
            return Err(f"Gemini error ({model}): {e}")

    # -------------------------------------------------------------------------
    # ANTHROPIC (T0 Master, T7 Yeshua)
    # -------------------------------------------------------------------------

    def _call_anthropic(
        self,
        model: str,
        system_prompt: str,
        user_message: str,
        max_tokens: int,
    ) -> Result[str, str]:
        """Call Anthropic Messages API."""
        if not self._anthropic_key:
            return Err("ANTHROPIC_API_KEY not set")
        try:
            resp = self._http.post(
                "https://api.anthropic.com/v1/messages",
                headers={
                    "x-api-key": self._anthropic_key,
                    "anthropic-version": "2023-06-01",
                    "content-type": "application/json",
                },
                json={
                    "model": model,
                    "max_tokens": max_tokens,
                    "system": system_prompt,
                    "messages": [{"role": "user", "content": user_message}],
                },
            )
            resp.raise_for_status()
            data = resp.json()
            content_blocks = data.get("content", [])
            text = "".join(b.get("text", "") for b in content_blocks if b.get("type") == "text")
            return Ok(text)
        except (httpx.HTTPStatusError, httpx.TimeoutException, httpx.ConnectError,
                KeyError, ValueError) as e:
            return Err(f"Anthropic error ({model}): {e}")

    # -------------------------------------------------------------------------
    # OPENAI (T4 fallback)
    # -------------------------------------------------------------------------

    def _call_openai(
        self,
        model: str,
        system_prompt: str,
        user_message: str,
        max_tokens: int,
    ) -> Result[str, str]:
        """Call OpenAI Chat Completions API."""
        if not self._openai_key:
            return Err("OPENAI_API_KEY not set")
        try:
            resp = self._http.post(
                "https://api.openai.com/v1/chat/completions",
                headers={
                    "Authorization": f"Bearer {self._openai_key}",
                    "Content-Type": "application/json",
                },
                json={
                    "model": model,
                    "max_tokens": max_tokens,
                    "messages": [
                        {"role": "system", "content": system_prompt},
                        {"role": "user", "content": user_message},
                    ],
                },
            )
            resp.raise_for_status()
            data = resp.json()
            choices = data.get("choices", [])
            if not choices:
                return Err(f"OpenAI returned no choices for {model}")
            return Ok(choices[0].get("message", {}).get("content", ""))
        except (httpx.HTTPStatusError, httpx.TimeoutException, httpx.ConnectError,
                KeyError, ValueError) as e:
            return Err(f"OpenAI error ({model}): {e}")


__all__ = [
    "ModelRouter",
    "TIER_COST_USD",
]
