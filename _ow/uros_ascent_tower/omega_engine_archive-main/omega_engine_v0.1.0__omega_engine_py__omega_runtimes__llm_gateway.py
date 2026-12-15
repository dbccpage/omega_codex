"""
--- yaml
title: llm_gateway
file_name: llm_gateway.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/llm_gateway.py
status: Mature
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---

LLM Gateway (Tier 5)
Provides interface to Anthropic (Sonnet/Opus) for Tiers 3-4 of the Metabolism.
"""

import logging
import os
from dataclasses import dataclass
from typing import Optional

logger = logging.getLogger("LLMGateway")

try:
    import anthropic  # type: ignore[import-not-found, import-untyped]

    _HAS_ANTHROPIC = True
except ImportError:
    _HAS_ANTHROPIC = False
    logger.info("anthropic SDK not installed. LLM Gateway will return mock responses.")


@dataclass
class LLMResponse:
    content: str
    model: str
    input_tokens: int
    output_tokens: int


class AnthropicGateway:
    """Tier 3/4 brain for the Sovereign Metabolism.

    When ANTHROPIC_API_KEY is set and the SDK is installed, calls are live.
    Otherwise falls back to clearly-labelled mock responses so the rest of
    the pipeline can still be tested end-to-end.
    """

    def __init__(self, model_name: str = "claude-sonnet-4-20250514"):
        self.api_key = os.getenv("ANTHROPIC_API_KEY")
        self.model_name = model_name
        self._client: Optional[anthropic.Anthropic] = None  # type: ignore[name-defined]

        if _HAS_ANTHROPIC and self.api_key:
            self._client = anthropic.Anthropic(api_key=self.api_key)

    @property
    def is_live(self) -> bool:
        """True when the gateway will make real API calls."""
        return self._client is not None

    def ask(self, system: str, user_prompt: str, max_tokens: int = 4096) -> LLMResponse:
        """Submit a prompt to Anthropic.

        Returns a live response when the SDK + key are available,
        otherwise a mock response tagged as such.
        """
        if not self._client:
            reason = (
                "SDK missing" if not _HAS_ANTHROPIC else "ANTHROPIC_API_KEY not set"
            )
            logger.warning(f"LLM Gateway offline ({reason}). Returning mock.")
            return LLMResponse(
                content=f"[MOCK — {reason}] Anomaly looks benign.",
                model=self.model_name,
                input_tokens=0,
                output_tokens=0,
            )

        try:
            response = self._client.messages.create(
                model=self.model_name,
                max_tokens=max_tokens,
                system=system,
                messages=[{"role": "user", "content": user_prompt}],
            )
            return LLMResponse(
                content=response.content[0].text,
                model=response.model,
                input_tokens=response.usage.input_tokens,
                output_tokens=response.usage.output_tokens,
            )
        except Exception as e:
            logger.error(f"Anthropic call failed: {e}")
            raise
