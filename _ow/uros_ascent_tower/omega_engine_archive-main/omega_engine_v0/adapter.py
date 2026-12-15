"""
--- yaml
title: adapter
file_name: adapter.py
file_location: ~/anomalon/anomalon_kernel/engines/inference/
status: Mature
invariance_level: Tier 4
logic_system: Functor / Lambda Calculus
substrate: Python
---
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Protocol, runtime_checkable

from anomalon_kernel.domain.invariants.cosmology import CosmicTier


@dataclass(frozen=True)
class AdapterResult:
    """Immutable result from a tier adapter invoke."""

    text: str
    model_used: str
    tokens_generated: int
    latency_ms: int
    tier: CosmicTier
    success: bool
    error: str  # non-empty when success is False


@runtime_checkable
class TierAdapter(Protocol):
    """Protocol that all tier-specific inference adapters must implement."""

    @property
    def tier(self) -> CosmicTier:
        pass

    @property
    def model_name(self) -> str:
        pass

    async def invoke(
        self,
        prompt: str,
        *,
        temperature: float | None = None,
        max_tokens: int = 2048,
        timeout_ms: int | None = None,
    ) -> AdapterResult:
        pass

    async def health_check(self) -> bool:
        pass
