"""
--- yaml
title: arbitrage_trigger
file_name: arbitrage_trigger.py
file_location: ~/anomalon/anomalon_kernel/application/services/marketing/arbitrage_trigger.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Arbitrage Trigger Engine -- The Arbitrageur.

Calculates the ArbitrageIndex for each SignifierVector by measuring the
gap between social hype (demand) and the Event Spine's verified data
(supply).  When the gap exceeds the deployment threshold, this engine
fires the "3 a.m. wake-up" -- a signal to the MarketingLoop that a
monetisable gap has been found.

ArbitrageIndex = demand_score * (1 - supply_coverage) * velocity_boost

Where:
    demand_score:    From the TrendScanner's SignifierVector.
    supply_coverage: Fraction of existing verified content for this topic
                     (queried from the Crystallizer + Event Spine).
    velocity_boost:  1.0 + clamp(velocity, 0, 1) -- accelerating trends
                     get a multiplier up to 2x.

Sprint 133 -- Agent 2: The Arbitrageur.
"""

from __future__ import annotations

import logging
import time
from dataclasses import dataclass
from datetime import datetime, timezone
from typing import Any

from anomalon_kernel.application.ports.engine_port import Engine, EngineInput, EngineOutput

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ArbitrageIndex:
    """Scored arbitrage opportunity for a single Signifier.

    Attributes:
        keyword: The trending term.
        category: Topical bucket.
        demand_score: Raw demand from Signifier Space [0, 1].
        supply_coverage: Fraction of topic covered by verified content [0, 1].
        velocity_boost: Multiplier from trend acceleration [1.0, 2.0].
        index: Final ArbitrageIndex score.
        eff_projected: Projected EFF if we produce content (Y_projected / C_life).
        armed: True if index >= deployment threshold.
        content_hash: SHA-256 of the keyword for dedup.
        scored_at: ISO timestamp of scoring.
    """

    keyword: str
    category: str
    demand_score: float
    supply_coverage: float
    velocity_boost: float
    index: float
    eff_projected: float
    armed: bool
    content_hash: str
    scored_at: str


# ---------------------------------------------------------------------------
# Engine configuration
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ArbitrageTriggerConfig:
    """Immutable configuration for the Arbitrage Trigger."""

    # Deployment threshold: ArbitrageIndex must exceed this to arm
    arm_threshold: float = 0.5

    # EFF threshold: projected EFF must exceed this for the trigger to fire
    eff_threshold: float = 2.0

    # Cost model (tokens per content atom, rough estimates)
    avg_token_cost_per_atom: int = 8_000

    # Revenue model (USD per 1k impressions, conservative estimate)
    cpm_estimate_usd: float = 5.0

    # Estimated impressions per trending topic (1k baseline)
    base_impressions_per_trend: int = 10_000

    # Supply query: how many crystallized patterns count as "covered"
    supply_coverage_threshold: int = 3

    # Maximum opportunities to report per scan
    max_opportunities: int = 20


# ---------------------------------------------------------------------------
# Supply coverage estimator
# ---------------------------------------------------------------------------


def estimate_supply_coverage(
    keyword: str,
    category: str,
    crystallized_patterns: list[dict[str, Any]],
    event_spine_hits: int = 0,
) -> float:
    """Estimate what fraction of a topic is already covered.

    Uses:
    1. Crystallized patterns from the Crystallizer (verified, repeated solutions).
    2. Event Spine hit count (how many times this topic has been processed).

    Returns:
        Float in [0.0, 1.0]. 0.0 = zero coverage, 1.0 = fully saturated.
    """
    keyword_lower = keyword.lower()

    # Count crystallized patterns that match this keyword/category
    matching_patterns = 0
    for pattern in crystallized_patterns:
        resolution = pattern.get("resolution_text", "").lower()
        if keyword_lower in resolution or category.lower() in resolution:
            matching_patterns += 1

    # Normalise: 5+ matching patterns = fully covered
    pattern_coverage = min(1.0, matching_patterns / 5.0)

    # Event Spine coverage: 10+ hits on this topic = diminishing returns
    spine_coverage = min(1.0, event_spine_hits / 10.0)

    # Weighted average: crystallized patterns are stronger signal
    return 0.7 * pattern_coverage + 0.3 * spine_coverage


# ---------------------------------------------------------------------------
# Engine implementation
# ---------------------------------------------------------------------------


class ArbitrageTriggerEngine(Engine):
    """Scores SignifierVectors and fires arbitrage triggers.

    Input content format:
        {
            "signifiers": [<SignifierVector dicts from TrendScanner>],
            "crystallized_patterns": [<PatternMatch dicts from Crystallizer>],
            "event_spine_counts": {"content_hash": int, ...}  # optional
        }

    Output result format:
        {
            "opportunities": [<ArbitrageIndex as dict>, ...],
            "armed_count": int,
            "total_scored": int,
        }
    """

    name = "arbitrage_trigger"

    def __init__(
        self,
        config: ArbitrageTriggerConfig | None = None,
        **kwargs: Any,
    ) -> None:
        super().__init__(**kwargs)
        self.config = config or ArbitrageTriggerConfig()

    def _calculate_eff_projected(self, demand_score: float, velocity: float) -> float:
        """Project EFF = Y_projected / C_life.

        Y_projected = estimated impressions * CPM * demand_score * velocity_boost
        C_life = token cost estimate

        This is a rough heuristic. The Cartographer would refine in production.
        """
        velocity_boost = 1.0 + max(0.0, min(1.0, velocity))
        impressions = self.config.service_base_impressions_per_trend * demand_score * velocity_boost
        y_projected = (impressions / 1000.0) * self.config.cpm_estimate_usd
        c_life = (self.config.avg_token_cost_per_atom / 1000.0) * 0.015  # ~$0.015/1k tokens
        if c_life <= 0:
            return 0.0
        return y_projected / c_life

    async def process(self, input: EngineInput) -> EngineOutput:
        """Score signifiers and identify arbitrage opportunities."""
        t0 = time.perf_counter()

        content = input.content
        if not isinstance(content, dict):
            return EngineOutput.failure(input.request_id, "content must be a dict")

        signifiers: list[dict[str, Any]] = content.get("signifiers", [])
        if not signifiers:
            return EngineOutput.failure(input.request_id, "no signifiers provided")

        crystallized: list[dict[str, Any]] = content.get("crystallized_patterns", [])
        spine_counts: dict[str, int] = content.get("event_spine_counts", {})

        opportunities: list[dict[str, Any]] = []

        for sig in signifiers:
            keyword = sig.get("keyword", "")
            category = sig.get("category", "general")
            demand = float(sig.get("demand_score", 0.0))
            velocity = float(sig.get("velocity", 0.0))
            content_hash = sig.get("content_hash", "")

            # Estimate supply coverage
            spine_hits = spine_counts.get(content_hash, 0)
            supply = estimate_supply_coverage(
                keyword=keyword,
                category=category,
                crystallized_patterns=crystallized,
                event_spine_hits=spine_hits,
            )

            # Calculate ArbitrageIndex
            velocity_boost = 1.0 + max(0.0, min(1.0, velocity))
            index = demand * (1.0 - supply) * velocity_boost

            # Project EFF
            eff_projected = self._calculate_eff_projected(demand, velocity)

            # Arm if both thresholds met
            armed = index >= self.config.arm_threshold and eff_projected >= self.config.eff_threshold

            opp = ArbitrageIndex(
                keyword=keyword,
                category=category,
                demand_score=demand,
                supply_coverage=supply,
                velocity_boost=velocity_boost,
                index=round(index, 4),
                eff_projected=round(eff_projected, 2),
                armed=armed,
                content_hash=content_hash,
                scored_at=datetime.now(timezone.utc).isoformat(),
            )

            opportunities.append(
                {
                    "keyword": opp.keyword,
                    "category": opp.category,
                    "demand_score": opp.demand_score,
                    "supply_coverage": round(opp.supply_coverage, 4),
                    "velocity_boost": round(opp.velocity_boost, 4),
                    "index": opp.index,
                    "eff_projected": opp.eff_projected,
                    "armed": opp.armed,
                    "content_hash": opp.content_hash,
                    "scored_at": opp.scored_at,
                }
            )

        # Sort by index descending
        opportunities.sort(key=lambda o: -o["index"])
        opportunities = opportunities[: self.config.max_opportunities]

        armed_count = sum(1 for o in opportunities if o["armed"])
        latency_ms = (time.perf_counter() - t0) * 1000

        if armed_count > 0:
            logger.info(
                "ARBITRAGE ARMED: %d/%d opportunities exceed threshold (index>=%.2f, EFF>=%.1f)",
                armed_count,
                len(opportunities),
                self.config.arm_threshold,
                self.config.eff_threshold,
            )

        return EngineOutput(
            request_id=input.request_id,
            result={
                "opportunities": opportunities,
                "armed_count": armed_count,
                "total_scored": len(opportunities),
            },
            metadata={
                "engine": self.name,
                "latency_ms": round(latency_ms, 2),
                "arm_threshold": self.config.arm_threshold,
                "eff_threshold": self.config.eff_threshold,
            },
            success=True,
        )
