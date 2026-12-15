"""
--- yaml
title: sas_orchestrator
file_name: sas_orchestrator.py
file_location: ~/anomalon/anomalon_kernel/application/services/marketing/sas_orchestrator.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

SAS Orchestrator -- Connects the Crystallizer to the Marketing Loop.

The Semiotic Arbitrage Scanner orchestrator runs the full pipeline:

    1. TrendScanner ingests raw trends -> SignifierVectors
    2. Crystallizer provides Tier 0 "Verified Signifieds" (crystallized patterns)
    3. ArbitrageTrigger scores the gap -> ArbitrageIndex
    4. KillSwitch checks for Epistemic Drift
    5. MarketingLoop deploys if EFF > 2.0 and Flash Council approves

Crystallizer Integration:
    When a topic is crystallized in the Crystallizer (occurrence >= 5),
    it becomes a "Verified Signified" -- meaning supply exists.  This
    INCREASES the supply_coverage for that topic, REDUCING the
    ArbitrageIndex.  Only topics with LOW crystallized coverage (i.e.
    genuinely underserved gaps) will arm the trigger.

Sprint 133 -- Crystallizer-to-MarketingLoop bridge.
"""

from __future__ import annotations

import logging
import time
from dataclasses import dataclass
from typing import Any

from anomalon_kernel.application.ports.engine_port import Engine, EngineInput, EngineOutput

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class SASConfig:
    """Configuration for the SAS orchestrator."""

    # Enable/disable individual pipeline stages
    enable_kill_switch: bool = True
    enable_flash_council: bool = True


class SASOrchestrator(Engine):
    """Runs the full Semiotic Arbitrage Scanner pipeline.

    This engine chains the four SAS engines together, passing the
    Crystallizer's Tier 0 verified patterns as supply data.

    Input content format:
        {
            "trends": [<raw trend dicts for TrendScanner>],
            "crystallized_patterns": [<PatternMatch dicts from Crystallizer>],
            "sbe_coherence_scores": [float, ...],      # optional
            "running_eff": float,                       # optional
            "flash_council": {                          # optional
                "jester_ok": bool,
                "sentinel_ok": bool,
                "cartographer_ok": bool,
            },
        }

    Output result format:
        {
            "signifiers": [...],
            "opportunities": [...],
            "kill_switch": {...},
            "marketing_loop": {...},
            "pipeline_latency_ms": float,
        }
    """

    name = "sas_orchestrator"

    def __init__(
        self,
        config: SASConfig | None = None,
        **kwargs: Any,
    ) -> None:
        super().__init__(**kwargs)
        self.config = config or SASConfig()

    async def process(self, input: EngineInput) -> EngineOutput:
        """Run the full SAS pipeline."""
        t0 = time.perf_counter()

        content = input.content
        if not isinstance(content, dict):
            return EngineOutput.failure(input.request_id, "content must be a dict")

        raw_trends = content.get("trends", [])
        crystallized = content.get("crystallized_patterns", [])
        sbe_scores = content.get("sbe_coherence_scores", [])
        running_eff = content.get("running_eff", 999.0)
        flash_council = content.get("flash_council")

        # ------------------------------------------------------------------
        # Stage 1: Trend Scanner -> SignifierVectors
        # ------------------------------------------------------------------
        trend_result = await self.call_engine(
            "trend_scanner",
            EngineInput.create(content={"trends": raw_trends}),
        )
        if not trend_result.success:
            return EngineOutput.failure(
                input.request_id,
                f"TrendScanner failed: {trend_result.error}",
            )

        signifiers = trend_result.result.get("signifiers", [])

        # ------------------------------------------------------------------
        # Stage 2: Kill Switch check (before spending compute on scoring)
        # ------------------------------------------------------------------
        kill_result_data: dict[str, Any] = {"kill": False, "drift_detected": False}

        if self.config.enable_kill_switch:
            trend_texts = [s.get("keyword", "") for s in signifiers]
            kill_result = await self.call_engine(
                "kill_switch",
                EngineInput.create(
                    content={
                        "signifiers": signifiers,
                        "sbe_coherence_scores": sbe_scores,
                        "crystallized_count": len(crystallized),
                        "running_eff": running_eff,
                        "trend_texts": trend_texts,
                    }
                ),
            )
            if kill_result.success:
                kill_result_data = kill_result.result

        # ------------------------------------------------------------------
        # Stage 3: Arbitrage Trigger (with Crystallizer data as supply)
        # ------------------------------------------------------------------
        arb_result = await self.call_engine(
            "arbitrage_trigger",
            EngineInput.create(
                content={
                    "signifiers": signifiers,
                    "crystallized_patterns": crystallized,
                }
            ),
        )
        if not arb_result.success:
            return EngineOutput.failure(
                input.request_id,
                f"ArbitrageTrigger failed: {arb_result.error}",
            )

        opportunities = arb_result.result.get("opportunities", [])

        # ------------------------------------------------------------------
        # Stage 4: Marketing Loop (with kill switch status)
        # ------------------------------------------------------------------
        loop_input: dict[str, Any] = {
            "opportunities": opportunities,
            "kill_switch_active": kill_result_data.get("kill", False),
        }
        if flash_council and self.config.enable_flash_council:
            loop_input["flash_council"] = flash_council

        loop_result = await self.call_engine(
            "marketing_loop",
            EngineInput.create(content=loop_input),
        )
        loop_data: dict[str, Any] = {}
        if loop_result.success:
            loop_data = loop_result.result

        # ------------------------------------------------------------------
        # Assemble final output
        # ------------------------------------------------------------------
        latency_ms = (time.perf_counter() - t0) * 1000

        return EngineOutput(
            request_id=input.request_id,
            result={
                "signifiers": signifiers,
                "signifier_count": len(signifiers),
                "opportunities": opportunities,
                "armed_count": arb_result.result.get("armed_count", 0),
                "kill_switch": kill_result_data,
                "marketing_loop": loop_data,
                "pipeline_latency_ms": round(latency_ms, 2),
            },
            metadata={
                "engine": self.name,
                "latency_ms": round(latency_ms, 2),
                "crystallized_patterns_used": len(crystallized),
            },
            success=True,
        )
