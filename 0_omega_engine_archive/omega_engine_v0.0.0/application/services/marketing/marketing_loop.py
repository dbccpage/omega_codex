"""
--- yaml
title: marketing_loop
file_name: marketing_loop.py
file_location: ~/anomalon/anomalon_kernel/application/services/marketing/marketing_loop.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Marketing Loop Engine -- The Web Orchestrator.

Orchestrates autonomous content production and publishing when the
ArbitrageTrigger fires.  The loop implements the Black Rod Metabolic Gate
protocol with a 4-state machine:

    DORMANT   -> Waiting for ArbitrageIndex to cross threshold.
    ARMED     -> EFF > 2.0.  Flash Council (Jester + Sentinel + Cartographer)
                 must approve before deployment.
    KINETIC   -> Active.  Content is being produced and published.
    EMERGENCY -> EFF dropped below 1.0.  Kill switch engaged.

The MarketingLoop does NOT produce content itself -- it delegates to
the God Pipeline (GodPipelineEngine) for production and to the
publishers (WordPress, Hugo) for distribution.

Sprint 133 -- Agent 3: The Web Orchestrator.
"""

from __future__ import annotations

import logging
import time
from dataclasses import dataclass
from datetime import datetime, timezone
from enum import Enum
from typing import Any

from anomalon_kernel.application.ports.engine_port import Engine, EngineInput, EngineOutput

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# State machine
# ---------------------------------------------------------------------------


class LoopState(str, Enum):
    """Marketing Loop state machine states."""

    DORMANT = "dormant"
    ARMED = "armed"
    KINETIC = "kinetic"
    EMERGENCY = "emergency"


# ---------------------------------------------------------------------------
# Flash Council verdict
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FlashCouncilVerdict:
    """Result of the 1-second Flash Council Go/No-Go check.

    Attributes:
        approved: True if all three validators approved.
        jester_ok: Jester adversarial risk check passed.
        sentinel_ok: Sentinel efficiency audit passed.
        cartographer_ok: Cartographer semiotic grounding check passed.
        reason: Human-readable explanation of the decision.
    """

    approved: bool
    jester_ok: bool
    sentinel_ok: bool
    cartographer_ok: bool
    reason: str


# ---------------------------------------------------------------------------
# Engine configuration
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class MarketingLoopConfig:
    """Immutable configuration for the Marketing Loop."""

    # EFF thresholds for state transitions
    eff_arm_threshold: float = 2.0
    eff_emergency_threshold: float = 1.0

    # Flash Council: require all three validators by default
    require_flash_council: bool = True

    # Publishing targets
    enable_wordpress: bool = True
    enable_hugo: bool = True
    enable_x: bool = False  # Stub: not yet implemented
    enable_youtube: bool = False  # Stub: not yet implemented

    # Safety: max deployments per cycle to prevent runaway publishing
    max_deployments_per_cycle: int = 3

    # Cooldown between publishing cycles (seconds)
    cycle_cooldown_seconds: float = 300.0


# ---------------------------------------------------------------------------
# Engine implementation
# ---------------------------------------------------------------------------


class MarketingLoopEngine(Engine):
    """Orchestrates autonomous posting when ArbitrageIndex crosses thresholds.

    Input content format:
        {
            "opportunities": [<ArbitrageIndex dicts from ArbitrageTrigger>],
            "flash_council": {  # optional, for pre-approved deployments
                "jester_ok": bool,
                "sentinel_ok": bool,
                "cartographer_ok": bool,
            },
            "current_state": "dormant" | "armed" | "kinetic" | "emergency",  # optional
            "kill_switch_active": bool,  # optional, from KillSwitch
        }

    Output result format:
        {
            "state": str,
            "previous_state": str,
            "deployments": [<deployment records>],
            "deployment_count": int,
            "blocked_reason": str | None,
        }
    """

    name = "marketing_loop"

    def __init__(
        self,
        config: MarketingLoopConfig | None = None,
        **kwargs: Any,
    ) -> None:
        super().__init__(**kwargs)
        self.config = config or MarketingLoopConfig()
        self._state = LoopState.DORMANT
        self._last_cycle_at: float = 0.0
        self._total_deployments: int = 0

    @property
    def state(self) -> LoopState:
        return self._state

    def _evaluate_flash_council(
        self,
        council_input: dict[str, Any] | None,
    ) -> FlashCouncilVerdict:
        """Evaluate the Flash Council verdict.

        In production this would invoke the Jester, Sentinel, and Cartographer
        agents in parallel with a 1-second timeout.  For now, we accept
        pre-computed verdicts from the input.
        """
        if council_input is None:
            return FlashCouncilVerdict(
                approved=False,
                jester_ok=False,
                sentinel_ok=False,
                cartographer_ok=False,
                reason="Flash Council not convened (no council input provided).",
            )

        jester = bool(council_input.get("jester_ok", False))
        sentinel = bool(council_input.get("sentinel_ok", False))
        cartographer = bool(council_input.get("cartographer_ok", False))
        approved = jester and sentinel and cartographer

        reasons: list[str] = []
        if not jester:
            reasons.append("Jester: adversarial risk detected")
        if not sentinel:
            reasons.append("Sentinel: efficiency concerns")
        if not cartographer:
            reasons.append("Cartographer: audience grounding failed")

        return FlashCouncilVerdict(
            approved=approved,
            jester_ok=jester,
            sentinel_ok=sentinel,
            cartographer_ok=cartographer,
            reason="Flash Council APPROVED" if approved else "; ".join(reasons),
        )

    def _transition(self, new_state: LoopState) -> str:
        """Transition the state machine and return the previous state."""
        previous = self._state
        if previous != new_state:
            logger.info(
                "MarketingLoop state transition: %s -> %s",
                previous.value,
                new_state.value,
            )
        self._state = new_state
        return previous.value

    def _build_deployment_record(
        self,
        opportunity: dict[str, Any],
        targets: list[str],
    ) -> dict[str, Any]:
        """Build a deployment record for an opportunity."""
        return {
            "keyword": opportunity.get("keyword"),
            "category": opportunity.get("category"),
            "index": opportunity.get("index"),
            "eff_projected": opportunity.get("eff_projected"),
            "targets": targets,
            "deployed_at": datetime.now(timezone.utc).isoformat(),
            "status": "queued",  # Would be "published" after God Pipeline completes
        }

    async def process(self, input: EngineInput) -> EngineOutput:
        """Evaluate opportunities and orchestrate deployments."""
        t0 = time.perf_counter()

        content = input.content
        if not isinstance(content, dict):
            return EngineOutput.failure(input.request_id, "content must be a dict")

        opportunities: list[dict[str, Any]] = content.get("opportunities", [])
        flash_council_input = content.get("flash_council")
        kill_switch = bool(content.get("kill_switch_active", False))
        override_state = content.get("current_state")

        # Allow external state override (e.g. from persistence layer)
        if override_state:
            try:
                self._state = LoopState(override_state)
            except ValueError:
                logger.warning("Invalid override_state value: %s, ignoring", override_state)

        # ------------------------------------------------------------------
        # Kill switch takes absolute priority
        # ------------------------------------------------------------------
        if kill_switch:
            prev = self._transition(LoopState.EMERGENCY)
            return EngineOutput(
                request_id=input.request_id,
                result={
                    "state": LoopState.EMERGENCY.value,
                    "previous_state": prev,
                    "deployments": [],
                    "deployment_count": 0,
                    "blocked_reason": "Kill switch active: Epistemic Drift detected.",
                },
                metadata={"engine": self.name},
                success=True,
            )

        # ------------------------------------------------------------------
        # No armed opportunities -> stay/return to DORMANT
        # ------------------------------------------------------------------
        armed_opps = [o for o in opportunities if o.get("armed", False)]
        if not armed_opps:
            prev = self._transition(LoopState.DORMANT)
            return EngineOutput(
                request_id=input.request_id,
                result={
                    "state": LoopState.DORMANT.value,
                    "previous_state": prev,
                    "deployments": [],
                    "deployment_count": 0,
                    "blocked_reason": None,
                },
                metadata={"engine": self.name},
                success=True,
            )

        # ------------------------------------------------------------------
        # Check EFF thresholds for state transition
        # ------------------------------------------------------------------
        best_eff = max(o.get("eff_projected", 0.0) for o in armed_opps)

        if best_eff < self.config.eff_emergency_threshold:
            prev = self._transition(LoopState.EMERGENCY)
            return EngineOutput(
                request_id=input.request_id,
                result={
                    "state": LoopState.EMERGENCY.value,
                    "previous_state": prev,
                    "deployments": [],
                    "deployment_count": 0,
                    "blocked_reason": f"EFF ({best_eff:.2f}) below emergency threshold ({self.config.eff_emergency_threshold}).",
                },
                metadata={"engine": self.name},
                success=True,
            )

        if best_eff < self.config.eff_arm_threshold:
            # Between emergency and arm thresholds: DORMANT (not worth deploying)
            prev = self._transition(LoopState.DORMANT)
            return EngineOutput(
                request_id=input.request_id,
                result={
                    "state": LoopState.DORMANT.value,
                    "previous_state": prev,
                    "deployments": [],
                    "deployment_count": 0,
                    "blocked_reason": f"EFF ({best_eff:.2f}) below arm threshold ({self.config.eff_arm_threshold}).",
                },
                metadata={"engine": self.name},
                success=True,
            )

        # ------------------------------------------------------------------
        # EFF >= arm threshold -> ARMED
        # ------------------------------------------------------------------
        prev = self._transition(LoopState.ARMED)

        # Flash Council gate
        if self.config.require_flash_council:
            verdict = self._evaluate_flash_council(flash_council_input)
            if not verdict.approved:
                return EngineOutput(
                    request_id=input.request_id,
                    result={
                        "state": LoopState.ARMED.value,
                        "previous_state": prev,
                        "deployments": [],
                        "deployment_count": 0,
                        "blocked_reason": f"Flash Council blocked: {verdict.reason}",
                    },
                    metadata={"engine": self.name},
                    success=True,
                )

        # ------------------------------------------------------------------
        # Flash Council approved (or bypassed) -> KINETIC
        # ------------------------------------------------------------------
        prev = self._transition(LoopState.KINETIC)

        # Cooldown check
        now = time.monotonic()
        if (now - self._last_cycle_at) < self.config.cycle_cooldown_seconds and self._last_cycle_at > 0:
            return EngineOutput(
                request_id=input.request_id,
                result={
                    "state": LoopState.KINETIC.value,
                    "previous_state": prev,
                    "deployments": [],
                    "deployment_count": 0,
                    "blocked_reason": "Cooldown active. Next cycle pending.",
                },
                metadata={"engine": self.name},
                success=True,
            )

        # Build deployment targets
        targets: list[str] = []
        if self.config.enable_wordpress:
            targets.append("wordpress")
        if self.config.enable_hugo:
            targets.append("hugo")
        if self.config.enable_x:
            targets.append("x")
        if self.config.enable_youtube:
            targets.append("youtube")

        # Deploy top opportunities (capped at max_deployments_per_cycle)
        deployable = [o for o in armed_opps if o.get("eff_projected", 0.0) >= self.config.eff_arm_threshold]
        deployable.sort(key=lambda o: -o.get("index", 0.0))
        deployable = deployable[: self.config.max_deployments_per_cycle]

        deployments = [self._build_deployment_record(opp, targets) for opp in deployable]

        self._last_cycle_at = now
        self._total_deployments += len(deployments)
        latency_ms = (time.perf_counter() - t0) * 1000

        if deployments:
            logger.info(
                "KINETIC: Deploying %d content atoms to %s",
                len(deployments),
                targets,
            )

        return EngineOutput(
            request_id=input.request_id,
            result={
                "state": LoopState.KINETIC.value,
                "previous_state": prev,
                "deployments": deployments,
                "deployment_count": len(deployments),
                "blocked_reason": None,
            },
            metadata={
                "engine": self.name,
                "latency_ms": round(latency_ms, 2),
                "total_deployments": self._total_deployments,
                "targets": targets,
            },
            success=True,
        )
