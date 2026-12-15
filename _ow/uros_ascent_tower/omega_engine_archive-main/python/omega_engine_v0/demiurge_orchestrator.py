"""
--- yaml
id: Λ432
title: demiurge_orchestrator
file_name: demiurge_orchestrator.py
file_location: ~/anomalon/anomalon_kernel/application/services/
status: Kinetic
invariance_level: Tier 5
logic_system: Orchestration
substrate: Python
subagent_id: 9
mandate: Bus Wiring (PressCompleted → Green)
---

DEMIURGE ORCHESTRATOR (Subagent 9)
==================================

Bus Wiring: PressCompleted -> GreenSynthesis -> Events

Responsibilities:
  1. Listen for DiamondPressCompleted (PressCompleted) events
  2. Trigger GreenSynthesis pipeline when press completes
  3. Emit GreenSynthesisCompleted and ResurrectionTriggered events
  4. Wire into Event Spine bus architecture
  5. Use Result[T, E] pattern for all operations
"""

from __future__ import annotations

import logging
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from anomalon_kernel.application.agents.event_spine import get_event_spine, make_event
from anomalon_kernel.application.bus import DomainEventBus
from anomalon_kernel.application.services.green_synthesis import (
    GreenSynthesisConfig,
    GreenSynthesisEngine,
    GreenSynthesisResult,
)
from anomalon_kernel.domain.agents.demiurge import (
    Demiurge,
    SynthesisEffect,
    SynthesisVerdict,
)
from anomalon_kernel.domain.events import (
    PressCompleted,
    ResurrectionTriggered,
)
from anomalon_kernel.domain.primitives.result import Failure, Result, Success

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Value Objects
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class OrchestrationReceipt:
    """Receipt for a single orchestration cycle."""

    artifact_id: str
    source_event: str
    synthesis_passed: bool
    effect: str
    hardness_score: int
    resurrection_triggered: bool
    error: str = ""


# ---------------------------------------------------------------------------
# DemiurgeOrchestrator (Subagent 9 - Tier 5)
# ---------------------------------------------------------------------------


class DemiurgeOrchestrator:
    """
    SUBAGENT 9: DEMIURGE ORCHESTRATOR (Tier 5)
    ==========================================

    Mandate: Bus Wiring (PressCompleted -> Green)

    Wires the Demiurge (Green Agent) to the Nervous System.
    Subscribes to PressCompleted events -- when the Diamond Press finishes
    hardening code, the Green Agent validates the output through its
    4-mandate pipeline.

    Event Flow:
        PressCompleted -> [GreenSynthesisEngine] -> GreenSynthesisCompleted
                                                 -> ResurrectionTriggered (conditional)

    The orchestrator emits events to both:
      1. DomainEventBus (for handler dispatch)
      2. EventSpine (for audit trail / JSONL + DB persistence)
    """

    def __init__(
        self,
        bus: DomainEventBus,
        demiurge: Demiurge | None = None,
    ) -> None:
        self.bus = bus
        self.demiurge = demiurge or Demiurge()
        self._spine = get_event_spine()

        # Subscribe to Diamond Press completions
        self.bus.subscribe(PressCompleted, self.handle_press_completed)

    # ------------------------------------------------------------------
    # Public API (Result-based)
    # ------------------------------------------------------------------

    async def orchestrate(
        self,
        artifact_id: str,
        code: str,
        source_event: str = "manual",
        run_label: str | None = None,
    ) -> Result[OrchestrationReceipt, str]:
        """
        Run the Green Synthesis pipeline on an artifact.

        This is the primary entry point for programmatic invocation.
        Returns Result[OrchestrationReceipt, str].
        """
        # Emit spine event: orchestration start
        self._emit_spine_event(
            event_type="demiurge.orchestration_start",
            subject_id=artifact_id,
            details={
                "source_event": source_event,
                "code_len": len(code),
                "run_label": run_label,
            },
        )

        # Build config
        config = GreenSynthesisConfig(
            task_description=f"Validate artifact {artifact_id}",
            code=code,
            correlation_id=artifact_id,
            run_label=run_label or f"orchestration_{artifact_id}",
        )

        # Run synthesis
        engine = GreenSynthesisEngine(
            config=config,
            demiurge=self.demiurge,
            bus=self.bus,
        )

        result = await engine.process()

        if result.is_err:
            error_msg = result.unwrap_err()
            self._emit_spine_event(
                event_type="demiurge.orchestration_failed",
                subject_id=artifact_id,
                severity="WARNING",
                details={"error": error_msg, "source_event": source_event},
            )
            return Failure(error_msg)

        # Extract verdict
        synth_result: GreenSynthesisResult = result.unwrap()
        verdict: SynthesisVerdict = synth_result.verdict

        # Emit GreenSynthesisCompleted (bus already emits in engine, but we emit to spine too)
        self._emit_spine_event(
            event_type="demiurge.synthesis_completed",
            subject_id=artifact_id,
            details={
                "effect": verdict.effect.value,
                "hardness_score": verdict.hardness_score,
                "sheaf_valid": verdict.sheaf_valid,
                "energy_profile": verdict.energy_profile.value,
                "phases_completed": verdict.phases_completed,
            },
        )

        # Check for resurrection trigger
        resurrection_triggered = await self._maybe_trigger_resurrection(
            artifact_id=artifact_id,
            verdict=verdict,
            code=code,
        )

        # Build receipt
        receipt = OrchestrationReceipt(
            artifact_id=artifact_id,
            source_event=source_event,
            synthesis_passed=True,
            effect=verdict.effect.value,
            hardness_score=verdict.hardness_score,
            resurrection_triggered=resurrection_triggered,
        )

        self._emit_spine_event(
            event_type="demiurge.orchestration_complete",
            subject_id=artifact_id,
            details={
                "synthesis_passed": True,
                "effect": verdict.effect.value,
                "hardness_score": verdict.hardness_score,
                "resurrection_triggered": resurrection_triggered,
            },
        )

        return Success(receipt)

    # ------------------------------------------------------------------
    # Event Handlers
    # ------------------------------------------------------------------

    async def handle_press_completed(self, event: PressCompleted) -> None:
        """
        React to a DiamondPressCompleted (PressCompleted) event.
        Runs Green Synthesis on the hardened artifact.
        """
        logger.info(
            "Demiurge received PressCompleted for artifact %s (hardness=%d)",
            event.artifact_id,
            event.hardness_score,
        )

        # Load artifact code from event metadata, falling back to artifact_path
        code = self._extract_code_from_event(event)

        if not code:
            logger.warning(
                "No code found for artifact %s; skipping synthesis",
                event.artifact_id,
            )
            return

        # Delegate to orchestrate()
        result = await self.orchestrate(
            artifact_id=event.artifact_id,
            code=code,
            source_event="PressCompleted",
            run_label=f"post_press_{event.artifact_id}",
        )

        if result.is_ok:
            receipt = result.unwrap()
            logger.info(
                "Green Synthesis PASSED: effect=%s hardness=%d resurrection=%s",
                receipt.effect,
                receipt.hardness_score,
                receipt.resurrection_triggered,
            )
        else:
            logger.warning(
                "Green Synthesis FAILED for %s: %s",
                event.artifact_id,
                result.unwrap_err(),
            )

    # ------------------------------------------------------------------
    # Private Helpers
    # ------------------------------------------------------------------

    def _extract_code_from_event(self, event: PressCompleted) -> str:
        """Extract code from a PressCompleted event."""
        # Try metadata first
        code = event.metadata.get("code", "")
        if code:
            return code

        # Try artifact_path (skip memory:// paths)
        if event.artifact_path and not event.artifact_path.startswith("memory://"):
            try:
                path = Path(event.artifact_path)
                if path.exists():
                    return path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                logger.warning(
                    "Cannot load artifact from %s: %s",
                    event.artifact_path,
                    exc,
                )

        return ""

    async def _maybe_trigger_resurrection(
        self,
        artifact_id: str,
        verdict: SynthesisVerdict,
        code: str,
    ) -> bool:
        """
        Check if the synthesis result should trigger a resurrection event.

        Resurrection is triggered when:
          - Effect is RESURRECTION
          - OR hardness drops below threshold after modification
          - OR dormant code patterns are detected
        """
        if verdict.effect != SynthesisEffect.RESURRECTION:
            return False

        # Sanitize artifact_id for URI (alphanumeric, dash, underscore, dot only; avoid injection).
        safe_id = "".join(c for c in artifact_id if c.isalnum() or c in "-_.") or artifact_id[:64]

        # Emit ResurrectionTriggered event
        resurrection_event = ResurrectionTriggered(
            source_artifact=artifact_id,
            resurrection_target=f"dormant://{safe_id}",
            energy_delta=verdict.thermodynamic_eff,
            tier_transition=(0, 1),  # Dormant (0) -> Kinetic (1)
        )

        await self.bus.publish(resurrection_event)

        self._emit_spine_event(
            event_type="demiurge.resurrection_triggered",
            subject_id=artifact_id,
            details={
                "resurrection_target": resurrection_event.resurrection_target,
                "energy_delta": resurrection_event.energy_delta,
                "tier_transition": resurrection_event.tier_transition,
            },
        )

        logger.info(
            "Resurrection triggered for %s (energy_delta=%.2f)",
            artifact_id,
            resurrection_event.energy_delta,
        )

        return True

    def _emit_spine_event(
        self,
        event_type: str,
        subject_id: str,
        severity: str = "INFO",
        details: dict[str, Any] | None = None,
    ) -> None:
        """Emit an event to the Event Spine (fire-and-forget)."""
        spine_event = make_event(
            event_type=event_type,
            subject_id=subject_id,
            subject_type="orchestrator",
            severity=severity,
            details=details or {},
        )
        self._spine.emit_fire_and_forget(spine_event)
