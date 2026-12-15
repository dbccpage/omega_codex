"""
--- yaml
title: pipeline_base
file_name: pipeline_base.py
file_location: ~/anomalon/anomalon_kernel/application/services/pipeline_base.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Pipeline Engine -- Abstract base for multi-phase agent pipelines.

Generalizes the Diamond Press pattern into a reusable ABC. Any pipeline
that follows the phases → invoker → audit loop can extend this class.

Phase 2 of Kernel Boundary Crystallization.

Architecture:
    PipelineEngine provides:
    - Abstract phases property (subclasses define their phase sequence)
    - Generic process() loop with iteration, retry, and convergence
    - Event emission and step recording hooks
    - Invoker protocol dependency injection

    Subclasses provide:
    - Concrete phases tuple (name, agent, tier mappings)
    - Optional phase-specific hooks
    - Custom convergence criteria

Big O:
    - process(): O(I × P × A) where I=iterations, P=phases, A=agent latency
"""

from __future__ import annotations

import logging
import uuid
from abc import abstractmethod
from dataclasses import dataclass, field
from typing import Any, Callable

from anomalon_kernel.domain.invariants.cosmology import CosmicTier
from anomalon_kernel.application.ports.invoker_port import InvokerProtocol, PhaseConfigProtocol

from anomalon_kernel.application.services.service_lib.events.sprint_events import (
    EventType,
    InMemoryEventStore,
    SprintEvent,
)
from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput
from anomalon_kernel.application.services.sdlc.shared.phase_executor import PhaseConfig

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Phase Definition
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PipelinePhase:
    """Immutable definition of a pipeline phase.

    Attributes:
        name: Human-readable phase name (e.g., 'expand', 'prune').
        agent_code: Agent to invoke (e.g., 'monkey', 'jester').
        tier: Cosmic tier for model selection (0-9).
        description: Optional phase-specific instructions.
    """

    name: str
    agent_code: str
    tier: int = 2
    description: str = ""

    def to_phase_config(self, task_description: str, output_file: str = "") -> PhaseConfig:
        """Convert to PhaseConfig for invoker compatibility."""
        return PhaseConfig(
            phase_id=f"pipeline_{self.name}",
            phase_name=self.name,
            agent_code=self.agent_code,
            model_tier=self.tier,
            output_file=output_file,
            description=self.description or task_description,
        )


@dataclass(frozen=True)
class PhaseReceipt:
    """Telemetry receipt for a single phase execution.

    Tracks iteration, phase, agent, and model metadata for auditing.
    """

    iteration: int
    phase: str
    agent: str
    output_summary: str
    model_used: str = ""
    tier: int = 0
    provider: str = "mock"
    tokens_in: int | None = None
    tokens_out: int | None = None
    cost_usd: float | None = None
    latency_ms: float | None = None
    flags: dict[str, bool] = field(default_factory=dict)


# ---------------------------------------------------------------------------
# Pipeline Configuration
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PipelineConfig:
    """Base configuration for pipeline execution.

    Subclasses can extend with additional fields.
    """

    task_description: str
    max_iterations: int = 3
    quality_threshold: float = 0.8
    correlation_id: str | None = None
    run_label: str | None = None


# ---------------------------------------------------------------------------
# Pipeline Result
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PipelineResult:
    """Result from a complete pipeline run.

    Attributes:
        output: Final output from the pipeline.
        iteration_count: Number of iterations executed.
        quality_score: Final quality score (0.0-1.0).
        converged: Whether quality threshold was met.
        phase_history: Telemetry receipts for all phases.
        metadata: Additional pipeline-specific metadata.
    """

    output: Any
    iteration_count: int
    quality_score: float
    converged: bool
    phase_history: tuple[PhaseReceipt, ...] = ()
    metadata: dict[str, Any] = field(default_factory=dict)


# ---------------------------------------------------------------------------
# Abstract Pipeline Engine
# ---------------------------------------------------------------------------


class PipelineEngine(Engine):
    """Abstract base class for multi-phase agent pipelines.

    Subclasses must:
    1. Define `name` class attribute
    2. Define `phases` property returning phase sequence
    3. Optionally override `extract_quality_score()` and `should_continue()`

    Example:
        class MyPipeline(PipelineEngine):
            name = "my_pipeline"

            @property
            def phases(self) -> tuple[PipelinePhase, ...]:
                return (
                    PipelinePhase("analyze", "analyst", tier=2),
                    PipelinePhase("synthesize", "synthesizer", tier=5),
                    PipelinePhase("verify", "verifier", tier=5),
                )
    """

    name = "abstract_pipeline_engine"

    def __init__(
        self,
        config: PipelineConfig,
        invoker: InvokerProtocol | None = None,
        event_store: InMemoryEventStore | None = None,
        step_recorder: Callable[..., None] | None = None,
        **kwargs: Any,
    ) -> None:
        super().__init__(**kwargs)
        self.config = config
        self.invoker = invoker
        self.event_store = event_store or InMemoryEventStore()
        self.step_recorder = step_recorder

    # -------------------------------------------------------------------------
    # Abstract Properties
    # -------------------------------------------------------------------------

    @property
    @abstractmethod
    def phases(self) -> tuple[PipelinePhase, ...]:
        """Return the sequence of phases for this pipeline.

        Example:
            return (
                PipelinePhase("expand", "monkey", tier=2),
                PipelinePhase("prune", "jester", tier=5),
            )
        """

    # -------------------------------------------------------------------------
    # Hooks (Override in Subclasses)
    # -------------------------------------------------------------------------

    def extract_quality_score(self, phase_outputs: dict[str, dict[str, Any]]) -> float:
        """Extract quality score from phase outputs.

        Default: looks for 'quality_score' in last phase output.
        Override for custom quality extraction.
        """
        if not phase_outputs:
            return 0.0
        last_phase = list(phase_outputs.values())[-1]
        return float(last_phase.get("quality_score", 0.0))

    def should_continue(
        self,
        iteration: int,
        quality_score: float,
        phase_outputs: dict[str, dict[str, Any]],
    ) -> bool:
        """Determine if pipeline should continue to next iteration.

        Default: continue if quality < threshold and iterations < max.
        Override for custom convergence logic.
        """
        if quality_score >= self.config.quality_threshold:
            return False
        if iteration >= self.config.max_iterations:
            return False
        # Check for abort recommendation
        last_output = list(phase_outputs.values())[-1] if phase_outputs else {}
        if last_output.get("recommendation") == "abort":
            return False
        return True

    def prepare_iteration_input(
        self,
        iteration: int,
        previous_outputs: dict[str, dict[str, Any]] | None,
    ) -> dict[str, Any]:
        """Prepare input for a new iteration.

        Override to inject iteration-specific context.
        """
        base = {
            "task": self.config.task_description,
            "iteration": iteration,
        }
        if previous_outputs:
            base["previous_iteration"] = previous_outputs
        return base

    # -------------------------------------------------------------------------
    # Internal Helpers
    # -------------------------------------------------------------------------

    def _emit(self, phase_name: str, event_type: EventType, **metadata: object) -> None:
        """Emit an event to the event store."""
        self.event_store.append(
            SprintEvent.create(
                event_type=event_type,
                sprint_id=self.name,
                phase=phase_name,
                step_name="",
                **metadata,
            )
        )

    def _record_step(
        self,
        iteration: int,
        phase: str,
        agent: str,
        output: dict[str, Any],
    ) -> None:
        """Record step to workflow_steps if step_recorder is set."""
        if not self.step_recorder:
            return
        cid = self.config.correlation_id or str(uuid.uuid4())
        summary = str(output.get("summary", ""))[:2000]
        payload = {k: v for k, v in output.items() if k != "raw_response"}
        if "raw_response" in output:
            payload["raw_response_truncated"] = (output.get("raw_response") or "")[:500]
        self.step_recorder(
            correlation_id=cid,
            phase=phase,
            agent=agent,
            iteration=iteration,
            summary=summary,
            output_payload=payload,
            model_used=str(output.get("model_used", "")),
            run_label=self.config.run_label,
        )

    def _build_phase_config(self, phase: PipelinePhase) -> PhaseConfig:
        """Build PhaseConfig for agent invocation."""
        tier = CosmicTier(phase.tier)
        model_name = tier.model_name

        # Push resolved model into invoker's agent_model_map
        if self.invoker is not None and hasattr(self.invoker, "agent_model_map"):
            self.invoker.agent_model_map[phase.agent_code] = model_name

        return phase.to_phase_config(self.config.task_description)

    def _invoke_phase(
        self,
        phase: PipelinePhase,
        previous_output: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        """Invoke a single phase via the invoker."""
        if self.invoker is None:
            raise RuntimeError(f"No invoker configured for {self.name}")
        config = self._build_phase_config(phase)
        result = self.invoker.invoke_phase(config, previous_output)
        result.setdefault("tier", phase.tier)
        return result

    def _make_receipt(
        self,
        iteration: int,
        phase: PipelinePhase,
        output: dict[str, Any],
    ) -> PhaseReceipt:
        """Create a PhaseReceipt from phase output."""
        return PhaseReceipt(
            iteration=iteration,
            phase=phase.name,
            agent=phase.agent_code,
            output_summary=str(output.get("summary", ""))[:200],
            model_used=str(output.get("model_used", "")),
            tier=int(output.get("tier", phase.tier)),
            provider=str(output.get("provider", "mock")),
            flags=dict(output.get("flags", {})),
        )

    # -------------------------------------------------------------------------
    # Main Process Loop
    # -------------------------------------------------------------------------

    async def process(self, input: EngineInput) -> EngineOutput:
        """Run the pipeline with iteration and convergence logic.

        The input.content field is available for subclass-specific use.
        Task description comes from self.config.
        """
        request_id = input.request_id
        phase_history: list[PhaseReceipt] = []
        best_output: Any = None
        best_quality = 0.0
        iteration_outputs: dict[str, dict[str, Any]] = {}

        try:
            iteration = 0
            while True:
                iteration += 1
                logger.info(
                    "%s iteration %d/%d",
                    self.name,
                    iteration,
                    self.config.max_iterations,
                )

                # Prepare iteration input
                iter_input = self.prepare_iteration_input(iteration, iteration_outputs)
                iteration_outputs = {}
                previous_output: dict[str, Any] | None = iter_input

                # Execute all phases
                for phase in self.phases:
                    self._emit(phase.name, EventType.PHASE_START, iteration=iteration)

                    output = self._invoke_phase(phase, previous_output)
                    self._record_step(iteration, phase.name, phase.agent_code, output)
                    phase_history.append(self._make_receipt(iteration, phase, output))
                    iteration_outputs[phase.name] = output
                    previous_output = output

                    self._emit(phase.name, EventType.PHASE_COMPLETE, iteration=iteration)

                # Extract quality and check convergence
                quality_score = self.extract_quality_score(iteration_outputs)
                if quality_score > best_quality:
                    best_quality = quality_score
                    best_output = iteration_outputs

                if not self.should_continue(iteration, quality_score, iteration_outputs):
                    converged = quality_score >= self.config.quality_threshold
                    logger.info(
                        "%s %s at iteration %d (score=%.2f)",
                        self.name,
                        "converged" if converged else "stopped",
                        iteration,
                        quality_score,
                    )
                    break

            result = PipelineResult(
                output=best_output,
                iteration_count=iteration,
                quality_score=best_quality,
                converged=best_quality >= self.config.quality_threshold,
                phase_history=tuple(phase_history),
                metadata={
                    "iterations": iteration,
                    "quality_score": best_quality,
                },
            )

            self._emit("complete", EventType.PHASE_COMPLETE)

            return EngineOutput(
                request_id=request_id,
                result=result,
                epistemic_score=best_quality,
                metadata=result.metadata,
            )

        except Exception as e:
            logger.exception("%s failed: %s", self.name, e)
            return EngineOutput.failure(request_id, str(e))


__all__ = [
    "PipelineConfig",
    "PipelineEngine",
    "PipelinePhase",
    "PipelineResult",
    "PhaseReceipt",
]
