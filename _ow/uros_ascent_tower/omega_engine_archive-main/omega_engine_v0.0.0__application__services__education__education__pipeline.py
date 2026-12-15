"""
--- yaml
title: pipeline
file_name: pipeline.py
file_location: ~/anomalon/anomalon_kernel/application/services/education/education/pipeline.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Education Pipeline Orchestrator.

Manages content production through typed phases:
    OUTLINE -> EXPAND (Monkey) -> COMPRESS (Jester) ->
    VALIDATE (Pedagogy) -> VERIFY (Cartographer) -> COMPLETE

STORY-109-INFRA-001: Subclasses PhaseExecutor, composes LinearStateMachine.
"""

from __future__ import annotations

from enum import Enum
from pathlib import Path
from typing import Any, Callable, Optional

from anomalon_kernel.application.services.education.education.agent_invoker import PipelineAgentInvoker
# from backend.logging_config import get_logger -> using structlog
import structlog
from anomalon_kernel.application.bus import DomainEventBus
from anomalon_kernel.application.services.sdlc.shared.phase_executor import (
    PhaseConfig,
    PhaseExecutor,
)
from anomalon_kernel.application.services.sdlc.shared.state_machine import LinearStateMachine

log = get_logger(__name__)


class ContentPhase(str, Enum):
    """Education content production phases."""

    OUTLINE = "outline"
    EXPAND = "expand"
    COMPRESS = "compress"
    VALIDATE = "validate"
    VERIFY = "verify"
    COMPLETE = "complete"


# Phase configurations with agent assignments
CONTENT_PIPELINE_PHASES: list[PhaseConfig] = [
    PhaseConfig(
        phase_id=ContentPhase.OUTLINE.value,
        phase_name="Outline",
        agent_code="lesson_planner",
        model_tier=2,
        output_file="01_outline.json",
        description="Create detailed lesson outline with section structure",
        inputs=["master_outline.md"],
    ),
    PhaseConfig(
        phase_id=ContentPhase.EXPAND.value,
        phase_name="Expand (Monkey)",
        agent_code="monkey",
        model_tier=3,
        output_file="02_expanded.json",
        description="Expansive drafting of lesson sections",
        inputs=["01_outline.json"],
    ),
    PhaseConfig(
        phase_id=ContentPhase.COMPRESS.value,
        phase_name="Compress (Jester)",
        agent_code="jester",
        model_tier=3,
        output_file="03_compressed.json",
        description="Compress, attack for rigor, remove fluff",
        inputs=["02_expanded.json"],
    ),
    PhaseConfig(
        phase_id=ContentPhase.VALIDATE.value,
        phase_name="Validate (Pedagogy)",
        agent_code="pedagogy",
        model_tier=2,
        output_file="04_validated.json",
        description="Validate learning objectives, alignment, prerequisites",
        inputs=["03_compressed.json"],
    ),
    PhaseConfig(
        phase_id=ContentPhase.VERIFY.value,
        phase_name="Verify (Cartographer)",
        agent_code="cartographer",
        model_tier=2,
        output_file="05_verified.json",
        description="Verify content claims against physical reality",
        inputs=["04_validated.json"],
    ),
]


class EducationPipelineExecutor(PhaseExecutor):
    """Orchestrates education content production pipeline.

    Composes a LinearStateMachine for phase progression and
    subclasses PhaseExecutor for state management and callbacks.

    Usage::

        executor = EducationPipelineExecutor(
            lesson_code="003",
            output_dir=Path("pipeline_output"),
        )
        executor.initialize()

        for phase_config in executor.get_phase_configs():
            result = executor.start_phase(phase_config)
            # ... execute phase work ...
            result.mark_complete(output_data={"sections": [...]})
            executor.complete_phase(result)
            executor.advance()

        executor.mark_complete()
    """

    def __init__(
        self,
        lesson_code: str,
        output_dir: Path | str = Path("pipeline_output"),
        section_codes: Optional[list[str]] = None,
        invoker: Optional[PipelineAgentInvoker] = None,
        event_callback: Optional[Callable[[dict[str, Any]], None]] = None,
    ):
        super().__init__(
            workflow_id=f"edu-{lesson_code}",
            workflow_type="education_pipeline",
            output_dir=Path(output_dir),
        )
        self.lesson_code = lesson_code
        self.section_codes = section_codes or []
        self.invoker = invoker or PipelineAgentInvoker(event_callback=event_callback)
        self.event_callback = event_callback

        # Compose LinearStateMachine for phase progression
        self._state_machine = LinearStateMachine[ContentPhase](
            phases=list(ContentPhase),
            advance_event="complete",
        )

        # Build phase config lookup
        self._phase_configs = {p.phase_id: p for p in CONTENT_PIPELINE_PHASES}

    def get_phase_configs(self) -> list[PhaseConfig]:
        """Get all phase configurations in order."""
        return list(CONTENT_PIPELINE_PHASES)

    def get_initial_phase(self) -> str:
        """Get the initial phase ID."""
        return ContentPhase.OUTLINE.value

    @property
    def current_content_phase(self) -> ContentPhase:
        """Get current phase as ContentPhase enum."""
        state = self._state_machine.state
        if state is None:
            return ContentPhase.OUTLINE
        return state

    def get_phase_config(self, phase_id: str) -> Optional[PhaseConfig]:
        """Get configuration for a specific phase."""
        return self._phase_configs.get(phase_id)

    def advance(self) -> Optional[ContentPhase]:
        """Advance to the next phase via the state machine.

        Returns:
            The new phase, or None if at terminal state (COMPLETE).
        """
        result = self._state_machine.advance()
        if result and self.state:
            self.state.current_phase = result.value
            self.save_state()
        return result

    def is_complete(self) -> bool:
        """Check if pipeline has reached COMPLETE phase."""
        return self._state_machine.is_complete()

    def run_pipeline(
        self,
        phase_handler: Optional[Any] = None,
    ) -> dict[str, Any]:
        """Run the full pipeline from current phase to completion.

        Args:
            phase_handler: Optional callable(PhaseConfig, previous_output) -> dict
                          that executes each phase and returns output data.
                          If None, uses the PipelineAgentInvoker.

        Returns:
            Progress summary dict.
        """
        if not self.state:
            self.initialize()

        # Default to invoker when no explicit handler provided
        effective_handler = phase_handler or self.invoker.invoke_phase

        # Store lesson metadata in state
        if self.state:
            self.state.metadata["lesson_code"] = self.lesson_code
            self.state.metadata["section_codes"] = self.section_codes

        previous_output: Optional[dict[str, Any]] = None

        while not self.is_complete():
            current_phase = self.current_content_phase
            phase_id = current_phase.value

            # Skip COMPLETE phase (terminal)
            if current_phase == ContentPhase.COMPLETE:
                break

            config = self.get_phase_config(phase_id)
            if not config:
                log.error("No config for phase", phase_id=phase_id)
                break

            # Start phase
            result = self.start_phase(config)

            try:
                output_data = effective_handler(config, previous_output)

                result.mark_complete(
                    output_data=output_data,
                    output_file=str(self.output_dir / config.output_file),
                )

                # Write output file
                self.write_output(config.output_file, output_data)
                previous_output = output_data

            except Exception as e:
                result.mark_failed(str(e))
                self.complete_phase(result)
                self.mark_failed(f"Phase {phase_id} failed: {e}")
                return self.get_progress_summary()

            self.complete_phase(result)

            # Advance state machine
            next_phase = self.advance()
            if next_phase is None:
                break

        self.mark_complete()
        return self.get_progress_summary()

    def resume_pipeline(
        self,
        phase_handler: Optional[Any] = None,
    ) -> dict[str, Any]:
        """Resume pipeline from saved state.

        Loads state from disk and continues from the current phase.

        Returns:
            Progress summary dict.
        """
        loaded = self.load_state()
        if not loaded:
            log.warning("No saved state found, starting fresh")
            return self.run_pipeline(phase_handler)

        # Restore state machine position
        current_phase_str = self.state.current_phase if self.state else "outline"
        try:
            phase_enum = ContentPhase(current_phase_str)
            self._state_machine.set_state(phase_enum)
        except ValueError:
            log.error("Invalid phase in saved state", phase=current_phase_str)
            return self.get_progress_summary()

        log.info(
            "Resuming pipeline",
            lesson_code=self.lesson_code,
            from_phase=current_phase_str,
        )

        return self.run_pipeline(phase_handler)


def _simulate_phase_output(phase: ContentPhase, lesson_code: str) -> dict[str, Any]:
    """Generate simulated phase output for testing.

    Returns structurally correct data matching phase schemas.
    """
    base: dict[str, Any] = {
        "phase": phase.value,
        "lesson_code": lesson_code,
        "status": "complete",
    }

    if phase == ContentPhase.OUTLINE:
        base["sections"] = [{"code": f"{lesson_code}.{i:02d}", "title": f"Section {i}"} for i in range(1, 21)]
        base["total_sections"] = 20

    elif phase == ContentPhase.EXPAND:
        base["expanded_sections"] = [
            {
                "code": f"{lesson_code}.{i:02d}",
                "content": f"Expanded content for section {i}",
                "word_count": 500,
            }
            for i in range(1, 21)
        ]

    elif phase == ContentPhase.COMPRESS:
        base["compressed_sections"] = [
            {
                "code": f"{lesson_code}.{i:02d}",
                "content": f"Compressed content for section {i}",
                "word_count": 350,
                "compression_ratio": 0.7,
            }
            for i in range(1, 21)
        ]

    elif phase == ContentPhase.VALIDATE:
        base["validation_results"] = {
            "overall_score": 3.5,
            "dimensions": {
                "clarity": 3.8,
                "accuracy": 4.0,
                "prerequisites": 3.2,
                "engagement": 3.5,
                "atomicity": 3.0,
            },
            "passed": True,
            "section_scores": [{"code": f"{lesson_code}.{i:02d}", "score": 3.5} for i in range(1, 21)],
        }

    elif phase == ContentPhase.VERIFY:
        base["verification"] = {
            "congruence_score": 0.95,
            "l1_pass": True,
            "l2_pass": True,
            "files_verified": 20,
            "files_expected": 20,
        }

    return base
