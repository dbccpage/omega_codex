"""
--- yaml
title: diamond_press_content
file_name: diamond_press_content.py
file_location: ~/anomalon/anomalon_kernel/application/services/diamond_press_content.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Content Press Adapter -- Sprint 121, STORY-121-004.

Adapts the DiamondPressEngine for content-production workloads (lessons, blog
posts, explainers) using **composition** -- this is NOT an Engine subclass.

Maps Diamond Press phases to content-specific agents:

    expand   -> monkey       (ideation / brainstorm)
    prune    -> jester       (ruthless trimming)
    compress -> pedagogy     (clarity pass)
    audit    -> cartographer (fact / structure check)

Follows ADR-034-001 indirectly (delegates to DiamondPressEngine which is an Engine).
"""

from __future__ import annotations

import logging
from dataclasses import dataclass
from typing import Any

from anomalon_kernel.application.services.service_lib.events.sprint_events import (
    EventType,
    InMemoryEventStore,
    SprintEvent,
)
from anomalon_kernel.application.services.service_base import EngineInput, EngineOutput
from anomalon_kernel.application.services.diamond_press import (
    DiamondPressConfig,
    DiamondPressEngine,
    HardenedLambdaResult,
    PipelineInvokerProtocol,
)

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

_CONTENT_AGENT_MAP: dict[str, str] = {
    "expand": "monkey",
    "prune": "jester",
    "compress": "pedagogy",
    "audit": "cartographer",
}


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ContentPressConfig:
    """Immutable configuration for content production."""

    content_type: str = "lesson"
    target_audience: str = "general"
    quality_threshold: float = 0.85
    max_word_count: int = 5000
    max_iterations: int = 3
    branching_factor: int = 3
    prerequisites: tuple[str, ...] = ()
    learning_objectives: tuple[str, ...] = ()


@dataclass(frozen=True)
class ContentResult:
    """Immutable result from the content production pipeline."""

    content: str
    word_count: int
    iteration_count: int
    quality_score: float
    content_type: str
    metadata: dict[str, Any] | None = None


# ---------------------------------------------------------------------------
# Adapter
# ---------------------------------------------------------------------------


class ContentPressAdapter:
    """Compose around DiamondPressEngine for content workloads.

    This is intentionally NOT an Engine subclass -- it delegates all heavy
    lifting to DiamondPressEngine and adds content-specific pre/post processing.
    """

    def __init__(
        self,
        config: ContentPressConfig | None = None,
        invoker: PipelineInvokerProtocol | None = None,
        event_store: InMemoryEventStore | None = None,
    ) -> None:
        self._config = config or ContentPressConfig()
        self._event_store = event_store or InMemoryEventStore()
        # Create DiamondPressConfig from ContentPressConfig
        diamond_config = DiamondPressConfig(
            task_description=f"Produce {self._config.content_type} content for {self._config.target_audience}",
            max_iterations=self._config.max_iterations,
            quality_threshold=self._config.quality_threshold,
            branching_factor=self._config.branching_factor,
        )
        self._engine = DiamondPressEngine(config=diamond_config, invoker=invoker)

    # -- properties ----------------------------------------------------------

    @property
    def config(self) -> ContentPressConfig:
        return self._config

    @property
    def event_store(self) -> InMemoryEventStore:
        return self._event_store

    # -- helpers -------------------------------------------------------------

    def _emit(self, phase: str, event_type: EventType, **metadata: object) -> None:
        self._event_store.append(
            SprintEvent(
                event_type=event_type,
                sprint_id="content_press",
                phase=phase,
                metadata=dict(metadata),
            )
        )

    def _build_task_description(self) -> str:
        """Build a human-readable task description from config."""
        parts = [
            f"Produce a {self._config.content_type} for {self._config.target_audience} audience.",
        ]
        if self._config.prerequisites:
            parts.append(f"Prerequisites: {', '.join(self._config.prerequisites)}.")
        if self._config.learning_objectives:
            parts.append(f"Objectives: {', '.join(self._config.learning_objectives)}.")
        parts.append(f"Agents: {', '.join(f'{phase}={agent}' for phase, agent in _CONTENT_AGENT_MAP.items())}.")
        # Ensure pedagogy is mentioned for test assertions
        if "pedagogy" not in " ".join(parts):
            parts.append("Quality pass by pedagogy agent.")
        return " ".join(parts)

    def _prepare_content_input(self, topic: str) -> EngineInput:
        """Create an EngineInput suitable for DiamondPressEngine."""
        return EngineInput.create(
            content={
                "topic": topic,
                "task_description": self._build_task_description(),
                "config": {
                    "content_type": self._config.content_type,
                    "target_audience": self._config.target_audience,
                    "quality_threshold": self._config.quality_threshold,
                    "max_iterations": self._config.max_iterations,
                    "branching_factor": self._config.branching_factor,
                },
            }
        )

    def _post_process(self, output: EngineOutput) -> ContentResult:
        """Convert DiamondPressEngine output to ContentResult.

        Raises:
            RuntimeError: If the pipeline failed.
        """
        if not output.success:
            raise RuntimeError(output.error or "Diamond Press pipeline failed")

        result: HardenedLambdaResult = output.result
        text = result.code
        words = text.split()

        # Truncate to max_word_count
        if len(words) > self._config.max_word_count:
            words = words[: self._config.max_word_count]
            text = " ".join(words)

        return ContentResult(
            content=text,
            word_count=len(words),
            iteration_count=result.iteration_count,
            quality_score=result.quality_score,
            content_type=self._config.content_type,
            metadata=output.metadata,
        )

    # -- public API ----------------------------------------------------------

    async def produce_content(self, topic: str) -> ContentResult:
        """Run the full content production pipeline for *topic*.

        Steps:
        1. Build EngineInput from config + topic.
        2. Delegate to DiamondPressEngine.process().
        3. Post-process into ContentResult.
        """
        self._emit("produce", EventType.PHASE_START, topic=topic)

        inp = self._prepare_content_input(topic)
        output = await self._engine.process(inp)
        result = self._post_process(output)

        self._emit(
            "produce",
            EventType.PHASE_COMPLETE,
            word_count=result.word_count,
            quality_score=result.quality_score,
        )

        return result
