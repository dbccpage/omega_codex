"""
--- yaml
title: evolution
file_name: evolution.py
file_location: ~/anomalon/anomalon_kernel/application/services/evolution.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Education Engine (EE) - Physics education and Manim animations.

The Education Engine manages the content pipeline for educational content:
- Courses → Units → Lessons → Sections → Atoms
- Integration with triangle_atoms.py for Manim animations
- Epistemic quality scoring via War Engine

Content Pipeline Flow:
1. Load lesson/section definition (from database or file)
2. Generate content atoms for each section (7 types A-G)
3. Render Manim animations for visual proofs
4. Score epistemic quality via WE
5. Publish to content platforms

See ADR-034-001 for the full architecture specification.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from backend.education.pipeline import EducationPipelineExecutor
from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput
from backend.logging_config import get_logger

log = get_logger(__name__)


@dataclass
class AtomSpec:
    """Specification for a content atom.

    Attributes:
        atom_type: Type of atom (hook, visual_proof, mind_blow, etc.)
        atom_letter: Letter identifier (A-G)
        platform: Target platform (tiktok, youtube, etc.)
        duration_seconds: Expected duration
        script: Content script
        visual_notes: Notes for animation/visuals
    """

    atom_type: str
    atom_letter: str
    platform: str
    duration_seconds: int | None = None
    script: str | None = None
    visual_notes: str | None = None


# Standard atom types (A-G)
ATOM_TYPES = {
    "A": AtomSpec("hook", "A", "tiktok", 15),
    "B": AtomSpec("visual_proof", "B", "instagram_reel", 45),
    "C": AtomSpec("mind_blow", "C", "tiktok", 30),
    "D": AtomSpec("story", "D", "youtube", 180),
    "E": AtomSpec("challenge", "E", "instagram_carousel", 60),
    "F": AtomSpec("explainer", "F", "youtube", 480),
    "G": AtomSpec("thread", "G", "twitter", None),
}


class EducationEngine(Engine):
    """Education Engine - Physics courses and Manim animations.

    Manages the full content pipeline from lesson definition to published atoms.

    Supported tasks:
    - generate_atoms: Generate content atoms from a section definition
    - render_animation: Render a Manim animation for an atom
    - score_content: Score content for epistemic quality
    - publish_atom: Publish an atom to a platform

    Example:
        ee = EducationEngine(registry)
        result = await ee.process(EngineInput.create({
            "task": "generate_atoms",
            "section": {
                "title": "The Foundational Problem",
                "core_concept": "Circular definitions in physics",
            },
        }))
    """

    name = "education_engine"

    # Mapping of Manim scenes from triangle_atoms.py
    MANIM_SCENES = {
        "circular_definition": "CircularDefinition",
        "relational_flip": "RelationalFlip",
        "distinction_stages": "DistinctionStages",
        "triangle_inequality": "TriangleInequality",
        "path_vs_circuit": "PathVsCircuit",
    }

    async def process(self, input: EngineInput) -> EngineOutput:
        """Process an Education Engine request.

        Args:
            input: EngineInput with content dict containing:
                - task: The task to perform
                - Additional task-specific parameters

        Returns:
            EngineOutput with task-specific results.
        """
        if not isinstance(input.content, dict):
            return EngineOutput.failure(
                input.request_id,
                "Education Engine requires content to be a dict with 'task' key",
            )

        task = input.content.get("task")

        if task == "generate_atoms":
            return await self._generate_atoms(input)

        elif task == "render_animation":
            return await self._render_animation(input)

        elif task == "score_content":
            return await self._score_content(input)

        elif task == "get_manim_scenes":
            return EngineOutput(
                request_id=input.request_id,
                result={"scenes": list(self.MANIM_SCENES.keys())},
            )

        else:
            return EngineOutput.failure(
                input.request_id,
                f"Unknown task: {task}. Supported: generate_atoms, render_animation, score_content, get_manim_scenes",
            )

    async def _generate_atoms(self, input: EngineInput) -> EngineOutput:
        """Generate content atoms from a section definition.

        Delegates to EducationPipelineExecutor for actual content generation
        via the Monkey → Jester → Pedagogy → Cartographer pipeline.

        Args:
            input: EngineInput with lesson_code and optional output_dir.

        Returns:
            EngineOutput with generated content and pipeline progress.
        """
        lesson_code = input.content.get("lesson_code", "000")
        output_dir = input.content.get("output_dir", Path("pipeline_output"))
        section_codes = input.content.get("section_codes", [])

        # Event callback for pipeline events (logs to structlog)
        def event_callback(event_data: dict) -> None:
            log.info(
                "Pipeline event",
                event_type=event_data.get("type"),
                phase=event_data.get("phase_id"),
                agent=event_data.get("agent_code"),
            )

        # Create and run pipeline
        executor = EducationPipelineExecutor(
            lesson_code=lesson_code,
            output_dir=output_dir,
            section_codes=section_codes,
        )

        try:
            progress = executor.run_pipeline()
            return EngineOutput(
                request_id=input.request_id,
                result={
                    "lesson_code": lesson_code,
                    "progress": progress,
                    "status": "complete" if executor.is_complete() else "in_progress",
                },
            )
        except Exception as e:
            log.error("Pipeline execution failed", lesson_code=lesson_code, error=str(e))
            return EngineOutput.failure(
                input.request_id,
                f"Pipeline failed: {e}",
            )

    async def _render_animation(self, input: EngineInput) -> EngineOutput:
        """Render a Manim animation for an atom.

        Args:
            input: EngineInput with animation specification.

        Returns:
            EngineOutput with render status.
        """
        scene_key = input.content.get("scene")
        if scene_key not in self.MANIM_SCENES:
            return EngineOutput.failure(
                input.request_id,
                f"Unknown scene: {scene_key}. Available: {list(self.MANIM_SCENES.keys())}",
            )

        scene_class = self.MANIM_SCENES[scene_key]

        # TODO: Integrate with actual Manim rendering
        # For now, return stub response
        return EngineOutput(
            request_id=input.request_id,
            result={
                "status": "queued",
                "scene_class": scene_class,
                "message": f"Animation '{scene_class}' queued for rendering",
            },
        )

    async def _score_content(self, input: EngineInput) -> EngineOutput:
        """Score content for epistemic quality via War Engine.

        Args:
            input: EngineInput with content to score.

        Returns:
            EngineOutput with epistemic score.
        """
        text = input.content.get("text", "")
        if not text:
            return EngineOutput.failure(
                input.request_id,
                "No text provided for scoring",
            )

        # Call War Engine for epistemic scoring
        score = await self.get_epistemic_score(text)

        return EngineOutput(
            request_id=input.request_id,
            result={
                "score": score,
                "quality": "high" if score >= 0.7 else "medium" if score >= 0.5 else "low",
            },
            epistemic_score=score,
        )
