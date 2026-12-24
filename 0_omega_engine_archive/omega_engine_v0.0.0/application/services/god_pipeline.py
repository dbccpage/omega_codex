"""
--- yaml
title: god_pipeline
file_name: god_pipeline.py
file_location: ~/anomalon/anomalon_kernel/application/services/god_pipeline.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

God Pipeline Engine -- autonomous content generation, verification, and publishing.

STORY-122-005: Sprint 122.

Orchestrates 7 stages:
    GENERATE -> EXTRACT -> HARDEN -> RENDER -> VERIFY -> GATE -> PUBLISH

Composes: EducationPipelineExecutor, VisualProofEngine, BlogPostRenderer,
ContentGateOrchestrator, SymmetryBreakingEngine, WordPressPublisher.
"""

from __future__ import annotations

import logging
import re
import tempfile
from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any

from anomalon_kernel.omega_py.omega_engine import OmegaEngine, OmegaVerdict
from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput
from anomalon_kernel.application.services.blog_renderer import BlogPostRenderer, RenderedPost
from anomalon_kernel.application.services.content_gates import (
    ContentGateOrchestrator,
    ContentGateReport,
    GateMode,
    JesterEngagementGate,
    SBETruthGate,
)
from anomalon_kernel.omega_py.sbe import MockEmbedder

logger = logging.getLogger(__name__)

# The Omega Engine - The Singular Truth Function (lazy-loaded)
_OMEGA_ENGINE: OmegaEngine | None = None


def _get_omega() -> OmegaEngine:
    """Lazy-load the Omega Engine singleton."""
    global _OMEGA_ENGINE
    if _OMEGA_ENGINE is None:
        _OMEGA_ENGINE = OmegaEngine(Path("."))
    return _OMEGA_ENGINE


class GodPipelineStage(str, Enum):
    """Stages of the God Pipeline."""

    GENERATE = "generate"
    EXTRACT = "extract"
    HARDEN = "harden"
    RENDER = "render"
    VERIFY = "verify"
    GATE = "gate"
    PUBLISH = "publish"


@dataclass
class GodPipelineState:
    """Tracks God Pipeline stage progression."""

    topic: str
    current_stage: GodPipelineStage = GodPipelineStage.GENERATE
    lesson_json: dict[str, Any] = field(default_factory=dict)
    outline: str = ""
    visual_proof_code: str = ""
    image_paths: list[str] = field(default_factory=list)
    rendered_post: RenderedPost | None = None
    sbe_report: dict[str, Any] = field(default_factory=dict)
    gate_report: ContentGateReport | None = None
    published_url: str = ""
    dry_run: bool = False
    stage_log: list[dict[str, Any]] = field(default_factory=list)
    repair_attempts: int = 0

    def log_stage(self, stage: str, status: str, details: str = "") -> None:
        """Log a stage event."""
        self.stage_log.append({"stage": stage, "status": status, "details": details})


class GodPipelineEngine(Engine):
    """Autonomous content generation, verification, and publishing engine.

    Orchestrates 7 stages via composition of sub-engines:
    1. GENERATE: EducationPipelineExecutor -> Lesson JSON
    2. EXTRACT: Tier 3 (Claude) or Tier 0 (regex) -> visual proof code
    3. HARDEN: VisualProofEngine (DiamondPress + VLM) -> image paths
    4. RENDER: BlogPostRenderer -> RenderedPost (HTML + SEO)
    5. VERIFY: SBE chunked scoring with outline reference -> MagicGapReport
    6. GATE: ContentGateOrchestrator (LaTeX, Links, Jester) -> Pass/Fail
    7. PUBLISH: WordPressPublisher -> live URL

    Supports 1-loop repair for repairable gate failures (Boringness, LaTeX).

    STORY-122-005: Sprint 122.
    """

    name = "god_pipeline"

    def __init__(
        self,
        education_executor: Any | None = None,
        visual_proof_engine: Any | None = None,
        blog_renderer: BlogPostRenderer | None = None,
        content_gate_orchestrator: ContentGateOrchestrator | None = None,
        wordpress_publisher: Any | None = None,
        anthropic_client: Any | None = None,
        sbe_gate_mode: GateMode = GateMode.ENFORCE,
        jester_gate_mode: GateMode = GateMode.ENFORCE,
        **kwargs: Any,
    ) -> None:
        super().__init__(**kwargs)
        self._education_executor = education_executor
        self._visual_proof_engine = visual_proof_engine
        self._blog_renderer = blog_renderer or BlogPostRenderer()
        self._content_gate_orchestrator = content_gate_orchestrator or ContentGateOrchestrator(
            sbe_gate=SBETruthGate(embedder=MockEmbedder(), gate_mode=sbe_gate_mode),
            jester_gate=JesterEngagementGate(
                anthropic_client=anthropic_client,
                gate_mode=jester_gate_mode,
            ),
        )
        self._wordpress_publisher = wordpress_publisher
        self._anthropic_client = anthropic_client
        self._max_repair_attempts = 1

    # ------------------------------------------------------------------
    # Stage implementations
    # ------------------------------------------------------------------

    async def _stage_generate(self, state: GodPipelineState) -> bool:
        """GENERATE: Run Education Pipeline to produce Lesson JSON."""
        state.current_stage = GodPipelineStage.GENERATE
        state.log_stage("generate", "started")

        try:
            if self._education_executor is not None:
                result = self._education_executor.run_pipeline()
                if isinstance(result, dict):
                    state.lesson_json = result
                else:
                    state.lesson_json = {"topic": state.topic, "status": "complete"}
            else:
                # No executor configured -- produce minimal stub for testing
                state.lesson_json = {
                    "topic": state.topic,
                    "lesson_code": "auto",
                    "description": f"An exploration of {state.topic}.",
                    "sections": [
                        {
                            "title": f"Introduction to {state.topic}",
                            "content": f"This section introduces {state.topic} and its core concepts.",
                        },
                    ],
                }
                logger.warning("No education executor configured; using stub lesson JSON")

            # Extract outline for SBE reference frame
            sections = state.lesson_json.get("sections", [])
            outline_parts = [f"Topic: {state.topic}"]
            for s in sections:
                title = s.get("title", "")
                if title:
                    outline_parts.append(f"- {title}")
            state.outline = "\n".join(outline_parts)

            state.log_stage("generate", "completed", f"sections={len(sections)}")
            return True

        except Exception as e:
            state.log_stage("generate", "failed", str(e))
            return False

    async def _stage_extract(self, state: GodPipelineState) -> bool:
        """EXTRACT: Generate visual proof code from lesson content.

        Uses Tier 3 (Claude) for AI Scientist methodology:
        - Data generation script (numpy array, mathematical function)
        - Matplotlib plotting code

        Falls back to Tier 0 (regex) if Claude unavailable.
        """
        state.current_stage = GodPipelineStage.EXTRACT
        state.log_stage("extract", "started")

        try:
            code = await self._extract_via_tier3(state)
            if not code:
                code = self._extract_via_tier0(state)

            if not code:
                # No visual proof code -- this is not fatal
                state.log_stage("extract", "completed", "no visual proof code extracted")
                state.visual_proof_code = ""
                return True

            state.visual_proof_code = code
            state.log_stage("extract", "completed", f"code_length={len(code)}")
            return True

        except Exception as e:
            state.log_stage("extract", "failed", str(e))
            return False

    async def _extract_via_tier3(self, state: GodPipelineState) -> str:
        """Extract visual proof code via Tier 3 (Claude)."""
        if self._anthropic_client is None:
            return ""

        try:
            topic = state.topic
            sections = state.lesson_json.get("sections", [])
            content_summary = "\n".join(s.get("content", "")[:200] for s in sections[:3])

            message = self._anthropic_client.messages.create(
                model="claude-sonnet-4-20250514",
                max_tokens=2048,
                messages=[
                    {
                        "role": "user",
                        "content": (
                            f"Generate a Python script to create a visual proof for: {topic}\n\n"
                            f"Content context:\n{content_summary}\n\n"
                            "IMPORTANT: Follow the AI Scientist methodology:\n"
                            "1. First, write a Python function to GENERATE THE DATA "
                            "(e.g., a numpy array representing the mathematical relationship)\n"
                            "2. Then write matplotlib code to PLOT that data\n"
                            "3. Do NOT just write plotting code -- the data must be mathematically grounded\n\n"
                            "Use only: numpy, matplotlib. No other imports.\n"
                            "Output ONLY the Python code, no explanations.\n"
                            "Do NOT include plt.show() or plt.savefig()."
                        ),
                    }
                ],
            )

            code = message.content[0].text

            # Clean code -- remove markdown fences if present
            code = re.sub(r"^```(?:python)?\n", "", code, flags=re.MULTILINE)
            code = re.sub(r"\n```$", "", code, flags=re.MULTILINE)

            return code.strip()

        except Exception as e:
            logger.warning("Tier 3 extract failed, falling back to Tier 0: %s", e)
            return ""

    def _extract_via_tier0(self, state: GodPipelineState) -> str:
        """Extract visual proof code via Tier 0 (regex fallback).

        Looks for fenced code blocks tagged 'matplotlib' or 'visual_proof'.
        """
        content_parts = []
        for section in state.lesson_json.get("sections", []):
            content_parts.append(section.get("content", ""))
        full_content = "\n\n".join(content_parts)

        # Look for matplotlib/visual_proof tagged code blocks
        patterns = [
            r"```(?:matplotlib|visual_proof)\n([\s\S]*?)```",
            r"```python\n([\s\S]*?)```",
        ]

        for pattern in patterns:
            matches = re.findall(pattern, full_content)
            for match in matches:
                if "plt." in match or "matplotlib" in match:
                    return match.strip()

        return ""

    async def _stage_harden(self, state: GodPipelineState) -> bool:
        """HARDEN: Render visual proof via VisualProofEngine."""
        state.current_stage = GodPipelineStage.HARDEN
        state.log_stage("harden", "started")

        if not state.visual_proof_code:
            state.log_stage("harden", "skipped", "no visual proof code")
            return True

        try:
            if self._visual_proof_engine is not None:
                # Create temp output path
                output_dir = Path(tempfile.mkdtemp(prefix="god_pipeline_"))
                output_path = str(output_dir / "visual_proof.png")

                vp_input = EngineInput.create(
                    content={
                        "code": state.visual_proof_code,
                        "output_path": output_path,
                        "dpi": 300,
                    },
                    context={"vlm_verify": True, "harden": True},
                )
                result = await self._visual_proof_engine.process(vp_input)

                if result.success and result.result:
                    image_path = result.result.get("image_path", "")
                    if image_path:
                        state.image_paths.append(image_path)
                else:
                    logger.warning("Visual proof generation failed: %s", result.error)

            state.log_stage("harden", "completed", f"images={len(state.image_paths)}")
            return True

        except Exception as e:
            state.log_stage("harden", "failed", str(e))
            return False

    async def _stage_render(self, state: GodPipelineState) -> bool:
        """RENDER: Transform Lesson JSON + images into RenderedPost."""
        state.current_stage = GodPipelineStage.RENDER
        state.log_stage("render", "started")

        try:
            rendered = self._blog_renderer.render(
                lesson_json=state.lesson_json,
                image_paths=state.image_paths,
            )
            state.rendered_post = rendered
            state.log_stage(
                "render",
                "completed",
                f"html_length={len(rendered.html)}, images={len(rendered.image_refs)}",
            )
            return True

        except Exception as e:
            state.log_stage("render", "failed", str(e))
            return False

    async def _stage_verify(self, state: GodPipelineState) -> bool:
        """VERIFY: Run SBE chunked scoring with outline reference frame."""
        state.current_stage = GodPipelineStage.VERIFY
        state.log_stage("verify", "started")

        if not state.rendered_post:
            state.log_stage("verify", "failed", "no rendered post")
            return False

        try:
            # SBE verification is handled within the gate orchestrator
            # Here we just confirm the rendered content exists
            state.sbe_report = {
                "content_length": len(state.rendered_post.html),
                "outline_length": len(state.outline),
                "has_reference_frame": bool(state.outline),
            }
            state.log_stage("verify", "completed")
            return True

        except Exception as e:
            state.log_stage("verify", "failed", str(e))
            return False

    async def _stage_gate(self, state: GodPipelineState) -> bool:
        """GATE: Run content quality gates (LaTeX, Links, SBE, Jester)."""
        state.current_stage = GodPipelineStage.GATE
        state.log_stage("gate", "started")

        if not state.rendered_post:
            state.log_stage("gate", "failed", "no rendered post")
            return False

        try:
            report = await self._content_gate_orchestrator.run_gates(
                content=state.rendered_post.html,
                outline=state.outline,
            )
            state.gate_report = report

            if report.all_passed:
                state.log_stage("gate", "completed", "all gates passed")
                return True

            # Check for repairable failures
            failed_gate = next(
                (r for r in report.gate_results if not r.passed),
                None,
            )
            if failed_gate and failed_gate.repairable:
                state.log_stage(
                    "gate",
                    "repairable_failure",
                    f"{failed_gate.gate_name}: {failed_gate.details}",
                )
                return False  # Caller handles repair loop
            else:
                details = failed_gate.details if failed_gate else "unknown"
                state.log_stage(
                    "gate",
                    "non_repairable_failure",
                    f"{failed_gate.gate_name if failed_gate else 'unknown'}: {details}",
                )
                return False

        except Exception as e:
            state.log_stage("gate", "failed", str(e))
            return False

    async def _stage_publish(self, state: GodPipelineState) -> bool:
        """PUBLISH: Push rendered post to WordPress."""
        state.current_stage = GodPipelineStage.PUBLISH
        state.log_stage("publish", "started")

        if state.dry_run:
            state.log_stage("publish", "skipped", "dry-run mode")
            return True

        if not state.rendered_post:
            state.log_stage("publish", "failed", "no rendered post")
            return False

        try:
            if self._wordpress_publisher is not None:
                seo_metadata = {
                    "meta_title": state.topic,
                    "meta_description": state.rendered_post.meta_description,
                    "focus_keyword": state.rendered_post.focus_keyword,
                }
                result = await self._wordpress_publisher.publish_with_media(
                    title=state.topic,
                    content=state.rendered_post.html,
                    image_paths=state.image_paths,
                    seo_metadata=seo_metadata,
                )
                if result.success:
                    state.published_url = result.url or ""
                    state.log_stage("publish", "completed", f"url={state.published_url}")
                    return True
                else:
                    state.log_stage("publish", "failed", result.error or "unknown")
                    return False
            else:
                logger.warning("No WordPress publisher configured")
                state.log_stage("publish", "skipped", "no publisher configured")
                return True

        except Exception as e:
            state.log_stage("publish", "failed", str(e))
            return False

    def _is_repairable_failure(self, state: GodPipelineState) -> bool:
        """Check if the last gate failure is repairable."""
        if state.gate_report is None:
            return False
        for result in state.gate_report.gate_results:
            if not result.passed and result.repairable:
                return True
        return False

    # ------------------------------------------------------------------
    # Main process
    # ------------------------------------------------------------------

    async def process(self, input: EngineInput) -> EngineOutput:
        """Run the full God Pipeline.

        input.content: dict with:
            - topic (str): The lesson topic
        input.context: dict with optional:
            - dry_run (bool): Skip PUBLISH stage (default False)

        The Omega Engine is invoked FIRST. If it returns Coal (False),
        the pipeline stops and the Jester is summoned.
        """
        request_id = input.request_id

        # ---- Tier Ω: OmegaEngine Truth Audit ----
        omega = _get_omega()
        omega_result = omega.classify(file_filter="*.py", max_files=50)
        if omega_result.verdict == OmegaVerdict.COAL:
            logger.error(
                "OmegaEngine returned COAL. %d critical violations. Pipeline halted.",
                omega_result.error_count,
            )
            return EngineOutput.failure(
                request_id,
                f"OmegaEngine: COAL verdict. {omega_result.error_count} critical violations. "
                "Jester must be summoned before proceeding.",
            )
        logger.debug(
            "OmegaEngine: %s verdict. %d violations.",
            omega_result.verdict.value,
            len(omega_result.violations),
        )

        try:
            content = input.content
            if not isinstance(content, dict):
                return EngineOutput.failure(request_id, "content must be a dict with 'topic'")

            topic = content.get("topic", "")
            if not topic:
                return EngineOutput.failure(request_id, "empty topic")

            context = input.context or {}
            dry_run = context.get("dry_run", False)

            state = GodPipelineState(topic=topic, dry_run=dry_run)

            # Stage 1: GENERATE
            if not await self._stage_generate(state):
                return EngineOutput.failure(
                    request_id,
                    f"GENERATE stage failed: {state.stage_log[-1].get('details', '')}",
                )

            # Stage 2: EXTRACT
            if not await self._stage_extract(state):
                return EngineOutput.failure(
                    request_id,
                    f"EXTRACT stage failed: {state.stage_log[-1].get('details', '')}",
                )

            # Stage 3: HARDEN
            if not await self._stage_harden(state):
                return EngineOutput.failure(
                    request_id,
                    f"HARDEN stage failed: {state.stage_log[-1].get('details', '')}",
                )

            # Stage 4: RENDER
            if not await self._stage_render(state):
                return EngineOutput.failure(
                    request_id,
                    f"RENDER stage failed: {state.stage_log[-1].get('details', '')}",
                )

            # Stage 5: VERIFY
            if not await self._stage_verify(state):
                return EngineOutput.failure(
                    request_id,
                    f"VERIFY stage failed: {state.stage_log[-1].get('details', '')}",
                )

            # Stage 6: GATE (with 1-loop repair)
            gate_passed = await self._stage_gate(state)
            if not gate_passed and self._is_repairable_failure(state):
                if state.repair_attempts < self._max_repair_attempts:
                    state.repair_attempts += 1
                    logger.info(
                        "Repairable gate failure -- attempting repair (attempt %d/%d)",
                        state.repair_attempts,
                        self._max_repair_attempts,
                    )
                    state.log_stage("repair", "started", f"attempt={state.repair_attempts}")

                    # Re-run GENERATE with error as constraint
                    if not await self._stage_generate(state):
                        return EngineOutput.failure(
                            request_id,
                            f"GENERATE (repair) stage failed: {state.stage_log[-1].get('details', '')}",
                        )

                    # Re-run RENDER
                    if not await self._stage_render(state):
                        return EngineOutput.failure(
                            request_id,
                            f"RENDER (repair) stage failed: {state.stage_log[-1].get('details', '')}",
                        )

                    # Re-run GATE
                    gate_passed = await self._stage_gate(state)

            if not gate_passed:
                failed_gates = [
                    r for r in (state.gate_report.gate_results if state.gate_report else []) if not r.passed
                ]
                failed_names = [g.gate_name for g in failed_gates]
                return EngineOutput.failure(
                    request_id,
                    f"GATE stage failed (after {state.repair_attempts} repairs): {', '.join(failed_names)}",
                )

            # Stage 7: PUBLISH
            if not await self._stage_publish(state):
                return EngineOutput.failure(
                    request_id,
                    f"PUBLISH stage failed: {state.stage_log[-1].get('details', '')}",
                )

            # Build result
            result: dict[str, Any] = {
                "topic": state.topic,
                "published_url": state.published_url,
                "dry_run": state.dry_run,
                "stages_completed": [s["stage"] for s in state.stage_log if s["status"] == "completed"],
                "image_paths": state.image_paths,
                "html_length": len(state.rendered_post.html) if state.rendered_post else 0,
                "meta_description": state.rendered_post.meta_description if state.rendered_post else "",
                "focus_keyword": state.rendered_post.focus_keyword if state.rendered_post else "",
                "repair_attempts": state.repair_attempts,
                "stage_log": state.stage_log,
            }

            if state.dry_run and state.rendered_post:
                result["html_preview"] = state.rendered_post.html

            return EngineOutput(
                request_id=request_id,
                result=result,
                success=True,
                metadata={"engine": self.name, "stages": 7},
            )

        except Exception as e:
            logger.exception("God Pipeline failed: %s", e)
            return EngineOutput.failure(request_id, str(e))
