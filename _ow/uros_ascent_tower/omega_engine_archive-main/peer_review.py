"""
--- yaml
title: peer_review
file_name: peer_review.py
file_location: ~/anomalon/anomalon_kernel/application/services/research/peer_review.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Peer Review Orchestrator

Manages multi-department peer review workflows:
1. REVIEW_PLANNING - Assign departments and reviewers
2. DEPARTMENT_REVIEW - 9 parallel department reviews
3. SYNTHESIS - Aggregate feedback from all departments
4. AUTHOR_RESPONSE - Authors address reviewer comments
5. REVISION - Incorporate changes
6. FINAL_APPROVAL - Final sign-off

Supports parallel execution of department reviews.
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Any, Callable, Optional

from backend.logging_config import get_logger
from anomalon_kernel.application.services.research.phases import (
    PEER_REVIEW_PHASE_ORDER,
    UNIVERSITY_DEPARTMENTS,
    PeerReviewPhase,
)
from anomalon_kernel.application.services.sdlc.shared import MetricsCollector
from anomalon_kernel.application.services.sdlc.shared.state_machine import StateMachine

log = get_logger(__name__)


# State machine transitions for peer review
PEER_REVIEW_TRANSITIONS = {
    PeerReviewPhase.REVIEW_PLANNING: {
        "departments_assigned": PeerReviewPhase.DEPARTMENT_REVIEW,
    },
    PeerReviewPhase.DEPARTMENT_REVIEW: {
        "all_reviews_complete": PeerReviewPhase.SYNTHESIS,
    },
    PeerReviewPhase.SYNTHESIS: {
        "synthesis_complete": PeerReviewPhase.AUTHOR_RESPONSE,
    },
    PeerReviewPhase.AUTHOR_RESPONSE: {
        "response_submitted": PeerReviewPhase.REVISION,
    },
    PeerReviewPhase.REVISION: {
        "revision_complete": PeerReviewPhase.FINAL_APPROVAL,
    },
    PeerReviewPhase.FINAL_APPROVAL: {},  # Terminal state
}


@dataclass
class DepartmentReviewResult:
    """Result from a single department review."""

    department_code: str
    department_name: str
    reviewer_agent: str
    status: str = "pending"
    started_at: Optional[datetime] = None
    completed_at: Optional[datetime] = None
    duration_seconds: float = 0.0

    # Review outcomes
    approval_status: Optional[str] = None  # approved, concerns, rejected
    confidence_score: Optional[float] = None
    issues_identified: list[str] = field(default_factory=list)
    recommendations: list[str] = field(default_factory=list)
    detailed_feedback: Optional[str] = None

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "department_code": self.department_code,
            "department_name": self.department_name,
            "reviewer_agent": self.reviewer_agent,
            "status": self.status,
            "started_at": self.started_at.isoformat() if self.started_at else None,
            "completed_at": (self.completed_at.isoformat() if self.completed_at else None),
            "duration_seconds": self.duration_seconds,
            "approval_status": self.approval_status,
            "confidence_score": self.confidence_score,
            "issues_identified": self.issues_identified,
            "recommendations": self.recommendations,
        }


@dataclass
class PeerReviewState:
    """State for a peer review workflow."""

    project_id: str
    review_round: int = 1
    status: str = "pending"
    current_phase: PeerReviewPhase = PeerReviewPhase.REVIEW_PLANNING

    # Department tracking
    departments_assigned: list[str] = field(default_factory=list)
    department_results: dict[str, DepartmentReviewResult] = field(default_factory=dict)

    # Synthesis
    overall_recommendation: Optional[str] = None
    synthesis_report: dict[str, Any] = field(default_factory=dict)

    # Metrics
    issues_raised: int = 0
    issues_resolved: int = 0

    # Timestamps
    started_at: Optional[datetime] = None
    completed_at: Optional[datetime] = None

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "project_id": self.project_id,
            "review_round": self.review_round,
            "status": self.status,
            "current_phase": self.current_phase.value,
            "departments_assigned": self.departments_assigned,
            "department_results": {dept: result.to_dict() for dept, result in self.department_results.items()},
            "overall_recommendation": self.overall_recommendation,
            "issues_raised": self.issues_raised,
            "issues_resolved": self.issues_resolved,
            "started_at": self.started_at.isoformat() if self.started_at else None,
            "completed_at": (self.completed_at.isoformat() if self.completed_at else None),
        }


# Department to agent mapping
DEPARTMENT_REVIEWERS = {
    "MATH": "professor_gauss",
    "PHYS": "professor_feynman",
    "CS": "dr_turing",
    "PHIL": "professor_rawls",
    "STAT": "professor_bayesian",
    "ECON": "dr_nash",
    "PSYCH": "dr_kahneman",
    "BIO": "professor_darwin",
    "ENG": "professor_hilbert",
}


class PeerReviewOrchestrator:
    """
    Orchestrates multi-department peer review.

    Manages the review process including parallel department reviews,
    synthesis of feedback, and author response cycles.

    Usage:
        orchestrator = PeerReviewOrchestrator(
            project_id="PROJ-2025-001",
            output_dir=Path("./output/PROJ-2025-001/peer_review"),
            review_round=1,
        )

        # Set callbacks
        orchestrator.on_department_complete(
            lambda dept, result: print(f"{dept}: {result.approval_status}")
        )

        # Run the review
        result = await orchestrator.run(manuscript_path="manuscript.md")
    """

    def __init__(
        self,
        project_id: str,
        output_dir: Path,
        review_round: int = 1,
        departments: Optional[list[str]] = None,
    ):
        self.project_id = project_id
        self.output_dir = Path(output_dir)
        self.review_round = review_round
        self.departments = departments or UNIVERSITY_DEPARTMENTS

        # State machine
        self.state_machine = StateMachine(
            states=list(PeerReviewPhase),
            transitions=PEER_REVIEW_TRANSITIONS,
            initial_state=PeerReviewPhase.REVIEW_PLANNING,
        )

        # Metrics
        self.metrics = MetricsCollector(
            workflow_id=f"{project_id}-review-{review_round}",
            workflow_type="peer_review",
            phases_total=len(PEER_REVIEW_PHASE_ORDER),
        )

        # Review state
        self.state = PeerReviewState(
            project_id=project_id,
            review_round=review_round,
        )

        # Callbacks
        self._on_department_start: Optional[Callable[[str], None]] = None
        self._on_department_complete: Optional[Callable[[str, DepartmentReviewResult], None]] = None
        self._on_synthesis_complete: Optional[Callable[[dict], None]] = None

        # Agent invoker
        self._agent_invoker: Optional[Callable] = None

    def set_agent_invoker(self, invoker: Callable) -> "PeerReviewOrchestrator":
        """Set the agent invocation function."""
        self._agent_invoker = invoker
        return self

    def on_department_start(self, callback: Callable[[str], None]) -> "PeerReviewOrchestrator":
        """Set callback for department review start."""
        self._on_department_start = callback
        return self

    def on_department_complete(
        self, callback: Callable[[str, DepartmentReviewResult], None]
    ) -> "PeerReviewOrchestrator":
        """Set callback for department review completion."""
        self._on_department_complete = callback
        return self

    def on_synthesis_complete(self, callback: Callable[[dict], None]) -> "PeerReviewOrchestrator":
        """Set callback for synthesis completion."""
        self._on_synthesis_complete = callback
        return self

    def initialize(self) -> PeerReviewState:
        """Initialize the peer review workflow."""
        self.output_dir.mkdir(parents=True, exist_ok=True)

        self.state.status = "in_progress"
        self.state.started_at = datetime.utcnow()
        self.state.departments_assigned = self.departments.copy()

        # Initialize department results
        for dept in self.departments:
            reviewer = DEPARTMENT_REVIEWERS.get(dept, "generic_reviewer")
            self.state.department_results[dept] = DepartmentReviewResult(
                department_code=dept,
                department_name=self._get_department_name(dept),
                reviewer_agent=reviewer,
            )

        log.info(
            "Peer review initialized",
            project_id=self.project_id,
            review_round=self.review_round,
            departments=self.departments,
        )

        return self.state

    async def run_department_review(
        self,
        department_code: str,
        manuscript_data: dict[str, Any],
    ) -> DepartmentReviewResult:
        """
        Run a single department review.

        Args:
            department_code: The department code (e.g., "MATH")
            manuscript_data: The manuscript and context data

        Returns:
            DepartmentReviewResult with review outcomes
        """
        result = self.state.department_results[department_code]
        result.status = "in_progress"
        result.started_at = datetime.utcnow()

        if self._on_department_start:
            self._on_department_start(department_code)

        # model_tier=2: Mid-tier model (Claude Sonnet). Tier 1=Haiku, Tier 2=Sonnet, Tier 3=Opus.
        self.metrics.start_phase(
            f"dept_review_{department_code}",
            result.reviewer_agent,
            model_tier=2,
        )

        try:
            if self._agent_invoker:
                agent_result = await self._agent_invoker(
                    agent_code=result.reviewer_agent,
                    phase_id=f"dept_review_{department_code}",
                    inputs={
                        "manuscript": manuscript_data,
                        "department": department_code,
                        "review_criteria": self._get_department_criteria(department_code),
                    },
                    output_file=f"review_{department_code.lower()}.json",
                    timeout=600,
                )

                # Extract results
                result.approval_status = agent_result.get("approval_status", "pending")
                result.confidence_score = agent_result.get("confidence_score")
                result.issues_identified = agent_result.get("issues", [])
                result.recommendations = agent_result.get("recommendations", [])
                result.detailed_feedback = agent_result.get("feedback")

                # Track metrics
                self.metrics.record_tokens(
                    f"dept_review_{department_code}",
                    input_tokens=agent_result.get("tokens_input", 0),
                    output_tokens=agent_result.get("tokens_output", 0),
                )

                for _ in result.issues_identified:
                    self.state.issues_raised += 1
                    self.metrics.record_issue(f"dept_review_{department_code}")

            result.status = "completed"
            result.completed_at = datetime.utcnow()
            result.duration_seconds = (result.completed_at - result.started_at).total_seconds()

        except Exception as e:
            log.error(
                "Department review failed",
                department=department_code,
                error=str(e),
            )
            result.status = "failed"
            result.completed_at = datetime.utcnow()

        self.metrics.complete_phase(
            f"dept_review_{department_code}",
            status=result.status,
        )

        if self._on_department_complete:
            self._on_department_complete(department_code, result)

        return result

    async def run_parallel_reviews(
        self,
        manuscript_data: dict[str, Any],
    ) -> dict[str, DepartmentReviewResult]:
        """
        Run all department reviews in parallel.

        Args:
            manuscript_data: The manuscript and context data

        Returns:
            Dictionary of department results
        """
        log.info(
            "Starting parallel department reviews",
            project_id=self.project_id,
            department_count=len(self.departments),
        )

        # Create tasks for all departments using TaskGroup
        # STORY-024-005: TaskGroup provides structured concurrency
        async with asyncio.TaskGroup() as tg:
            for dept in self.departments:
                tg.create_task(self.run_department_review(dept, manuscript_data))

        # Transition state machine
        self.state_machine.transition("all_reviews_complete")

        return self.state.department_results

    async def run_synthesis(self) -> dict[str, Any]:
        """
        Synthesize feedback from all department reviews.

        Returns:
            Synthesis report with aggregated recommendations
        """
        self.metrics.start_phase("synthesis", "dean_noether", model_tier=2)

        # Aggregate results
        approvals = []
        concerns = []
        rejections = []
        all_issues = []
        all_recommendations = []

        for dept, result in self.state.department_results.items():
            if result.approval_status == "approved":
                approvals.append(dept)
            elif result.approval_status == "concerns":
                concerns.append(dept)
            elif result.approval_status == "rejected":
                rejections.append(dept)

            all_issues.extend([{"department": dept, "issue": issue} for issue in result.issues_identified])
            all_recommendations.extend([{"department": dept, "rec": rec} for rec in result.recommendations])

        # Determine overall recommendation
        if rejections:
            self.state.overall_recommendation = "major_revision"
        elif len(concerns) > len(approvals):
            self.state.overall_recommendation = "minor_revision"
        else:
            self.state.overall_recommendation = "accept"

        # Build synthesis report
        self.state.synthesis_report = {
            "department_approvals": approvals,
            "department_concerns": concerns,
            "department_rejections": rejections,
            "total_issues": len(all_issues),
            "issues_by_department": self._group_by_department(all_issues, "issue"),
            "recommendations_by_department": self._group_by_department(all_recommendations, "rec"),
            "overall_recommendation": self.state.overall_recommendation,
            "generated_at": datetime.utcnow().isoformat(),
        }

        self.metrics.complete_phase("synthesis", status="completed")

        # Transition state machine
        self.state_machine.transition("synthesis_complete")

        if self._on_synthesis_complete:
            self._on_synthesis_complete(self.state.synthesis_report)

        log.info(
            "Synthesis complete",
            project_id=self.project_id,
            recommendation=self.state.overall_recommendation,
            issues_count=len(all_issues),
        )

        return self.state.synthesis_report

    async def run(
        self,
        manuscript_data: dict[str, Any],
    ) -> PeerReviewState:
        """
        Run the complete peer review workflow.

        Args:
            manuscript_data: The manuscript and context data

        Returns:
            Final peer review state
        """
        log.info("Starting peer review", project_id=self.project_id)

        try:
            # Phase 1: Planning (already done in initialize)
            self.state_machine.transition("departments_assigned")

            # Phase 2: Parallel department reviews
            await self.run_parallel_reviews(manuscript_data)

            # Phase 3: Synthesis
            await self.run_synthesis()

            # Remaining phases (author response, revision, final approval)
            # would be triggered by external events/human interaction

            self.state.status = "awaiting_response"

            log.info(
                "Peer review awaiting author response",
                project_id=self.project_id,
                recommendation=self.state.overall_recommendation,
            )

        except Exception as e:
            log.error(
                "Peer review failed",
                project_id=self.project_id,
                error=str(e),
            )
            self.state.status = "failed"

        return self.state

    def _get_department_name(self, code: str) -> str:
        """Get full department name from code."""
        names = {
            "MATH": "Mathematics",
            "PHYS": "Physics",
            "CS": "Computer Science",
            "PHIL": "Philosophy",
            "STAT": "Statistics",
            "ECON": "Economics",
            "PSYCH": "Psychology",
            "BIO": "Biology",
            "ENG": "Engineering",
        }
        return names.get(code, code)

    def _get_department_criteria(self, code: str) -> dict[str, Any]:
        """Get review criteria for a department."""
        # Department weights reflect relevance to the primary domain (STEM research).
        # 1.0 = core quantitative departments (MATH, PHYS, CS, STAT)
        # 0.8-0.9 = supporting departments with strong methodological overlap
        # 0.6 = peripheral departments with occasional relevance
        # 0.5 = default for unknown departments (minimal influence)
        criteria = {
            "MATH": {
                "focus": ["mathematical_rigor", "proof_validity", "notation_clarity"],
                "weight": 1.0,
            },
            "PHYS": {
                "focus": ["physical_plausibility", "units_consistency", "experimental_design"],
                "weight": 1.0,
            },
            "CS": {
                "focus": ["algorithm_correctness", "computational_complexity", "reproducibility"],
                "weight": 1.0,
            },
            "PHIL": {
                "focus": ["logical_consistency", "ethical_implications", "epistemological_grounding"],
                "weight": 0.8,
            },
            "STAT": {
                "focus": ["statistical_validity", "sample_size", "hypothesis_testing"],
                "weight": 1.0,
            },
            "ECON": {
                "focus": ["economic_assumptions", "market_dynamics", "utility_modeling"],
                "weight": 0.8,
            },
            "PSYCH": {
                "focus": ["cognitive_factors", "behavioral_assumptions", "bias_awareness"],
                "weight": 0.8,
            },
            "BIO": {
                "focus": ["biological_plausibility", "evolutionary_context", "ecological_validity"],
                "weight": 0.6,
            },
            "ENG": {
                "focus": ["practical_applicability", "system_design", "implementation_feasibility"],
                "weight": 0.9,
            },
        }
        return criteria.get(code, {"focus": ["general_quality"], "weight": 0.5})

    def _group_by_department(self, items: list[dict], value_key: str) -> dict[str, list[str]]:
        """Group items by department."""
        grouped: dict[str, list[str]] = {}
        for item in items:
            dept = item["department"]
            if dept not in grouped:
                grouped[dept] = []
            grouped[dept].append(item[value_key])
        return grouped

    def get_review_summary(self) -> dict[str, Any]:
        """Get a summary of peer review progress."""
        completed = sum(1 for r in self.state.department_results.values() if r.status == "completed")

        return {
            "project_id": self.project_id,
            "review_round": self.review_round,
            "status": self.state.status,
            "current_phase": self.state.current_phase.value,
            "departments_total": len(self.departments),
            "departments_completed": completed,
            "progress_percent": (int((completed / len(self.departments)) * 100) if self.departments else 0),
            "overall_recommendation": self.state.overall_recommendation,
            "issues_raised": self.state.issues_raised,
            "metrics": self.metrics.get_summary(),
        }
