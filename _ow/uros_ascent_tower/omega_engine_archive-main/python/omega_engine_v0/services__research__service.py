"""
--- yaml
title: service
file_name: service.py
file_location: ~/anomalon/anomalon_kernel/application/services/research/service.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Research Lifecycle Service

High-level service for managing research project lifecycle:
- Project creation and management
- Construction orchestration
- Peer review coordination
- Progress tracking and reporting

Uses the cognitive_warfare database for all research data.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime
from pathlib import Path
from typing import Any, Optional

from sqlalchemy.orm import Session

from backend.logging_config import get_logger
from anomalon_kernel.application.services.research.construction import ResearchConstructionOrchestrator
from anomalon_kernel.application.services.research.faculty_roster import FacultyRoster, FacultyRosterLoader
from anomalon_kernel.application.services.research.models import (
    DepartmentReview,
    PeerReview,
    ResearchArtifact,
    ResearchIssue,
    ResearchPhase,
    ResearchProject,
)
from anomalon_kernel.application.services.research.peer_review import PeerReviewOrchestrator
from anomalon_kernel.application.services.research.phases import (
    UNIVERSITY_DEPARTMENTS,
    ResearchConstructionPhase,
)

log = get_logger(__name__)


@dataclass
class ProjectCreationParams:
    """Parameters for creating a research project."""

    project_id: str
    title: str
    abstract: Optional[str] = None
    principal_investigator: Optional[str] = None
    research_questions: Optional[list[str]] = None
    hypotheses: Optional[list[str]] = None
    primary_department: Optional[str] = None
    participating_departments: Optional[list[str]] = None


class ResearchService:
    """
    Service for managing research project lifecycle.

    Provides high-level operations for:
    - Creating and managing research projects
    - Running construction orchestration
    - Coordinating peer reviews
    - Tracking progress and metrics

    Usage:
        service = ResearchService(db_session, output_base=Path("./output"))

        # Create a new project
        project = await service.create_project(
            project_id="PROJ-2025-001",
            title="Bayesian Analysis of Scam Detection",
            abstract="...",
            principal_investigator="professor_bayesian",
        )

        # Run construction
        result = await service.run_construction(project.project_id)

        # Start peer review
        review = await service.start_peer_review(project.project_id)
    """

    def __init__(
        self,
        db: Session,
        output_base: Path,
        agents_dir: Optional[Path] = None,
    ):
        """
        Initialize the research service.

        Args:
            db: Database session
            output_base: Base directory for output files
            agents_dir: Path to agents directory for faculty discovery
        """
        self.db = db
        self.output_base = Path(output_base)
        self.agents_dir = agents_dir

        # Load faculty roster
        self._faculty_roster: Optional[FacultyRoster] = None

    @property
    def faculty_roster(self) -> FacultyRoster:
        """Get the faculty roster, loading if necessary."""
        if self._faculty_roster is None:
            loader = FacultyRosterLoader(agents_dir=self.agents_dir)
            self._faculty_roster = loader.load()
        return self._faculty_roster

    # ==========================================================================
    # Project Management
    # ==========================================================================

    async def create_project(self, params: ProjectCreationParams) -> ResearchProject:
        """
        Create a new research project.

        Args:
            params: Project creation parameters

        Returns:
            Created ResearchProject
        """
        project = ResearchProject(
            project_id=params.project_id,
            title=params.title,
            abstract=params.abstract,
            status="proposed",
            principal_investigator=params.principal_investigator,
            research_questions=params.research_questions or [],
            hypotheses=params.hypotheses or [],
            primary_department=params.primary_department,
            participating_departments=params.participating_departments or [],
        )

        self.db.add(project)
        self.db.commit()
        self.db.refresh(project)

        # Create output directory
        project_dir = self.output_base / params.project_id
        project_dir.mkdir(parents=True, exist_ok=True)

        log.info(
            "Research project created",
            project_id=params.project_id,
            title=params.title,
        )

        return project

    def get_project(self, project_id: str) -> Optional[ResearchProject]:
        """Get a project by ID."""
        return self.db.query(ResearchProject).filter(ResearchProject.project_id == project_id).first()

    def list_projects(
        self,
        status: Optional[str] = None,
        department: Optional[str] = None,
        limit: int = 100,
    ) -> list[ResearchProject]:
        """List projects with optional filters."""
        query = self.db.query(ResearchProject)

        if status:
            query = query.filter(ResearchProject.status == status)

        if department:
            query = query.filter(ResearchProject.primary_department == department)

        return query.limit(limit).all()

    # ==========================================================================
    # Construction Orchestration
    # ==========================================================================

    def _validate_project_for_construction(self, project_id: str) -> ResearchProject:
        """Validate project exists and is in constructible state."""
        project = self.get_project(project_id)
        if not project:
            raise ValueError(f"Project not found: {project_id}")
        if project.status not in ["proposed", "construction_failed"]:
            raise ValueError(f"Project {project_id} is not in a constructible state: {project.status}")
        return project

    def _update_project_from_construction_state(self, project: ResearchProject, project_id: str, state: Any) -> None:
        """Update project based on construction orchestration result."""
        if state.status == "completed":
            project.status = "constructed"  # type: ignore[assignment]
            project.construction_completed_at = datetime.utcnow()  # type: ignore[assignment]
            project.current_construction_phase = ResearchConstructionPhase.CHARTER_APPROVAL  # type: ignore[assignment]
        else:
            project.status = "construction_failed"  # type: ignore[assignment]
            for issue in state.issues:
                self._add_issue(project_id, issue, "construction")

        project.metrics = state.to_dict().get("metrics", {})
        self.db.commit()

    async def run_construction(
        self,
        project_id: str,
        proposal_path: Optional[Path] = None,
    ) -> dict[str, Any]:
        """
        Run the construction orchestration for a project.

        Args:
            project_id: Project to construct
            proposal_path: Optional path to proposal document

        Returns:
            Construction result summary
        """
        project = self._validate_project_for_construction(project_id)

        # Update project status
        project.status = "constructing"  # type: ignore[assignment]
        project.construction_started_at = datetime.utcnow()  # type: ignore[assignment]
        self.db.commit()

        # Create and configure orchestrator
        output_dir = self.output_base / project_id / "construction"
        orchestrator = ResearchConstructionOrchestrator(
            project_id=project_id,
            title=str(project.title),
            output_dir=output_dir,
            proposal_path=proposal_path,
        )
        orchestrator.on_phase_complete(lambda result: self._record_phase(project_id, result))

        try:
            # Initialize and run
            orchestrator.initialize()
            state = await orchestrator.run()

            # Update project based on result
            self._update_project_from_construction_state(project, project_id, state)

            log.info(
                "Construction completed",
                project_id=project_id,
                status=state.status,
            )

            return orchestrator.get_construction_summary()

        except Exception as e:
            project.status = "construction_failed"  # type: ignore[assignment]
            self._add_issue(project_id, str(e), "construction", severity="critical")
            self.db.commit()
            raise

    def _record_phase(self, project_id: str, result: Any) -> None:
        """Record a phase result to the database."""
        phase = ResearchPhase(
            project_id=project_id,
            phase_type="construction",
            phase_name=result.phase_id,
            sequence_number=0,  # TODO: get from phase order
            agent_code=result.agent_code,
            status=result.status.value,
            started_at=result.started_at,
            completed_at=result.completed_at,
            duration_seconds=result.duration_seconds,
            output_file=result.output_file,
            output_data=result.output_data,
            thinking_log=result.thinking_log,
            handoff_notes=result.handoff_notes,
            error_message=result.error_message,
            quality_score=result.metrics.get("quality_score"),
        )
        self.db.add(phase)
        self.db.commit()

    # ==========================================================================
    # Peer Review
    # ==========================================================================

    def _create_peer_review_record(
        self, project_id: str, review_round: int, departments: Optional[list[str]]
    ) -> PeerReview:
        """Create peer review and department review records."""
        peer_review = PeerReview(
            project_id=project_id,
            review_round=review_round,
            departments_assigned=len(departments or UNIVERSITY_DEPARTMENTS),
            status="in_progress",
            started_at=datetime.utcnow(),
        )
        self.db.add(peer_review)
        self.db.commit()
        self.db.refresh(peer_review)

        # Create department review records
        for dept in departments or UNIVERSITY_DEPARTMENTS:
            dept_review = DepartmentReview(
                review_id=peer_review.review_id,
                department_code=dept,
                status="pending",
            )
            self.db.add(dept_review)
        self.db.commit()

        return peer_review

    def _update_peer_review_from_state(self, peer_review: PeerReview, state: Any) -> None:
        """Update peer review record from orchestration state."""
        peer_review.departments_completed = sum(1 for r in state.department_results.values() if r.status == "completed")  # type: ignore[assignment, misc]
        peer_review.issues_raised = state.issues_raised
        peer_review.overall_recommendation = state.overall_recommendation
        peer_review.synthesis_report = state.synthesis_report

        if state.status == "awaiting_response":
            peer_review.status = "awaiting_response"  # type: ignore[assignment]
        elif state.status == "failed":
            peer_review.status = "failed"  # type: ignore[assignment]

        self.db.commit()

    async def start_peer_review(
        self,
        project_id: str,
        departments: Optional[list[str]] = None,
        review_round: int = 1,
    ) -> dict[str, Any]:
        """
        Start a peer review for a project.

        Args:
            project_id: Project to review
            departments: Departments to include (default: all 9)
            review_round: Review round number

        Returns:
            Peer review status
        """
        project = self.get_project(project_id)
        if not project:
            raise ValueError(f"Project not found: {project_id}")

        # Create peer review and department records
        peer_review = self._create_peer_review_record(project_id, review_round, departments)

        # Create and configure orchestrator
        output_dir = self.output_base / project_id / f"peer_review_r{review_round}"
        orchestrator = PeerReviewOrchestrator(
            project_id=project_id,
            output_dir=output_dir,
            review_round=review_round,
            departments=departments,
        )
        review_id = peer_review.review_id  # Cache the int value
        orchestrator.on_department_complete(
            lambda dept, result: self._record_department_review(int(review_id), dept, result)  # type: ignore[arg-type]
        )

        try:
            # Load manuscript data and run review
            manuscript_data = await self._load_manuscript_data(project_id)
            orchestrator.initialize()
            state = await orchestrator.run(manuscript_data)

            # Update peer review record
            self._update_peer_review_from_state(peer_review, state)

            log.info(
                "Peer review completed",
                project_id=project_id,
                review_round=review_round,
                recommendation=state.overall_recommendation,
            )

            return orchestrator.get_review_summary()

        except Exception:
            peer_review.status = "failed"  # type: ignore[assignment]
            self.db.commit()
            raise

    def _record_department_review(
        self,
        review_id: int,
        dept_code: str,
        result: Any,
    ) -> None:
        """Record a department review result."""
        dept_review = (
            self.db.query(DepartmentReview)
            .filter(
                DepartmentReview.review_id == review_id,
                DepartmentReview.department_code == dept_code,
            )
            .first()
        )

        if dept_review:
            dept_review.status = result.status
            dept_review.started_at = result.started_at
            dept_review.completed_at = result.completed_at
            dept_review.duration_seconds = result.duration_seconds
            dept_review.approval_status = result.approval_status
            dept_review.confidence_score = result.confidence_score
            dept_review.issues_identified = result.issues_identified
            dept_review.recommendations = result.recommendations
            dept_review.detailed_feedback = result.detailed_feedback
            dept_review.reviewer_agent_code = result.reviewer_agent
            self.db.commit()

    async def _load_manuscript_data(self, project_id: str) -> dict[str, Any]:
        """Load manuscript data for review."""
        # TODO: Load actual manuscript from artifacts
        project = self.get_project(project_id)
        return {
            "project_id": project_id,
            "title": project.title if project else "",
            "abstract": project.abstract if project else "",
            "research_questions": project.research_questions if project else [],
            "hypotheses": project.hypotheses if project else [],
        }

    # ==========================================================================
    # Issues and Artifacts
    # ==========================================================================

    def _add_issue(
        self,
        project_id: str,
        description: str,
        phase: str,
        severity: str = "minor",
        issue_type: str = "general",
    ) -> ResearchIssue:
        """Add an issue to a project."""
        issue = ResearchIssue(
            project_id=project_id,
            title=description[:100],
            description=description,
            issue_type=issue_type,
            severity=severity,
            raised_in_phase=phase,
            status="open",
        )
        self.db.add(issue)
        self.db.commit()
        return issue

    def add_artifact(
        self,
        project_id: str,
        artifact_type: str,
        title: str,
        file_path: str,
        created_by: Optional[str] = None,
        created_in_phase: Optional[str] = None,
        artifact_metadata: Optional[dict[str, Any]] = None,
    ) -> ResearchArtifact:
        """Add an artifact to a project."""
        artifact = ResearchArtifact(
            project_id=project_id,
            artifact_type=artifact_type,
            title=title,
            file_path=file_path,
            created_by=created_by,
            created_in_phase=created_in_phase,
            artifact_metadata=artifact_metadata or {},
        )
        self.db.add(artifact)
        self.db.commit()
        return artifact

    # ==========================================================================
    # Reporting
    # ==========================================================================

    def _get_issues_summary(self, issues: list[ResearchIssue]) -> dict[str, Any]:
        """Generate issues summary statistics."""
        return {
            "total": len(issues),
            "open": sum(1 for i in issues if i.status == "open"),
            "resolved": sum(1 for i in issues if i.status == "resolved"),
            "by_severity": {
                "critical": sum(1 for i in issues if i.severity == "critical"),
                "major": sum(1 for i in issues if i.severity == "major"),
                "minor": sum(1 for i in issues if i.severity == "minor"),
            },
        }

    def get_project_summary(self, project_id: str) -> dict[str, Any]:
        """Get a comprehensive project summary."""
        project = self.get_project(project_id)
        if not project:
            return {"error": f"Project not found: {project_id}"}

        # Query all related data
        phases = self.db.query(ResearchPhase).filter(ResearchPhase.project_id == project_id).all()
        peer_reviews = self.db.query(PeerReview).filter(PeerReview.project_id == project_id).all()
        issues = self.db.query(ResearchIssue).filter(ResearchIssue.project_id == project_id).all()
        artifacts = self.db.query(ResearchArtifact).filter(ResearchArtifact.project_id == project_id).all()

        return {
            "project": project.to_dict(),
            "phases": [p.to_dict() for p in phases],
            "peer_reviews": [r.to_dict() for r in peer_reviews],
            "issues": self._get_issues_summary(issues),
            "artifacts": [a.to_dict() for a in artifacts],
        }
