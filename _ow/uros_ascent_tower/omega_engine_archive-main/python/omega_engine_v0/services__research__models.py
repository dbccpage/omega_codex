"""
--- yaml
title: models
file_name: models.py
file_location: ~/anomalon/anomalon_kernel/application/services/research/models.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Research Project Database Models (SQLAlchemy 2.0 style)

SQLAlchemy models for the research schema in the cognitive_warfare database.
Supports:
- Research project lifecycle tracking
- Multi-department peer review workflows
- Issue and artifact management
"""

from datetime import datetime
from typing import Any, Optional

from sqlalchemy import Boolean, ForeignKey, Integer, String, Text
from sqlalchemy import Enum as SQLEnum
from sqlalchemy.dialects.postgresql import JSONB
from sqlalchemy.orm import Mapped, mapped_column, relationship

from anomalon_kernel.application.services.research.db import Base
from anomalon_kernel.application.services.research.phases import (
    PeerReviewPhase,
    ResearchConstructionPhase,
    ResearchExecutionPhase,
)


class ResearchProject(Base):
    """
    Research project entity.

    Tracks a research project through construction and execution phases.
    """

    __tablename__ = "projects"
    __table_args__ = {"schema": "research"}

    project_id: Mapped[str] = mapped_column(String(20), primary_key=True)
    title: Mapped[str] = mapped_column(String(500))
    abstract: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    status: Mapped[str] = mapped_column(String(50), default="proposed")

    # Phase tracking
    current_construction_phase: Mapped[Optional[ResearchConstructionPhase]] = mapped_column(
        SQLEnum(ResearchConstructionPhase, name="research_construction_phase"),
        nullable=True,
    )
    current_execution_phase: Mapped[Optional[ResearchExecutionPhase]] = mapped_column(
        SQLEnum(ResearchExecutionPhase, name="research_execution_phase"),
        nullable=True,
    )

    # Team
    principal_investigator: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)
    co_investigators: Mapped[Optional[list[Any]]] = mapped_column(JSONB, default=list, nullable=True)

    # Research content
    research_questions: Mapped[Optional[list[Any]]] = mapped_column(JSONB, default=list, nullable=True)
    hypotheses: Mapped[Optional[list[Any]]] = mapped_column(JSONB, default=list, nullable=True)
    keywords: Mapped[Optional[list[Any]]] = mapped_column(JSONB, default=list, nullable=True)

    # Department involvement
    primary_department: Mapped[Optional[str]] = mapped_column(String(10), nullable=True)
    participating_departments: Mapped[Optional[list[Any]]] = mapped_column(JSONB, default=list, nullable=True)

    # Timestamps
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(default=datetime.utcnow, onupdate=datetime.utcnow)
    construction_started_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    construction_completed_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    execution_started_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    execution_completed_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)

    # Metrics
    metrics: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, default=dict, nullable=True)

    # Relationships
    phases: Mapped[list["ResearchPhase"]] = relationship(back_populates="project")
    peer_reviews: Mapped[list["PeerReview"]] = relationship(back_populates="project")
    issues: Mapped[list["ResearchIssue"]] = relationship(back_populates="project")
    artifacts: Mapped[list["ResearchArtifact"]] = relationship(back_populates="project")

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "project_id": self.project_id,
            "title": self.title,
            "abstract": self.abstract,
            "status": self.status,
            "current_construction_phase": (
                self.current_construction_phase.value if self.current_construction_phase else None
            ),
            "current_execution_phase": (self.current_execution_phase.value if self.current_execution_phase else None),
            "principal_investigator": self.principal_investigator,
            "co_investigators": self.co_investigators,
            "research_questions": self.research_questions,
            "hypotheses": self.hypotheses,
            "keywords": self.keywords,
            "primary_department": self.primary_department,
            "participating_departments": self.participating_departments,
            "created_at": self.created_at.isoformat() if self.created_at else None,
            "updated_at": self.updated_at.isoformat() if self.updated_at else None,
            "metrics": self.metrics,
        }


class ResearchPhase(Base):
    """
    Individual phase execution record.

    Tracks the execution of each phase with agent assignment and results.
    """

    __tablename__ = "phases"
    __table_args__ = {"schema": "research"}

    phase_id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    project_id: Mapped[str] = mapped_column(
        String(20),
        ForeignKey("research.projects.project_id"),
    )

    # Phase identification
    phase_type: Mapped[str] = mapped_column(String(20))  # "construction" or "execution"
    phase_name: Mapped[str] = mapped_column(String(50))
    sequence_number: Mapped[int] = mapped_column(Integer)

    # Agent assignment
    agent_code: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    model_tier: Mapped[int] = mapped_column(Integer, default=3)

    # Status
    status: Mapped[str] = mapped_column(String(20), default="pending")
    started_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    completed_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    duration_seconds: Mapped[float] = mapped_column(default=0.0)

    # Results
    output_file: Mapped[Optional[str]] = mapped_column(String(500), nullable=True)
    output_data: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, default=dict, nullable=True)
    thinking_log: Mapped[Optional[list[Any]]] = mapped_column(JSONB, default=list, nullable=True)
    handoff_notes: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    # Metrics
    tokens_input: Mapped[int] = mapped_column(Integer, default=0)
    tokens_output: Mapped[int] = mapped_column(Integer, default=0)
    api_calls: Mapped[int] = mapped_column(Integer, default=0)
    quality_score: Mapped[Optional[float]] = mapped_column(nullable=True)

    # Error handling
    error_message: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    retry_count: Mapped[int] = mapped_column(Integer, default=0)

    # Relationships
    project: Mapped["ResearchProject"] = relationship(back_populates="phases")

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "phase_id": self.phase_id,
            "project_id": self.project_id,
            "phase_type": self.phase_type,
            "phase_name": self.phase_name,
            "sequence_number": self.sequence_number,
            "agent_code": self.agent_code,
            "model_tier": self.model_tier,
            "status": self.status,
            "started_at": self.started_at.isoformat() if self.started_at else None,
            "completed_at": (self.completed_at.isoformat() if self.completed_at else None),
            "duration_seconds": self.duration_seconds,
            "output_file": self.output_file,
            "quality_score": self.quality_score,
            "tokens_input": self.tokens_input,
            "tokens_output": self.tokens_output,
        }


class PeerReview(Base):
    """
    Peer review round for a research project.

    Manages a complete peer review cycle including multiple department reviews.
    """

    __tablename__ = "peer_reviews"
    __table_args__ = {"schema": "research"}

    review_id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    project_id: Mapped[str] = mapped_column(
        String(20),
        ForeignKey("research.projects.project_id"),
    )

    # Review round
    review_round: Mapped[int] = mapped_column(Integer, default=1)
    review_type: Mapped[str] = mapped_column(String(50), default="internal")

    # Phase tracking
    current_phase: Mapped[Optional[PeerReviewPhase]] = mapped_column(
        SQLEnum(PeerReviewPhase, name="peer_review_phase"),
        default=PeerReviewPhase.REVIEW_PLANNING,
        nullable=True,
    )

    # Progress
    departments_assigned: Mapped[int] = mapped_column(Integer, default=0)
    departments_completed: Mapped[int] = mapped_column(Integer, default=0)

    # Status
    status: Mapped[str] = mapped_column(String(20), default="pending")
    started_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    completed_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)

    # Results
    issues_raised: Mapped[int] = mapped_column(Integer, default=0)
    issues_resolved: Mapped[int] = mapped_column(Integer, default=0)
    overall_recommendation: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    synthesis_report: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, default=dict, nullable=True)

    # Relationships
    project: Mapped["ResearchProject"] = relationship(back_populates="peer_reviews")
    department_reviews: Mapped[list["DepartmentReview"]] = relationship(back_populates="peer_review")

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "review_id": self.review_id,
            "project_id": self.project_id,
            "review_round": self.review_round,
            "review_type": self.review_type,
            "current_phase": (self.current_phase.value if self.current_phase else None),
            "departments_assigned": self.departments_assigned,
            "departments_completed": self.departments_completed,
            "status": self.status,
            "started_at": self.started_at.isoformat() if self.started_at else None,
            "completed_at": (self.completed_at.isoformat() if self.completed_at else None),
            "issues_raised": self.issues_raised,
            "issues_resolved": self.issues_resolved,
            "overall_recommendation": self.overall_recommendation,
        }


class DepartmentReview(Base):
    """
    Individual department review within a peer review round.

    Tracks review by a single department (e.g., MATH, PHYS, CS).
    """

    __tablename__ = "department_reviews"
    __table_args__ = {"schema": "research"}

    dept_review_id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    review_id: Mapped[int] = mapped_column(
        Integer,
        ForeignKey("research.peer_reviews.review_id"),
    )

    # Department
    department_code: Mapped[str] = mapped_column(String(10))
    department_name: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)

    # Reviewer assignment
    lead_reviewer: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)
    reviewer_agent_code: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)

    # Status
    status: Mapped[str] = mapped_column(String(20), default="pending")
    started_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    completed_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    duration_seconds: Mapped[float] = mapped_column(default=0.0)

    # Review results
    approval_status: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    confidence_score: Mapped[Optional[float]] = mapped_column(nullable=True)
    issues_identified: Mapped[Optional[list[Any]]] = mapped_column(JSONB, default=list, nullable=True)
    recommendations: Mapped[Optional[list[Any]]] = mapped_column(JSONB, default=list, nullable=True)
    detailed_feedback: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    # Relationships
    peer_review: Mapped["PeerReview"] = relationship(back_populates="department_reviews")

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "dept_review_id": self.dept_review_id,
            "review_id": self.review_id,
            "department_code": self.department_code,
            "department_name": self.department_name,
            "lead_reviewer": self.lead_reviewer,
            "status": self.status,
            "started_at": self.started_at.isoformat() if self.started_at else None,
            "completed_at": (self.completed_at.isoformat() if self.completed_at else None),
            "approval_status": self.approval_status,
            "confidence_score": self.confidence_score,
            "issues_identified": self.issues_identified,
            "recommendations": self.recommendations,
        }


class ResearchIssue(Base):
    """
    Issue raised during research process.

    Tracks problems, concerns, and action items throughout the lifecycle.
    """

    __tablename__ = "issues"
    __table_args__ = {"schema": "research"}

    issue_id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    project_id: Mapped[str] = mapped_column(
        String(20),
        ForeignKey("research.projects.project_id"),
    )

    # Issue details
    title: Mapped[str] = mapped_column(String(500))
    description: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    issue_type: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    severity: Mapped[Optional[str]] = mapped_column(String(20), nullable=True)

    # Source
    raised_by: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)
    raised_in_phase: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    raised_by_department: Mapped[Optional[str]] = mapped_column(String(10), nullable=True)

    # Status
    status: Mapped[str] = mapped_column(String(20), default="open")
    resolution: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    resolved_by: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)
    resolved_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)

    # Timestamps
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(default=datetime.utcnow, onupdate=datetime.utcnow)

    # Relationships
    project: Mapped["ResearchProject"] = relationship(back_populates="issues")

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "issue_id": self.issue_id,
            "project_id": self.project_id,
            "title": self.title,
            "description": self.description,
            "issue_type": self.issue_type,
            "severity": self.severity,
            "raised_by": self.raised_by,
            "raised_in_phase": self.raised_in_phase,
            "status": self.status,
            "resolution": self.resolution,
            "created_at": self.created_at.isoformat() if self.created_at else None,
        }


class ResearchArtifact(Base):
    """
    Research artifact produced during the project.

    Tracks documents, data files, and other outputs.
    """

    __tablename__ = "artifacts"
    __table_args__ = {"schema": "research"}

    artifact_id: Mapped[int] = mapped_column(Integer, primary_key=True, autoincrement=True)
    project_id: Mapped[str] = mapped_column(
        String(20),
        ForeignKey("research.projects.project_id"),
    )

    # Artifact details
    artifact_type: Mapped[str] = mapped_column(String(50))
    title: Mapped[str] = mapped_column(String(500))
    description: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    file_path: Mapped[Optional[str]] = mapped_column(String(1000), nullable=True)
    file_hash: Mapped[Optional[str]] = mapped_column(String(64), nullable=True)

    # Version tracking
    version: Mapped[str] = mapped_column(String(20), default="1.0")
    is_current: Mapped[bool] = mapped_column(Boolean, default=True)
    parent_artifact_id: Mapped[Optional[int]] = mapped_column(
        Integer, ForeignKey("research.artifacts.artifact_id"), nullable=True
    )

    # Artifact metadata
    created_by: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)
    created_in_phase: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    artifact_metadata: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, default=dict, nullable=True)

    # Timestamps
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    # Relationships
    project: Mapped["ResearchProject"] = relationship(back_populates="artifacts")

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "artifact_id": self.artifact_id,
            "project_id": self.project_id,
            "artifact_type": self.artifact_type,
            "title": self.title,
            "description": self.description,
            "file_path": self.file_path,
            "version": self.version,
            "is_current": self.is_current,
            "created_by": self.created_by,
            "created_in_phase": self.created_in_phase,
            "created_at": self.created_at.isoformat() if self.created_at else None,
        }
