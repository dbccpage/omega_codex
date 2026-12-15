# workflow_schemas.py
"""
Strongly-typed schemas for ALL canonical workflow documents.
Every artifact produced by the 7-step workflow MUST be serializable to JSON.
"""
from __future__ import annotations

from datetime import datetime
from typing import List, Literal, Optional
from uuid import UUID

from pydantic import BaseModel, Field, field_validator


# ============================================================================
# PLANNING PHASE (Phase 1.0)
# ============================================================================
class PlanDocument(BaseModel):
    """The Sprint Plan - already defined in manifest.py and sprint_schema.py"""
    sprint_id: UUID
    schema_version: Literal["0.1"] = "0.1"
    created_at: datetime = Field(default_factory=datetime.utcnow)
    # Reference to existing schemas - this is the union type


# ============================================================================
# REVIEW PHASE (Phase 3.0)
# ============================================================================
class StoryReview(BaseModel):
    story_id: str
    status: Literal["complete", "incomplete", "blocked", "cancelled"]
    acceptance_criteria_met: List[str] = []
    acceptance_criteria_failed: List[str] = []
    blockers: List[str] = []
    notes: Optional[str] = None

class ReviewDocument(BaseModel):
    """Phase 3.0 output - Review of sprint execution results"""
    sprint_id: UUID
    schema_version: Literal["0.1"] = "0.1"
    review_date: datetime = Field(default_factory=datetime.utcnow)
    reviewer: str

    stories_reviewed: List[StoryReview]
    overall_status: Literal["success", "partial", "failure"]
    goal_delta: float = Field(..., description="Delta(Goal, Result) < Epsilon")

    issues_identified: List[str] = []
    recommendations: List[str] = []

    @field_validator("goal_delta")
    @classmethod
    def delta_must_be_small(cls, v):
        """Enforce the invariant from witness.md: Delta(Goal, Result) < Epsilon"""
        EPSILON = 0.2  # 20% deviation maximum
        if v > EPSILON:
            raise ValueError(f"Goal delta {v} exceeds epsilon {EPSILON}")
        return v

# ============================================================================
# RETROSPECTIVE PHASE (Phase 4.0)
# ============================================================================
class MetricSnapshot(BaseModel):
    name: str
    value: float
    unit: str

class LessonLearned(BaseModel):
    category: Literal["process", "technical", "team", "tooling"]
    observation: str
    action_item: Optional[str] = None

class RetrospectiveDocument(BaseModel):
    """Phase 4.0 output - Retrospective analysis"""
    sprint_id: UUID
    schema_version: Literal["0.1"] = "0.1"
    retro_date: datetime = Field(default_factory=datetime.utcnow)
    facilitator: str

    # Metrics (The Learner updates cost models)
    velocity_actual: float
    velocity_planned: float
    compute_cost: float = Field(..., description="From ComputeWallet")
    verification_cost: float = Field(..., description="Cost of Red/Blue/Green reviews")

    # Lessons learned
    lessons: List[LessonLearned]

    # New rules/constraints for next sprint
    new_constraints: List[str] = []
    deprecated_constraints: List[str] = []

# ============================================================================
# COMPLETION PHASE (End of Cycle)
# ============================================================================
class ArtifactReference(BaseModel):
    name: str
    path: str
    merkle_hash: str

class CompletionDocument(BaseModel):
    """Final sprint completion report - aggregates all phases"""
    sprint_id: UUID
    schema_version: Literal["0.1"] = "0.1"
    completion_date: datetime = Field(default_factory=datetime.utcnow)

    # References to all signed artifacts
    plan_artifact: ArtifactReference
    review_artifact: ArtifactReference
    retrospective_artifact: ArtifactReference
    devops_artifact: Optional[ArtifactReference] = None

    # High-level summary
    sprint_status: Literal["success", "partial_success", "failure", "cancelled"]
    goals_achieved: int
    goals_total: int

    # Merkle root of the entire sprint chain
    sprint_merkle_root: str = Field(..., description="Root hash proving chain of custody")

    # Archive location
    archive_path: str

# ============================================================================
# DEVOPS REVIEW PHASE (Phase 5.0)
# ============================================================================
class DeploymentCheck(BaseModel):
    service_name: str
    deployed: bool
    version: str
    health_check_passed: bool

class DevOpsReviewDocument(BaseModel):
    """Phase 5.0 output - DevOps validation"""
    sprint_id: UUID
    schema_version: Literal["0.1"] = "0.1"
    review_date: datetime = Field(default_factory=datetime.utcnow)
    reviewer: str

    deployments: List[DeploymentCheck]
    ci_pipeline_status: Literal["passed", "failed", "skipped"]
    manifest_hash_verified: bool = Field(..., description="Repo hash matches signed manifest")

    overall_status: Literal["approved", "rejected", "conditional"]
    notes: Optional[str] = None
