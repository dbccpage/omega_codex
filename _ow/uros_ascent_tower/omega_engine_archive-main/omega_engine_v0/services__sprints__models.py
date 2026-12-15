"""
--- yaml
title: models
file_name: models.py
file_location: ~/anomalon/anomalon_kernel/application/services/sprints/models.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Sprints Schema SQLAlchemy Models (SQLAlchemy 2.0 style)

CRITICAL WARNING - PHANTOM TABLES (Sprint 027 Audit)
====================================================
Most models in this file define tables that DO NOT EXIST in the database.
These were designed but never created, or were created and later dropped.

ACTUAL tables in sprints schema (as of Sprint 027):
- sprints.sprints - Sprint metadata (EXISTS)
- sprints.agent_evaluations - Legacy evaluations (EXISTS, rarely used)

PHANTOM TABLES (models exist but tables don't):
- sprints.sprint_tasks - NEVER CREATED
- sprints.agent_activity - NEVER CREATED
- sprints.defect_register - NEVER CREATED
- sprints.escalations - NEVER CREATED
- sprints.subagent_instances - NEVER CREATED
- sprints.epistemic_states - NEVER CREATED (was in agents schema, dropped)
- sprints.agent_calibration - NEVER CREATED (was in agents schema, dropped)
- sprints.solution_embeddings - NEVER CREATED (was in agents schema, dropped)
- sprints.tool_usage - NEVER CREATED
- sprints.capability_audit - NEVER CREATED
- sprints.agent_performance_aggregate - DEPRECATED, DROPPED

The ACTUAL evaluation system uses agents.evaluations_sprints table
for BLOB1/BLOB2 protocol. See mcp_servers/agents/handlers/evaluation_handlers.py

DO NOT USE these models for new code. They are kept only for backward
compatibility with imports. Use agents schema tables instead.
"""

from datetime import date, datetime
from decimal import Decimal
from typing import Any, Optional

from sqlalchemy import Boolean, ForeignKey, Integer, Numeric, String, Text
from sqlalchemy.dialects.postgresql import ARRAY, BIGINT, JSONB
from sqlalchemy.orm import Mapped, mapped_column, relationship

from .db import SCHEMA, Base

# Reference to agents schema for foreign keys
AGENTS_SCHEMA = "agents"


class Sprint(Base):
    """Sprint definitions and status."""

    __tablename__ = "sprints"
    __table_args__ = {"schema": SCHEMA}

    sprint_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    sprint_code: Mapped[str] = mapped_column(String(20), unique=True)
    sprint_name: Mapped[str] = mapped_column(String(200))
    goal: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    start_date: Mapped[Optional[date]] = mapped_column(nullable=True)
    end_date: Mapped[Optional[date]] = mapped_column(nullable=True)
    hardening_end: Mapped[Optional[date]] = mapped_column(nullable=True)
    status: Mapped[str] = mapped_column(String(20), default="planned")
    total_points: Mapped[int] = mapped_column(Integer, default=0)
    completed_points: Mapped[int] = mapped_column(Integer, default=0)
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(default=datetime.utcnow, onupdate=datetime.utcnow)

    # Relationships
    tasks: Mapped[list["SprintTask"]] = relationship(back_populates="sprint")
    activities: Mapped[list["AgentActivity"]] = relationship(back_populates="sprint")
    defects: Mapped[list["DefectRegister"]] = relationship(back_populates="sprint")
    escalations: Mapped[list["Escalation"]] = relationship(back_populates="sprint")

    def __repr__(self) -> str:
        return f"<Sprint {self.sprint_code}: {self.sprint_name}>"


class SprintTask(Base):
    """Tasks assigned within sprints."""

    __tablename__ = "sprint_tasks"
    __table_args__ = {"schema": SCHEMA}

    task_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    sprint_id: Mapped[int] = mapped_column(ForeignKey(f"{SCHEMA}.sprints.sprint_id"))
    task_code: Mapped[str] = mapped_column(String(50))
    title: Mapped[str] = mapped_column(String(300))
    priority: Mapped[str] = mapped_column(String(10))  # P0, P1, P2
    owner_agent_id: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    points: Mapped[int] = mapped_column(Integer, default=1)
    status: Mapped[str] = mapped_column(String(20), default="pending")
    acceptance_criteria: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, nullable=True)
    files_affected: Mapped[Optional[list[str]]] = mapped_column(ARRAY(Text), nullable=True)
    dependencies: Mapped[Optional[list[str]]] = mapped_column(ARRAY(Text), nullable=True)
    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(default=datetime.utcnow, onupdate=datetime.utcnow)
    completed_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)

    # Workflow fields
    workflow_stage: Mapped[str] = mapped_column(String(20), default="development")
    assigned_agent_code: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    next_agent_code: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)

    # Relationships
    sprint: Mapped["Sprint"] = relationship(back_populates="tasks")
    activities: Mapped[list["AgentActivity"]] = relationship(back_populates="task")
    defects: Mapped[list["DefectRegister"]] = relationship(back_populates="task")
    escalations: Mapped[list["Escalation"]] = relationship(back_populates="task")

    def __repr__(self) -> str:
        return f"<SprintTask {self.task_code}: {self.title[:50]}>"


class AgentActivity(Base):
    """Individual agent run metrics for Bayesian prediction."""

    __tablename__ = "agent_activity"
    __table_args__ = {"schema": SCHEMA}

    activity_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    agent_id: Mapped[int] = mapped_column(Integer)  # References agents.agents.agent_id
    task_id: Mapped[Optional[int]] = mapped_column(ForeignKey(f"{SCHEMA}.sprint_tasks.task_id"), nullable=True)
    sprint_id: Mapped[Optional[int]] = mapped_column(ForeignKey(f"{SCHEMA}.sprints.sprint_id"), nullable=True)

    # Execution metrics
    started_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)
    completed_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    duration_minutes: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    status: Mapped[str] = mapped_column(String(20), default="running")

    # Work metrics
    files_modified: Mapped[int] = mapped_column(Integer, default=0)
    lines_changed: Mapped[int] = mapped_column(Integer, default=0)
    tests_written: Mapped[int] = mapped_column(Integer, default=0)
    tests_passed: Mapped[int] = mapped_column(Integer, default=0)

    # Quality metrics
    lint_errors_before: Mapped[int] = mapped_column(Integer, default=0)
    lint_errors_after: Mapped[int] = mapped_column(Integer, default=0)
    security_findings: Mapped[int] = mapped_column(Integer, default=0)
    self_check_passed: Mapped[Optional[bool]] = mapped_column(Boolean, nullable=True)

    # Issue metrics
    defects_introduced: Mapped[int] = mapped_column(Integer, default=0)
    defects_fixed: Mapped[int] = mapped_column(Integer, default=0)
    blockers_encountered: Mapped[int] = mapped_column(Integer, default=0)
    escalations_made: Mapped[int] = mapped_column(Integer, default=0)

    # Confidence scores (0.0 to 1.0)
    task_understanding: Mapped[Optional[Decimal]] = mapped_column(Numeric(3, 2), nullable=True)
    solution_confidence: Mapped[Optional[Decimal]] = mapped_column(Numeric(3, 2), nullable=True)
    test_coverage_estimate: Mapped[Optional[Decimal]] = mapped_column(Numeric(3, 2), nullable=True)

    # Calculated failure probability
    failure_probability: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)

    # Self-evaluation
    self_evaluation: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, nullable=True)
    self_score: Mapped[Optional[Decimal]] = mapped_column(Numeric(3, 2), nullable=True)

    # Notes and raw output
    notes: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    raw_metrics: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, nullable=True)
    output_summary: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    # Workflow tracking
    stage: Mapped[Optional[str]] = mapped_column(String(30), nullable=True)
    trace_id: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)
    handoff_from_activity_id: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    handoff_notes: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, nullable=True)
    model_tier: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    model_used: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)

    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    # Relationships
    task: Mapped[Optional["SprintTask"]] = relationship(back_populates="activities")
    sprint: Mapped[Optional["Sprint"]] = relationship(back_populates="activities")
    epistemic_state: Mapped[Optional["EpistemicState"]] = relationship(back_populates="activity", uselist=False)
    solution_embeddings: Mapped[list["SolutionEmbedding"]] = relationship(back_populates="activity")

    def __repr__(self) -> str:
        return f"<AgentActivity {self.activity_id}: agent:{self.agent_id} - {self.status}>"


class AgentPerformanceAggregate(Base):
    """DEPRECATED: Aggregated agent performance per sprint for predictions.

    NOTE: The table sprints.agent_performance_aggregate has been dropped from the database.
    This model is kept for backward compatibility but should not be used.
    Use sprints.agent_calibration instead for rolling statistics.
    """

    __tablename__ = "agent_performance_aggregate"
    __table_args__ = {"schema": SCHEMA}

    aggregate_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    agent_id: Mapped[int] = mapped_column(Integer)  # References agents.agents.agent_id
    sprint_id: Mapped[Optional[int]] = mapped_column(ForeignKey(f"{SCHEMA}.sprints.sprint_id"), nullable=True)

    # Aggregate counts
    total_tasks: Mapped[int] = mapped_column(Integer, default=0)
    completed_tasks: Mapped[int] = mapped_column(Integer, default=0)
    failed_tasks: Mapped[int] = mapped_column(Integer, default=0)
    blocked_tasks: Mapped[int] = mapped_column(Integer, default=0)

    # Aggregate metrics
    avg_duration_minutes: Mapped[Optional[Decimal]] = mapped_column(Numeric(8, 2), nullable=True)
    total_defects_introduced: Mapped[int] = mapped_column(Integer, default=0)
    total_defects_fixed: Mapped[int] = mapped_column(Integer, default=0)
    total_tests_written: Mapped[int] = mapped_column(Integer, default=0)

    # Bayesian prediction
    prior_failure_prob: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)
    posterior_failure_prob: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)
    confidence_interval_low: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)
    confidence_interval_high: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)

    # Recommendations
    recommended_intervention: Mapped[Optional[str]] = mapped_column(String(100), nullable=True)

    calculated_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    # Relationships
    sprint: Mapped[Optional["Sprint"]] = relationship()

    def __repr__(self) -> str:
        return f"<AgentPerformanceAggregate agent:{self.agent_id} Sprint:{self.sprint_id}>"


class DefectRegister(Base):
    """Defect tracking with severity and cost accounting."""

    __tablename__ = "defect_register"
    __table_args__ = {"schema": SCHEMA}

    defect_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    sprint_id: Mapped[int] = mapped_column(ForeignKey(f"{SCHEMA}.sprints.sprint_id"))
    task_id: Mapped[Optional[int]] = mapped_column(ForeignKey(f"{SCHEMA}.sprint_tasks.task_id"), nullable=True)

    # Who found/introduced
    introduced_by_agent_id: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    found_by_agent_id: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    fixed_by_agent_id: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)

    # Defect details
    severity: Mapped[str] = mapped_column(String(20))  # CRITICAL, HIGH, MEDIUM, LOW
    category: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    title: Mapped[str] = mapped_column(String(300))
    description: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    # Status tracking
    status: Mapped[str] = mapped_column(String(20), default="open")
    point_cost_multiplier: Mapped[Decimal] = mapped_column(Numeric(3, 1), default=Decimal("1.0"))

    # Timestamps
    found_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)
    fixed_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)

    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    # Relationships
    sprint: Mapped["Sprint"] = relationship(back_populates="defects")
    task: Mapped[Optional["SprintTask"]] = relationship(back_populates="defects")

    def __repr__(self) -> str:
        return f"<Defect {self.defect_id}: [{self.severity}] {self.title[:50]}>"


class Escalation(Base):
    """Escalation tracking for blockers and issues."""

    __tablename__ = "escalations"
    __table_args__ = {"schema": SCHEMA}

    escalation_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    sprint_id: Mapped[Optional[int]] = mapped_column(ForeignKey(f"{SCHEMA}.sprints.sprint_id"), nullable=True)
    task_id: Mapped[Optional[int]] = mapped_column(ForeignKey(f"{SCHEMA}.sprint_tasks.task_id"), nullable=True)
    defect_id: Mapped[Optional[int]] = mapped_column(ForeignKey(f"{SCHEMA}.defect_register.defect_id"), nullable=True)

    escalated_by_agent_id: Mapped[int] = mapped_column(Integer)
    escalated_to_agent_id: Mapped[int] = mapped_column(Integer)

    reason: Mapped[str] = mapped_column(String(100))
    description: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    status: Mapped[str] = mapped_column(String(20), default="open")
    resolution: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    escalated_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)
    resolved_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)

    # Relationships
    sprint: Mapped[Optional["Sprint"]] = relationship(back_populates="escalations")
    task: Mapped[Optional["SprintTask"]] = relationship(back_populates="escalations")
    defect: Mapped[Optional["DefectRegister"]] = relationship()

    def __repr__(self) -> str:
        return f"<Escalation {self.escalation_id}: {self.reason}>"


class SubagentInstance(Base):
    """Runtime subagent tracking with capability/tool restrictions."""

    __tablename__ = "subagent_instances"
    __table_args__ = {"schema": SCHEMA}

    instance_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    parent_activity_id: Mapped[int] = mapped_column(ForeignKey(f"{SCHEMA}.agent_activity.activity_id"))
    parent_agent_id: Mapped[int] = mapped_column(Integer)
    subagent_id: Mapped[int] = mapped_column(Integer)

    # Restricted permissions (must be subset of parent)
    granted_capabilities: Mapped[int] = mapped_column(BIGINT)
    granted_tools: Mapped[int] = mapped_column(Integer)

    # Context
    delegation_depth: Mapped[int] = mapped_column(Integer)
    task_description: Mapped[str] = mapped_column(Text)
    context_passed: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, nullable=True)

    # Lifecycle
    status: Mapped[str] = mapped_column(String(20), default="pending")
    started_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    completed_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)
    result: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, nullable=True)

    # Model used
    model_tier: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    model_used: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)

    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    # Relationships
    parent_activity: Mapped["AgentActivity"] = relationship()

    def __repr__(self) -> str:
        return f"<SubagentInstance {self.instance_id}: {self.status}>"


class EpistemicState(Base):
    """Per-activity epistemic metrics for calibration tracking."""

    __tablename__ = "epistemic_states"
    __table_args__ = {"schema": SCHEMA}

    state_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    activity_id: Mapped[int] = mapped_column(ForeignKey(f"{SCHEMA}.agent_activity.activity_id"))

    # Predictions (distributions with CI)
    predictions: Mapped[dict[str, Any]] = mapped_column(JSONB)
    actuals: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, nullable=True)

    # Computed calibration scores
    brier_score: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)
    calibration_error: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)
    resolution: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)
    log_score: Mapped[Optional[Decimal]] = mapped_column(Numeric(8, 4), nullable=True)

    # Belief trajectory
    belief_checkpoints: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, nullable=True)
    trajectory_distance: Mapped[Optional[Decimal]] = mapped_column(Numeric(6, 4), nullable=True)
    trajectory_monotonicity: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)
    convergence_rate: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)

    # Phase space (Hamiltonian dynamics)
    final_position: Mapped[Optional[list[Decimal]]] = mapped_column(ARRAY(Numeric(5, 4)), nullable=True)
    final_momentum: Mapped[Optional[list[Decimal]]] = mapped_column(ARRAY(Numeric(5, 4)), nullable=True)
    hamiltonian_energy: Mapped[Optional[Decimal]] = mapped_column(Numeric(8, 6), nullable=True)

    # Frankfurt alignment
    sincerity_score: Mapped[Optional[Decimal]] = mapped_column(Numeric(3, 2), nullable=True)
    truth_tracking_score: Mapped[Optional[Decimal]] = mapped_column(Numeric(3, 2), nullable=True)
    bullshit_score: Mapped[Optional[Decimal]] = mapped_column(Numeric(3, 2), nullable=True)
    frankfurt_flags: Mapped[Optional[list[str]]] = mapped_column(ARRAY(Text), nullable=True)
    frankfurt_self_check: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, nullable=True)

    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)
    computed_at: Mapped[Optional[datetime]] = mapped_column(nullable=True)

    # Relationships
    activity: Mapped["AgentActivity"] = relationship(back_populates="epistemic_state")
    solution_embeddings: Mapped[list["SolutionEmbedding"]] = relationship(back_populates="epistemic_state")

    def __repr__(self) -> str:
        brier = f"brier={self.brier_score}" if self.brier_score else "pending"
        return f"<EpistemicState {self.state_id}: {brier}>"


class AgentCalibration(Base):
    """Rolling calibration statistics per agent for Bayesian prior updates."""

    __tablename__ = "agent_calibration"
    __table_args__ = {"schema": SCHEMA}

    calibration_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    agent_code: Mapped[str] = mapped_column(String(50))
    task_type: Mapped[Optional[str]] = mapped_column(String(30), nullable=True)

    # Rolling statistics
    n_predictions: Mapped[int] = mapped_column(Integer, default=0)
    n_successes: Mapped[int] = mapped_column(Integer, default=0)
    cumulative_brier: Mapped[Decimal] = mapped_column(Numeric(10, 6), default=Decimal("0"))
    mean_brier: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)
    mean_calibration_error: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)
    mean_resolution: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)

    # CI coverage tracking
    difficulty_ci_hits: Mapped[int] = mapped_column(Integer, default=0)
    duration_ci_hits: Mapped[int] = mapped_column(Integer, default=0)
    ci_coverage_rate: Mapped[Optional[Decimal]] = mapped_column(Numeric(5, 4), nullable=True)

    # Calibration curve bins
    calibration_bins: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, nullable=True)

    # Bayesian prior parameters
    difficulty_prior_alpha: Mapped[Decimal] = mapped_column(Numeric(5, 2), default=Decimal("2.0"))
    difficulty_prior_beta: Mapped[Decimal] = mapped_column(Numeric(5, 2), default=Decimal("2.0"))
    duration_prior_mu: Mapped[Decimal] = mapped_column(Numeric(5, 2), default=Decimal("1.5"))
    duration_prior_sigma: Mapped[Decimal] = mapped_column(Numeric(5, 2), default=Decimal("0.5"))
    success_prior_alpha: Mapped[Decimal] = mapped_column(Numeric(5, 2), default=Decimal("8.0"))
    success_prior_beta: Mapped[Decimal] = mapped_column(Numeric(5, 2), default=Decimal("2.0"))

    # Frankfurt aggregates
    mean_sincerity: Mapped[Optional[Decimal]] = mapped_column(Numeric(3, 2), nullable=True)
    mean_truth_tracking: Mapped[Optional[Decimal]] = mapped_column(Numeric(3, 2), nullable=True)
    mean_bullshit: Mapped[Optional[Decimal]] = mapped_column(Numeric(3, 2), nullable=True)

    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)
    updated_at: Mapped[datetime] = mapped_column(default=datetime.utcnow, onupdate=datetime.utcnow)

    def __repr__(self) -> str:
        return f"<AgentCalibration {self.agent_code}: n={self.n_predictions}, brier={self.mean_brier}>"


class SolutionEmbedding(Base):
    """Semantic chunks from agent reasoning for pgvector similarity."""

    __tablename__ = "solution_embeddings"
    __table_args__ = {"schema": SCHEMA}

    embedding_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    activity_id: Mapped[Optional[int]] = mapped_column(
        ForeignKey(f"{SCHEMA}.agent_activity.activity_id"), nullable=True
    )
    state_id: Mapped[Optional[int]] = mapped_column(ForeignKey(f"{SCHEMA}.epistemic_states.state_id"), nullable=True)

    # Chunk metadata
    chunk_type: Mapped[str] = mapped_column(String(30))
    chunk_text: Mapped[str] = mapped_column(Text)
    chunk_sequence: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)

    # Note: embedding vector(1536) is pgvector type, not supported by SQLAlchemy natively

    # Conceptual anchors for keyword retrieval
    conceptual_anchors: Mapped[Optional[list[str]]] = mapped_column(ARRAY(Text), nullable=True)

    # Task context
    task_code: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)
    sprint_code: Mapped[Optional[str]] = mapped_column(String(20), nullable=True)
    agent_code: Mapped[Optional[str]] = mapped_column(String(50), nullable=True)

    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    # Relationships
    activity: Mapped[Optional["AgentActivity"]] = relationship(back_populates="solution_embeddings")
    epistemic_state: Mapped[Optional["EpistemicState"]] = relationship(back_populates="solution_embeddings")

    def __repr__(self) -> str:
        return f"<SolutionEmbedding {self.embedding_id}: {self.chunk_type}>"


class ToolUsage(Base):
    """Audit trail of tool invocations."""

    __tablename__ = "tool_usage"
    __table_args__ = {"schema": SCHEMA}

    usage_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    activity_id: Mapped[Optional[int]] = mapped_column(
        ForeignKey(f"{SCHEMA}.agent_activity.activity_id"), nullable=True
    )
    subagent_instance_id: Mapped[Optional[int]] = mapped_column(
        ForeignKey(f"{SCHEMA}.subagent_instances.instance_id"), nullable=True
    )
    agent_id: Mapped[int] = mapped_column(Integer)

    # Tool identification
    tool_bit: Mapped[int] = mapped_column(Integer)
    tool_name: Mapped[str] = mapped_column(String(50))

    # Invocation details
    parameters: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, nullable=True)
    result_status: Mapped[str] = mapped_column(String(20))  # success, error, denied, timeout
    error_message: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    execution_ms: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)

    # Context
    target_path: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    bytes_read: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)
    bytes_written: Mapped[Optional[int]] = mapped_column(Integer, nullable=True)

    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    # Relationships
    activity: Mapped[Optional["AgentActivity"]] = relationship()

    def __repr__(self) -> str:
        return f"<ToolUsage {self.usage_id}: {self.tool_name} -> {self.result_status}>"


class CapabilityAudit(Base):
    """Audit trail of permission exercises."""

    __tablename__ = "capability_audit"
    __table_args__ = {"schema": SCHEMA}

    audit_id: Mapped[int] = mapped_column(Integer, primary_key=True)
    activity_id: Mapped[Optional[int]] = mapped_column(
        ForeignKey(f"{SCHEMA}.agent_activity.activity_id"), nullable=True
    )
    subagent_instance_id: Mapped[Optional[int]] = mapped_column(
        ForeignKey(f"{SCHEMA}.subagent_instances.instance_id"), nullable=True
    )
    agent_id: Mapped[int] = mapped_column(Integer)

    # Capability identification
    capability_bit: Mapped[int] = mapped_column(Integer)
    capability_name: Mapped[str] = mapped_column(String(50))

    # Action details
    action: Mapped[str] = mapped_column(String(100))
    target: Mapped[Optional[str]] = mapped_column(Text, nullable=True)
    result: Mapped[str] = mapped_column(String(20))  # SUCCESS, DENIED

    # Context
    context: Mapped[Optional[dict[str, Any]]] = mapped_column(JSONB, nullable=True)
    reason: Mapped[Optional[str]] = mapped_column(Text, nullable=True)

    created_at: Mapped[datetime] = mapped_column(default=datetime.utcnow)

    # Relationships
    activity: Mapped[Optional["AgentActivity"]] = relationship()

    def __repr__(self) -> str:
        return f"<CapabilityAudit {self.audit_id}: {self.capability_name} -> {self.result}>"
