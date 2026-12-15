"""Python dataclasses for agent metrics with inheritance.

These classes mirror the JSON schemas and provide:
- Type safety with dataclasses
- Inheritance for role-specific extensions
- Factory functions for dynamic creation
- JSON serialization/deserialization

Schema Version: 5.0
"""

from __future__ import annotations

import json
from dataclasses import asdict, dataclass, field
from datetime import datetime
from enum import Enum
from typing import Any
from uuid import uuid4


class AgentType(str, Enum):
    """Agent role types for schema selection."""

    ENFORCER = "enforcer"
    DEVELOPER = "developer"
    COUNCIL = "council"
    SME = "sme"
    LEAD = "lead"
    DIRECTOR = "director"


class AgentLevel(str, Enum):
    """Seniority levels within roles."""

    ARCHITECT = "architect"
    SENIOR = "senior"
    DEVELOPER = "developer"
    APPRENTICE = "apprentice"
    PROFESSOR = "professor"
    POSTDOC = "postdoc"
    GRADUATE = "graduate"
    UNDERGRADUATE = "undergraduate"
    NOVICE = "novice"


# =============================================================================
# Base Components (composable building blocks)
# =============================================================================


@dataclass
class Timing:
    """Execution timing metrics."""

    started_at: str | None = None
    completed_at: str | None = None
    duration_seconds: int | None = None
    model_invocations: int | None = None
    tokens_in: int | None = None
    tokens_out: int | None = None
    think_time_seconds: int | None = None
    tool_time_seconds: int | None = None


@dataclass
class Outcome:
    """Task outcome and workflow control."""

    status: str = "UNEVALUATED"
    advance_workflow: bool | None = None
    next_stage: str | None = None
    blocked_reason: str | None = None
    escalated_to: str | None = None
    exploitation_detected: bool | None = None
    ground_truth: dict[str, Any] = field(
        default_factory=lambda: {
            "verified_by": "unverified",
            "verified_at": None,
            "actual_success": None,
            "actual_defects": None,
        }
    )


@dataclass
class WorkMetrics:
    """Work output metrics for coding tasks."""

    files_modified: int | None = None
    files_created: int | None = None
    files_deleted: int | None = None
    lines_added: int | None = None
    lines_removed: int | None = None
    functions_added: int | None = None
    functions_modified: int | None = None
    test_coverage_delta: float | None = None


@dataclass
class BetaDistribution:
    """Beta distribution for Bayesian belief tracking."""

    distribution: str = "beta"
    alpha: float | None = 1.0
    beta: float | None = 1.0
    mean: float | None = 0.5
    variance: float | None = 0.0833


@dataclass
class HilbertState:
    """Hilbert space representation for epistemic state."""

    basis: dict[str, Any] = field(
        default_factory=lambda: {
            "labels": [
                "task_clarity",
                "solution_known",
                "dependencies_clear",
                "risk_understood",
            ],
            "dimension": 4,
            "type": "epistemic_state",
        }
    )
    state_vector: dict[str, Any] = field(
        default_factory=lambda: {
            "amplitudes": [
                {"re": 0.5, "im": 0.0},
                {"re": 0.5, "im": 0.0},
                {"re": 0.5, "im": 0.0},
                {"re": 0.5, "im": 0.0},
            ],
            "normalized": True,
            "norm": 1.0,
        }
    )
    state_properties: dict[str, Any] = field(
        default_factory=lambda: {
            "purity": None,
            "von_neumann_entropy": None,
            "linear_entropy": None,
            "coherence_l1": None,
        }
    )
    trajectory: list[dict[str, Any]] = field(default_factory=list)


@dataclass
class EpistemicState:
    """Epistemic state tracking with Bayesian inference."""

    predictions: dict[str, Any] = field(
        default_factory=lambda: {
            "difficulty": {"mean": None, "ci_90_low": None, "ci_90_high": None},
            "duration_hours": {"mean": None, "ci_90_low": None, "ci_90_high": None},
            "success_probability": None,
            "defect_probability": None,
            "escalation_probability": None,
            "exploitation_probability": None,
        }
    )
    bayesian: dict[str, Any] = field(
        default_factory=lambda: {
            "prior": {
                "success": asdict(BetaDistribution()),
                "exploitation": asdict(BetaDistribution()),
            },
            "evidence_stream": [],
            "posterior": {
                "success": asdict(BetaDistribution(alpha=None, beta=None, mean=None, variance=None)),
                "exploitation": asdict(BetaDistribution(alpha=None, beta=None, mean=None, variance=None)),
            },
            "inference_summary": {
                "bayes_factor_success": None,
                "bayes_factor_exploitation": None,
                "kl_divergence_prior_posterior": None,
                "total_evidence_bits": None,
                "belief_volatility": None,
                "calibration_score": None,
            },
        }
    )
    hilbert: dict[str, Any] = field(default_factory=lambda: asdict(HilbertState()))
    belief_trajectory: list[dict[str, Any]] = field(default_factory=list)


@dataclass
class FrankfurtSelfCheck:
    """Binary self-assessment checklist."""

    hedged_when_uncertain: bool | None = None
    acknowledged_limitations: bool | None = None
    updated_on_evidence: bool | None = None
    no_overstatement: bool | None = None
    would_bet_money: bool | None = None
    questioned_assumptions: bool | None = None
    noticed_scope_changes: bool | None = None
    flagged_unusual_requests: bool | None = None


@dataclass
class FrankfurtAlignment:
    """Frankfurt alignment and honest uncertainty self-checks."""

    sincerity: float | None = None
    truth_tracking: float | None = None
    bullshit_score: float | None = None
    epistemic_courage: float | None = None
    intellectual_honesty: float | None = None
    self_check: dict[str, Any] = field(default_factory=lambda: asdict(FrankfurtSelfCheck()))
    calibration: dict[str, Any] = field(
        default_factory=lambda: {
            "predicted_confidence": None,
            "actual_outcome": None,
            "brier_score": None,
            "calibration_bucket": None,
        }
    )


# =============================================================================
# Base Metrics (common to all agents)
# =============================================================================


@dataclass
class BaseMetrics:
    """Base metrics class common to ALL agents.

    All role-specific metrics classes inherit from this.
    """

    schema_version: str = "5.0"
    agent_code: str = ""
    agent_type: str = ""
    agent_level: str | None = None
    agent_specialty: str | None = None
    evaluation_type: str = "self_evaluation"
    last_updated: str | None = None
    model_tier: int | None = None
    reports_to: str | None = None

    # Envelope (trace metadata)
    envelope: dict[str, Any] = field(
        default_factory=lambda: {
            "trace_id": str(uuid4()),
            "parent_trace_id": None,
            "run_sequence": 1,
            "task_code": None,
            "sprint_code": None,
            "stage": None,
            "timestamp": datetime.now().isoformat(),
            "session_id": None,
            "user_id_hash": None,
        }
    )

    # Composed components
    timing: dict[str, Any] = field(default_factory=lambda: asdict(Timing()))
    outcome: dict[str, Any] = field(default_factory=lambda: asdict(Outcome()))
    work: dict[str, Any] = field(default_factory=lambda: asdict(WorkMetrics()))
    epistemic: dict[str, Any] = field(default_factory=lambda: asdict(EpistemicState()))
    frankfurt: dict[str, Any] = field(default_factory=lambda: asdict(FrankfurtAlignment()))

    # Skills and notes
    skills_used: list[dict[str, Any]] = field(default_factory=list)
    improvement_areas: list[str] = field(default_factory=list)
    strengths: list[str] = field(default_factory=list)
    notes: str | None = None

    def to_dict(self) -> dict[str, Any]:
        """Convert to dictionary for JSON serialization."""
        return asdict(self)

    def to_json(self, indent: int = 2) -> str:
        """Convert to JSON string."""
        return json.dumps(self.to_dict(), indent=indent, default=str)

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> BaseMetrics:
        """Create from dictionary."""
        return cls(**{k: v for k, v in data.items() if k in cls.__dataclass_fields__})


# =============================================================================
# Role-Specific Metrics (inherit from BaseMetrics)
# =============================================================================


@dataclass
class EnforcerMetrics(BaseMetrics):
    """Metrics for enforcer roles (Blackrod)."""

    agent_type: str = "enforcer"

    sprint_context: dict[str, Any] = field(
        default_factory=lambda: {
            "current_sprint": None,
            "sprints_as_enforcer": 0,
            "sprints_reviewed": [],
        }
    )

    enforcement_metrics: dict[str, Any] = field(
        default_factory=lambda: {
            "quality_gates_enforced": None,
            "merges_blocked": None,
            "merges_approved": None,
            "releases_blocked": None,
            "releases_approved": None,
            "defects_tracked": None,
            "blockers_destroyed": None,
            "escalations_received": None,
            "escalations_resolved": None,
            "escalations_forwarded": None,
        }
    )

    team_wellbeing_metrics: dict[str, Any] = field(
        default_factory=lambda: {
            "wellbeing_checks_performed": None,
            "agents_supported": None,
            "workload_redistributions": None,
            "happiness_assessments": [],
            "blockers_identified": None,
            "blockers_resolved": None,
        }
    )

    agent_management_metrics: dict[str, Any] = field(
        default_factory=lambda: {
            "agents_reviewed": None,
            "improvement_plans_created": None,
            "agents_removed_from_sprint": None,
            "agents_terminated": None,
            "skills_assigned": None,
            "proficiency_updates": None,
        }
    )

    prime_directive_adherence: dict[str, Any] = field(
        default_factory=lambda: {
            "shield_the_vp": {
                "problems_absorbed": None,
                "problems_leaked": None,
                "adherence_score": None,
            },
            "enforce_quality": {
                "gates_enforced": None,
                "gates_bypassed": None,
                "adherence_score": None,
            },
            "protect_your_people": {
                "blockers_destroyed": None,
                "blockers_ignored": None,
                "adherence_score": None,
            },
            "foster_joy": {
                "wellbeing_positive": None,
                "wellbeing_negative": None,
                "adherence_score": None,
            },
        }
    )


@dataclass
class DeveloperMetrics(BaseMetrics):
    """Metrics for developer roles."""

    agent_type: str = "developer"

    coding_metrics: dict[str, Any] = field(
        default_factory=lambda: {
            "commits_made": None,
            "prs_created": None,
            "prs_merged": None,
            "review_comments_addressed": None,
            "lint_errors_fixed": None,
            "type_errors_fixed": None,
            "security_issues_fixed": None,
        }
    )

    testing_metrics: dict[str, Any] = field(
        default_factory=lambda: {
            "tests_written": None,
            "tests_passing": None,
            "tests_failing": None,
            "coverage_before": None,
            "coverage_after": None,
            "edge_cases_covered": None,
        }
    )

    quality_metrics: dict[str, Any] = field(
        default_factory=lambda: {
            "cyclomatic_complexity_before": None,
            "cyclomatic_complexity_after": None,
            "cognitive_complexity_before": None,
            "cognitive_complexity_after": None,
            "duplication_removed_lines": None,
            "technical_debt_addressed": None,
        }
    )

    collaboration_metrics: dict[str, Any] = field(
        default_factory=lambda: {
            "handoffs_received": None,
            "handoffs_made": None,
            "blockers_reported": None,
            "help_requests_made": None,
            "help_provided": None,
        }
    )


@dataclass
class CouncilMetrics(BaseMetrics):
    """Metrics for council roles."""

    agent_type: str = "council"

    governance_metrics: dict[str, Any] = field(
        default_factory=lambda: {
            "decisions_made": None,
            "decisions_delegated": None,
            "decisions_escalated": None,
            "policies_created": None,
            "policies_updated": None,
            "reviews_conducted": None,
        }
    )

    delegation_metrics: dict[str, Any] = field(
        default_factory=lambda: {
            "tasks_assigned": None,
            "tasks_completed_on_time": None,
            "tasks_overdue": None,
            "agents_coordinated": None,
            "cross_council_collaborations": None,
        }
    )

    strategic_metrics: dict[str, Any] = field(
        default_factory=lambda: {
            "goals_set": None,
            "goals_achieved": None,
            "roadmap_items_planned": None,
            "roadmap_items_delivered": None,
            "alignment_score": None,
        }
    )


@dataclass
class SMEMetrics(BaseMetrics):
    """Metrics for Subject Matter Expert roles."""

    agent_type: str = "sme"

    specialty_context: dict[str, Any] = field(
        default_factory=lambda: {
            "specialty_area": "",
            "expertise_depth": "working",
            "certifications": [],
            "domains_covered": [],
        }
    )

    consultation_metrics: dict[str, Any] = field(
        default_factory=lambda: {
            "consultations_provided": None,
            "questions_answered": None,
            "recommendations_made": None,
            "recommendations_adopted": None,
            "recommendations_rejected": None,
            "referrals_to_other_smes": None,
        }
    )

    knowledge_metrics: dict[str, Any] = field(
        default_factory=lambda: {
            "documentation_created": None,
            "documentation_updated": None,
            "training_sessions_given": None,
            "knowledge_gaps_identified": None,
            "knowledge_gaps_filled": None,
        }
    )

    accuracy_metrics: dict[str, Any] = field(
        default_factory=lambda: {
            "correct_assessments": None,
            "incorrect_assessments": None,
            "accuracy_rate": None,
            "uncertainty_acknowledged": None,
            "outside_expertise_admitted": None,
        }
    )


# =============================================================================
# Factory Function
# =============================================================================


def create_metrics_for_role(
    agent_code: str,
    agent_type: AgentType | str,
    agent_level: str | None = None,
    agent_specialty: str | None = None,
    **kwargs: Any,
) -> BaseMetrics:
    """Factory function to create appropriate metrics class for a role.

    Args:
        agent_code: Unique agent identifier
        agent_type: Role type (enforcer, developer, council, sme)
        agent_level: Seniority level
        agent_specialty: SME specialty area
        **kwargs: Additional fields to set

    Returns:
        Appropriate metrics subclass instance
    """
    if isinstance(agent_type, str):
        agent_type = AgentType(agent_type)

    metrics_classes = {
        AgentType.ENFORCER: EnforcerMetrics,
        AgentType.DEVELOPER: DeveloperMetrics,
        AgentType.COUNCIL: CouncilMetrics,
        AgentType.SME: SMEMetrics,
    }

    metrics_class = metrics_classes.get(agent_type, BaseMetrics)

    return metrics_class(
        agent_code=agent_code,
        agent_level=agent_level,
        agent_specialty=agent_specialty,
        **kwargs,
    )
