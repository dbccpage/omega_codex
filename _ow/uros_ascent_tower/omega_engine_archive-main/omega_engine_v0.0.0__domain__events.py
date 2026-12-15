"""
--- yaml
id: Λ200
title: domain_events
file_name: events.py
file_location: ~/anomalon/anomalon_kernel/domain/
status: Kinetic
invariance_level: Tier 1
logic_system: Event Sourcing
substrate: Python
green_agent_events:
  - GreenSynthesisCompleted   # Subagent 2, Synthesis Event Contract
  - ResurrectionTriggered    # Subagent 3, Resurrection Event Contract
---
"""

from dataclasses import dataclass, field
from datetime import datetime, timezone
from uuid import uuid4

# Schema-strict event payload per EDD: no generic dict[str, Any] for provenance.
EventMetadata = dict[str, str | int | float | bool | None]


@dataclass(frozen=True, kw_only=True)
class DomainEvent:
    event_id: str = field(default_factory=lambda: str(uuid4()))
    occurred_at: datetime = field(default_factory=lambda: datetime.now(timezone.utc))

@dataclass(frozen=True, kw_only=True)
class SignalReceived(DomainEvent):
    """Raw text signal entering the system (News, Blog, etc)."""
    source: str
    content: str
    metadata: EventMetadata = field(default_factory=dict)

@dataclass(frozen=True, kw_only=True)
class JobPostingReceived(DomainEvent):
    """Raw job posting entering the system."""
    source_url: str
    raw_content: str
    metadata: EventMetadata = field(default_factory=dict)

@dataclass(frozen=True, kw_only=True)
class WolandVerdict(DomainEvent):
    """The Professor's judgment on a signal."""
    subject_id: str
    verdict: str # "Approved" or "rejected"
    reason: str
    metrics: EventMetadata = field(default_factory=dict)

# --- TRACK C: LIFECYCLE CONTRACTS ---

@dataclass(frozen=True, kw_only=True)
class PressCompleted(DomainEvent):
    """The Diamond Press has finished processing an artifact."""
    artifact_id: str
    artifact_path: str
    hardness_score: int
    metadata: EventMetadata = field(default_factory=dict)

@dataclass(frozen=True, kw_only=True)
class LambdaCommitted(DomainEvent):
    """A Lambda function has been committed to the registry."""
    lambda_id: str
    version: str
    author: str
    diff_summary: str

@dataclass(frozen=True, kw_only=True)
class EngineBorn(DomainEvent):
    """An Evolved Engine has been instantiated and persisted to disk."""
    engine_name: str
    file_path: str
    parent_id: str
    dna_hash: str # Hash of the code
    metadata: EventMetadata = field(default_factory=dict)

# --- TRACK G: GREEN AGENT LIFECYCLE ---

@dataclass(frozen=True, slots=True, kw_only=True)
class GreenSynthesisCompleted(DomainEvent):
    """The Green Synthesis Engine has validated an artifact through 4 mandates.

    Fields:
        target_file: Path to the synthesized artifact
        effect: Synthesis effect type (CREATION | EXPANSION | RESURRECTION)
        energy_profile: Energy state (HIGH_KINETIC | CRYSTALLIZED_REST)
        hardness_score: Diamond hardness rating (1-10)
        synthesis_verdict: Final verdict from the Green pipeline (APPROVED | REJECTED | CONDITIONAL)
    """
    target_file: str
    effect: str           # CREATION | EXPANSION | RESURRECTION
    energy_profile: str   # HIGH_KINETIC | CRYSTALLIZED_REST
    hardness_score: int   # 1-10
    synthesis_verdict: str  # APPROVED | REJECTED | CONDITIONAL
    metadata: EventMetadata = field(default_factory=dict)

@dataclass(frozen=True, slots=True, kw_only=True)
class ResurrectionTriggered(DomainEvent):
    """Signals when dead/dormant code is being resurrected through the Green Agent's pipeline."""
    source_artifact: str          # The artifact initiating the resurrection
    resurrection_target: str      # Path/identifier of the dormant code being revived
    energy_delta: float           # Energy change from dormant to kinetic state
    tier_transition: tuple[int, int]  # (from_tier, to_tier) transition during resurrection

@dataclass(frozen=True, kw_only=True)
class VectorsUpserted(DomainEvent):
    """Semantic vectors have been updated/indexed."""
    vector_ids: list[str]
@dataclass(frozen=True, kw_only=True)
class SprintEvaluationStarted(DomainEvent):
    """A sprint evaluation has started (Two-Row Invariant: Row 1)."""
    evaluation_id: str
    agent_code: str
    task_code: str
    sprint_id: int
    schema_version: str
    start_hash: str
    metadata: EventMetadata = field(default_factory=dict)

@dataclass(frozen=True, kw_only=True)
class SprintEvaluationCompleted(DomainEvent):
    """A sprint evaluation has completed (Two-Row Invariant: Row 2)."""
    evaluation_id: str
    start_evaluation_id: str
    agent_code: str
    task_code: str
    sprint_id: int
    brier_score: float | None
    success: bool
    schema_version: str
    metadata: EventMetadata = field(default_factory=dict)
