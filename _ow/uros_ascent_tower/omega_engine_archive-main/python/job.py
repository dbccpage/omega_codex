"""
--- yaml
id: Λ45
title: sovereign_job_market
file_name: job.py
file_location: ~/anomalon/anomalon_kernel/domain/entities/
status: Crystallized
invariance_level: Tier 1
logic_system: Epistemic Market Theory
substrate: Python
---
"""

from dataclasses import dataclass, field
from datetime import datetime
from typing import List, Optional
from uuid import UUID, uuid4

# from anomalon_kernel.domain.invariants.catkit.val_obj import ValueObject # Future: Formal Value Objects

@dataclass(frozen=True)
class EpistemicMetrics:
    """The measurable truth-value of a job posting."""
    bullshit_score: float = 0.0  # 0.0 = Pure Truth, 1.0 = Pure Corporate Speak
    magic_gap: float = 1.0       # 0.0 = Hard Constraints match Adjectives
    is_stable: bool = False      # True if survived the Jester's audit
    ai_generated_prob: float = 0.0

@dataclass
class JobPosting:
    """
    SOVEREIGN ENTITY: The Territory (Projected).
    Represents a specific role in the economic manifold.
    """
    id: UUID = field(default_factory=uuid4)
    source_url: str = ""
    raw_html: str = ""
    cleaned_text: str = ""

    # The Epistemic State
    metrics: EpistemicMetrics = field(default_factory=EpistemicMetrics)

    # Metadata
    title: str = ""
    company: str = ""
    is_ghost: bool = False
    last_verified_at: Optional[datetime] = None

    # Structural Invariants (The "Hard" Requirements)
    constraints: List[str] = field(default_factory=list) # e.g. "5 years Rust"
    signifiers: List[str] = field(default_factory=list)  # e.g. "Rockstar"

@dataclass
class JobSeeker:
    """
    SOVEREIGN ENTITY: The Human (or Agent).
    Represents an intent to work within the manifold.
    """
    id: UUID = field(default_factory=uuid4)
    display_name: str = "Anonymous Pilgrim"
    contact_hash: str = ""

    # Proof of Humanity / Agent Honesty
    human_proof_token: Optional[UUID] = None
    is_ai_agent: bool = False

    reputation_score: float = 10.0

    def is_verified_human(self) -> bool:
        return self.human_proof_token is not None and not self.is_ai_agent

@dataclass(kw_only=True)
class JobApplication:
    """
    THE ENACTMENT: A Morphism from Seeker to Posting.
    """
    id: UUID = field(default_factory=uuid4)
    posting_id: UUID
    seeker_id: UUID
    status: str = "pending"
    cognitive_exploit_result: bool = False # from WAR engine
