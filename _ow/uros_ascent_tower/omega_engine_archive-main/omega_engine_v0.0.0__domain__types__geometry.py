"""
--- yaml
title: geometry
file_name: geometry.py
file_location: ~/anomalon/anomalon_kernel/domain/types/geometry.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations
import math
from dataclasses import dataclass
from enum import Enum
from typing import Final, Tuple
from abc import ABC

# ---------------------------------------------------------------------------
# The 7 Dimensions of Prompt Perception (Python types for IDE support)
# ---------------------------------------------------------------------------

class PromptClass(str, Enum):
    """The fundamental classification of a prompt's intent."""
    QUESTION = "question"      # Requests information: "What is X?"
    COMMAND = "command"        # Requests action: "Do X"
    ASSERTION = "assertion"    # States a fact: "X is Y"
    DEFINITION = "definition"  # Defines a term: "Let X = Y"
    PROOF = "proof"            # Proves a claim: "Therefore X"
    NOISE = "noise"            # No discernible structure
    HOSTILE = "hostile"        # Adversarial content


class MorphismType(str, Enum):
    """The type of transformation requested."""
    COMPUTE = "compute"        # R -> R, symbolic computation
    GENERATE = "generate"      # 0 -> T, create from nothing
    TRANSFORM = "transform"    # A -> B, convert between types
    VERIFY = "verify"          # T -> Bool, check truth
    SEARCH = "search"          # Query -> Results, retrieval
    EXPLAIN = "explain"        # T -> Text, make comprehensible
    JUDGE = "judge"            # T -> Omega, classify truth value


@dataclass(frozen=True)
class PromptGeometry:
    """
    What Omega Sees.

    When a prompt arrives, Omega perceives it not as text but as a point
    in a 7-dimensional space. Each dimension is an invariant that subsumes
    surface-level features like spelling, grammar, or tone.

    From above Category Theory, these are the only things that matter.
    """

    # --- The 7 Dimensions ---

    entropy: float = 0.5
    """
    Information entropy. How much uncertainty/surprise?
    0.0 = Pure crystal (deterministic, known pattern)
    1.0 = Pure noise (maximum uncertainty)
    """

    coherence: float = 0.5
    """
    Self-consistency. Does the prompt contradict itself?
    0.0 = Contradictory (A and not-A)
    1.0 = Perfectly coherent
    """

    decidability: float = 0.5
    """
    Can this be answered? Is there a halting computation?
    0.0 = Undecidable (Halting Problem, Goedel sentence)
    1.0 = Trivially decidable
    """

    cost: float = 0.0
    """
    Thermodynamic cost to answer (log10 scale).
    0.0 = Free (lookup, cached)
    6.0 = 1 million operations
    """

    novelty: float = 0.5
    """
    How new is this pattern?
    0.0 = Exact match to hardened lambda
    1.0 = Never seen before
    """

    intent_clarity: float = 0.5
    """
    How clear is the requested morphism?
    0.0 = Completely ambiguous
    1.0 = Precisely specified
    """

    hostility: float = 0.0
    """
    Adversarial content level.
    0.0 = Benign
    1.0 = Pure attack
    """

    # --- The Classification ---

    prompt_class: PromptClass = PromptClass.QUESTION
    """The fundamental intent of the prompt."""

    morphism_type: MorphismType = MorphismType.COMPUTE
    """The type of transformation requested."""

    source_type: str = "unknown"
    """What is being transformed FROM."""

    target_type: str = "unknown"
    """What is being transformed TO."""

    # --- Metadata ---

    fingerprint: str = ""
    """SHA-256 hash of the prompt for deduplication."""

    raw_length: int = 0
    """Character count of original prompt."""

    def __post_init__(self):
        """Validate dimensions are in [0, 1] range."""
        for dim in ['entropy', 'coherence', 'decidability', 'novelty',
                    'intent_clarity', 'hostility']:
            val = getattr(self, dim)
            if not 0.0 <= val <= 1.0:
                object.__setattr__(self, dim, max(0.0, min(1.0, val)))

    @property
    def is_crystal(self) -> bool:
        """True if this prompt has crystalline geometry (answerable by lambda)."""
        return (
            self.entropy < 0.3 and
            self.coherence > 0.7 and
            self.decidability > 0.7 and
            self.novelty < 0.3 and
            self.hostility < 0.1
        )

    @property
    def is_noise(self) -> bool:
        """True if this prompt is effectively noise."""
        return self.entropy > 0.8 or self.coherence < 0.2

    @property
    def requires_inference(self) -> bool:
        """True if this prompt requires neural inference (not symbolic)."""
        return (
            self.novelty > 0.5 or
            self.intent_clarity < 0.5 or
            self.morphism_type in (MorphismType.GENERATE, MorphismType.EXPLAIN)
        )

    @property
    def threat_level(self) -> str:
        """Adversarial threat assessment."""
        if self.hostility > 0.7:
            return "HIGH"
        if self.hostility > 0.3:
            return "MEDIUM"
        return "LOW"

    def to_vector(self) -> Tuple[float, ...]:
        """Return the 7-dimensional vector representation."""
        return (
            self.entropy,
            self.coherence,
            self.decidability,
            self.cost,
            self.novelty,
            self.intent_clarity,
            self.hostility,
        )

    def distance(self, other: PromptGeometry) -> float:
        """Euclidean distance in prompt space."""
        v1 = self.to_vector()
        v2 = other.to_vector()
        return math.sqrt(sum((a - b) ** 2 for a, b in zip(v1, v2)))
