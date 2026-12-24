"""
--- yaml
title: sbe_detector
file_name: sbe_detector.py
file_location: ~/anomalon/anomalon_kernel/omega_py/sbe_detector.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  Break Detection -- Sprint 120, STORY-120-004.
  Mahalanobis-distance-based divergence detection between cognitive states.
  Flags adversarial drift and hallucinations as symmetry violations.
---
"""

from __future__ import annotations

import logging
from dataclasses import dataclass

try:
    import numpy as np

    HAS_NUMPY = True
except ImportError:
    np = None  # type: ignore[assignment]
    HAS_NUMPY = False

from anomalon_kernel.omega_py.sbe_embedder import HilbertMapper, compute_coherence, compute_entropy

from anomalon_kernel.omega_py.sbe import CognitiveState, SBEConfig

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BreakReport:
    """Result of a divergence detection check.

    Attributes:
        distance: Mahalanobis (or Euclidean) distance between prior and new.
        threshold: The configured distance threshold.
        violated: Whether the distance exceeds the threshold.
        break_type: Classification of the break.
        evidence: Human-readable description.
        prior_coherence: Coherence of the prior state.
        new_coherence: Coherence of the new claim.
    """

    distance: float
    threshold: float
    violated: bool
    break_type: str  # adversarial_drift, entropy_spike, coherence_collapse, orthogonal_jump
    evidence: str
    prior_coherence: float
    new_coherence: float


# ---------------------------------------------------------------------------
# Detection logic
# ---------------------------------------------------------------------------


def _classify_break(
    distance: float,
    threshold: float,
    prior_entropy: float,
    new_entropy: float,
    prior_coherence: float,
    new_coherence: float,
    config: SBEConfig,
) -> str:
    """Classify the type of symmetry break based on metrics."""
    coherence_drop = prior_coherence - new_coherence

    if new_entropy > config.entropy_threshold and new_entropy > prior_entropy * 1.5:
        return "entropy_spike"
    if coherence_drop > config.coherence_threshold:
        return "coherence_collapse"
    if distance > threshold * 1.5:
        return "orthogonal_jump"
    return "adversarial_drift"


def _mahalanobis_distance(
    v1: np.ndarray,
    v2: np.ndarray,
    cov_inv: np.ndarray | None = None,
) -> float:
    """Compute Mahalanobis distance between two vectors.

    When *cov_inv* is ``None``, falls back to Euclidean distance
    (identity covariance).
    """
    diff = v1 - v2
    if cov_inv is not None:
        return float(np.sqrt(diff @ cov_inv @ diff))
    return float(np.linalg.norm(diff))


def detect_divergence(
    prior: CognitiveState,
    new_claim: str,
    mapper: HilbertMapper,
    config: SBEConfig | None = None,
    cov_inv: np.ndarray | None = None,
) -> BreakReport:
    """Detect divergence between a prior cognitive state and a new claim.

    Args:
        prior: Existing CognitiveState.
        new_claim: Text of the new claim to check.
        mapper: HilbertMapper (or MockHilbertMapper) for embedding.
        config: SBE configuration (uses defaults if None).
        cov_inv: Optional inverse covariance matrix for Mahalanobis.

    Returns:
        BreakReport with distance, classification, and evidence.
    """
    config = config or SBEConfig()

    new_vec = mapper.embed(new_claim)
    new_coherence = compute_coherence(new_vec)
    new_entropy = compute_entropy(new_vec)
    prior_entropy = compute_entropy(prior.hilbert_point)

    distance = _mahalanobis_distance(prior.hilbert_point, new_vec, cov_inv)
    violated = distance > config.distance_threshold

    break_type = _classify_break(
        distance=distance,
        threshold=config.distance_threshold,
        prior_entropy=prior_entropy,
        new_entropy=new_entropy,
        prior_coherence=prior.coherence,
        new_coherence=new_coherence,
        config=config,
    )

    evidence = (
        f"distance={distance:.4f} (threshold={config.distance_threshold}), "
        f"prior_coherence={prior.coherence:.4f}, new_coherence={new_coherence:.4f}, "
        f"prior_entropy={prior_entropy:.4f}, new_entropy={new_entropy:.4f}"
    )

    return BreakReport(
        distance=distance,
        threshold=config.distance_threshold,
        violated=violated,
        break_type=break_type,
        evidence=evidence,
        prior_coherence=prior.coherence,
        new_coherence=new_coherence,
    )


# ---------------------------------------------------------------------------
# BreakDetector class (stateful wrapper)
# ---------------------------------------------------------------------------


class BreakDetector:
    """Stateful break detector that remembers configuration.

    Wraps ``detect_divergence`` for convenient repeated use.
    """

    def __init__(
        self,
        mapper: HilbertMapper,
        config: SBEConfig | None = None,
        cov_inv: np.ndarray | None = None,
    ) -> None:
        self.mapper = mapper
        self.config = config or SBEConfig()
        self.cov_inv = cov_inv

    def detect(self, prior: CognitiveState, new_claim: str) -> BreakReport:
        """Run divergence detection."""
        return detect_divergence(
            prior=prior,
            new_claim=new_claim,
            mapper=self.mapper,
            config=self.config,
            cov_inv=self.cov_inv,
        )

    def detect_batch(self, prior: CognitiveState, claims: list[str]) -> list[BreakReport]:
        """Run detection for multiple claims against the same prior."""
        return [self.detect(prior, claim) for claim in claims]
