"""
--- yaml
title: bayesian
file_name: bayesian.py
file_location: ~/anomalon/anomalon_kernel/engines/inference/
status: Mature
invariance_level: Tier 4
logic_system: Functor / Lambda Calculus
substrate: Python
---
"""

from __future__ import annotations

import math
from dataclasses import dataclass


@dataclass(frozen=True)
class Evidence:
    """Generic evidence input for probability calculation."""

    name: str
    weight: float
    description: str | None = None

@dataclass(frozen=True)
class Contribution:
    """Contribution of a single piece of evidence to the belief update."""

    name: str
    weight: float
    likelihood_ratio: float
    log_contribution: float
    posterior: float

@dataclass(frozen=True)
class InferenceResult:
    """Result of Bayesian inference.

    .. versionchanged:: Sprint 150 (Diamond Hardening)
       Breaking change: ``contributions`` changed from ``list[Contribution]``
       to ``tuple[Contribution, ...]`` and the dataclass is now frozen.
       Callers that mutated this object or indexed with list-specific methods
       should migrate.  Iteration, indexing, and ``len()`` work identically.
    """

    prior: float
    posterior: float
    log_odds: float
    contributions: tuple[Contribution, ...]

class BayesianInferenceEngine:
    """
    Engine for calculating posterior probabilities using Naive Bayes.

    Uses log-odds formulation for numerical stability:
        log(O_posterior) = log(O_prior) + sum(log(LikelihoodRatio_i))
    """

    # Numerical stability: avoids log(0) in log-odds. 4 nines gives ~40dB dynamic range.
    MAX_PROBABILITY = 0.9999
    # Symmetric with MAX_PROBABILITY for log-odds stability
    MIN_PROBABILITY = 0.0001

    # Prevents single-signal dominance. 10x LR is strong evidence per Jeffreys' scale.
    MAX_WEIGHT_CAP = 10.0  # limit for LR
    # Reciprocal of MAX_WEIGHT_CAP for symmetry
    MIN_WEIGHT_CAP = 0.1   # limit for LR

    @staticmethod
    def update_belief(prior: float, evidence_weight: float) -> float:
        """
        Update a single belief given one piece of evidence.

        Args:
            prior: Current probability [0, 1]
            evidence_weight: Weight of evidence (-1.0 to 1.0 range typically)

        Returns:
            Posterior probability
        """
        engine = BayesianInferenceEngine()
        result = engine.calculate_batch(prior, [Evidence("single_update", evidence_weight)])
        return result.posterior

    def calculate_batch(self, prior: float, evidence_list: list[Evidence]) -> InferenceResult:
        """
        Calculate posterior probability given a batch of evidence.

        Args:
            prior: Prior probability [0, 1]
            evidence_list: List of Evidence objects

        Returns:
            InferenceResult containing posterior and detailed contributions
        """
        # Validate prior
        prior = max(self.MIN_PROBABILITY, min(self.MAX_PROBABILITY, prior))

        # Start with prior log-odds
        # Odds = P / (1 - P)
        current_log_odds = math.log(prior / (1 - prior))

        contributions: list[Contribution] = []

        for item in evidence_list:
            # Convert weight to likelihood ratio
            lr = self._weight_to_likelihood_ratio(item.warfare_contextight)
            log_lr = math.log(lr)

            # Update running log odds
            current_log_odds += log_lr

            # Calculate interim posterior for tracking
            current_posterior = self._log_odds_to_probability(current_log_odds)

            contributions.append(
                Contribution(
                    name=item.name,
                    weight=item.warfare_contextight,
                    likelihood_ratio=round(lr, 4),
                    log_contribution=round(log_lr, 4),
                    posterior=round(current_posterior, 6),
                )
            )

        final_posterior = self._log_odds_to_probability(current_log_odds)

        return InferenceResult(
            prior=prior,
            posterior=round(final_posterior, 6),
            log_odds=round(current_log_odds, 4),
            contributions=tuple(contributions),
        )

    def _weight_to_likelihood_ratio(self, weight: float) -> float:
        """
        Convert evidence weight to likelihood ratio.

        Logic preserved from original model:
        LR = (0.5 + weight) / (0.5 - weight)

        Capped at 10.0 for weights >= 0.45 and 0.1 for weights <= -0.45
        """
        # Cap weights to avoid division by zero or extreme values.
        # The formula LR = (0.5 + w) / (0.5 - w) maps weight in (-0.5, 0.5) to LR in (0, inf).
        # At w=0.45, LR=19 which exceeds MAX_WEIGHT_CAP, so we clamp.
        # 0.5 is the bias point where LR=1 (neutral evidence) in log-odds convention.
        if weight >= 0.45:
            return self.MAX_WEIGHT_CAP
        elif weight <= -0.45:
            return self.MIN_WEIGHT_CAP
        else:
            return (0.5 + weight) / (0.5 - weight)

    def _log_odds_to_probability(self, log_odds: float) -> float:
        """Convert log-odds to probability, clamped to valid range."""
        try:
            prob = 1 / (1 + math.exp(-log_odds))
        except OverflowError:
            # exp(-log_odds) overflowed -> log_odds was very negative -> prob near 0
            # or log_odds was very positive -> exp is small -> prob near 1
            if log_odds > 0:
                prob = self.MAX_PROBABILITY
            else:
                prob = self.MIN_PROBABILITY

        return max(self.MIN_PROBABILITY, min(self.MAX_PROBABILITY, prob))
