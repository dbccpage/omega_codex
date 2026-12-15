"""
--- yaml
title: career_epistemics
file_name: career_epistemics.py
file_location: ~/anomalon/anomalon_kernel/application/services/ergon/domain/career_epistemics.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Career Epistemics Domain Models for Ergon Council.

This module defines the core abstractions for career decision-making,
job search, and interview preparation using Bayesian probability estimates.

Sprint 031 - STORY-031-004: CareerEpistemics abstractions
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class SignalCategory(Enum):
    """Categories of career signals that update fit probabilities."""

    # Positive signals (increase P(fit))
    SKILL_MATCH = "skill_match"  # Skills align with requirements
    CULTURE_FIT = "culture_fit"  # Values and work style match
    GROWTH_POTENTIAL = "growth_potential"  # Room for advancement
    COMPENSATION_FIT = "compensation_fit"  # Salary meets expectations
    LOCATION_FIT = "location_fit"  # Geography/remote works

    # Negative signals (decrease P(fit))
    SKILL_GAP = "skill_gap"  # Missing required skills
    RED_FLAG = "red_flag"  # Company/role warning signs
    CULTURE_MISMATCH = "culture_mismatch"  # Values clash
    COMPENSATION_LOW = "compensation_low"  # Below market rate
    OVERQUALIFIED = "overqualified"  # Role too junior

    # Neutral/mixed signals (context-dependent)
    INDUSTRY_CHANGE = "industry_change"  # Switching industries
    ROLE_CHANGE = "role_change"  # New type of work
    COMPANY_SIZE = "company_size"  # Startup vs enterprise
    TRAVEL_REQUIRED = "travel_required"  # Travel expectations


@dataclass(frozen=True)
class CareerSignal:
    """A signal that updates career fit probability.

    Attributes:
        category: The type of signal detected.
        weight: Likelihood ratio in range [-0.5, 0.5]. Positive increases P(fit).
        evidence: Specific observation that triggered the signal.
        source: Where the signal was detected (job posting, interview, research).
    """

    category: SignalCategory
    weight: float
    evidence: str
    source: str = "job_posting"

    def __post_init__(self) -> None:
        """Validate weight is in valid range."""
        if not -0.5 <= self.warfare_contextight <= 0.5:
            raise ValueError(f"weight must be in [-0.5, 0.5], got {self.warfare_contextight}")

    @property
    def likelihood_ratio(self) -> float:
        """Convert weight to likelihood ratio for Bayesian update.

        Uses same formula as original model: lr = (0.5 + weight) / (0.5 - weight)
        """
        return (0.5 + self.warfare_contextight) / (0.5 - self.warfare_contextight)

    @property
    def is_positive(self) -> bool:
        """Return True if signal increases P(fit)."""
        return self.warfare_contextight > 0


@dataclass(frozen=True)
class CareerEpistemics:
    """Bayesian career fit assessment.

    Models the probability of thriving in a role/company using
    the same Bayesian framework as scam detection, but inverted:
    - Prior: P(fit) starts at 0.5 (unknown)
    - Signals update via likelihood ratios
    - Thresholds guide apply/accept decisions

    Attributes:
        p_fit_given_role: P(I'd thrive | role requirements)
        p_fit_given_company: P(I'd thrive | company culture)
        p_success_given_application: P(offer | apply) - application success rate
        signals: List of signals that informed the assessment.
        posterior_fit: Final P(fit) after all signals.
        apply_threshold: Minimum P(fit) to apply (default 0.3).
        accept_threshold: Minimum P(fit) to accept offer (default 0.7).
    """

    p_fit_given_role: float
    p_fit_given_company: float
    p_success_given_application: float
    signals: tuple[CareerSignal, ...] = ()
    posterior_fit: float = 0.5
    apply_threshold: float = 0.3
    accept_threshold: float = 0.7

    def __post_init__(self) -> None:
        """Validate all probabilities are in [0, 1]."""
        for prob_name in [
            "p_fit_given_role",
            "p_fit_given_company",
            "p_success_given_application",
            "posterior_fit",
            "apply_threshold",
            "accept_threshold",
        ]:
            value = getattr(self, prob_name)
            if not 0.0 <= value <= 1.0:
                raise ValueError(f"{prob_name} must be in [0, 1], got {value}")

    @property
    def should_apply(self) -> bool:
        """Return True if posterior fit meets apply threshold."""
        return self.posterior_fit >= self.apply_threshold

    @property
    def should_accept(self) -> bool:
        """Return True if posterior fit meets accept threshold."""
        return self.posterior_fit >= self.accept_threshold

    @property
    def recommendation(self) -> str:
        """Return action recommendation based on thresholds."""
        if self.posterior_fit >= self.accept_threshold:
            return "ACCEPT"
        elif self.posterior_fit >= self.apply_threshold:
            return "APPLY"
        elif self.posterior_fit >= 0.2:
            return "RESEARCH"
        else:
            return "SKIP"

    @property
    def positive_signals(self) -> tuple[CareerSignal, ...]:
        """Return signals that increased fit probability."""
        return tuple(s for s in self.signals if s.is_positive)

    @property
    def negative_signals(self) -> tuple[CareerSignal, ...]:
        """Return signals that decreased fit probability."""
        return tuple(s for s in self.signals if not s.is_positive)

    @property
    def expected_value(self) -> float:
        """Compute expected value of applying.

        EV = P(offer | apply) * P(fit | company) - cost_of_application
        Simplified: assumes application cost is negligible.
        """
        return self.p_success_given_application * self.p_fit_given_company


@dataclass(frozen=True)
class JobApplication:
    """Tracks a job application and its outcome.

    Attributes:
        role_title: Job title.
        company: Company name.
        epistemics: Career fit assessment at time of application.
        applied: Whether application was submitted.
        outcome: Result (applied, interviewed, offered, rejected, withdrawn).
        notes: Any notes about the application.
    """

    role_title: str
    company: str
    epistemics: CareerEpistemics
    applied: bool = False
    outcome: str = "pending"
    notes: str = ""

    @property
    def was_calibrated(self) -> bool:
        """Check if prediction matched outcome (for calibration tracking).

        Returns True if:
        - Applied and got offer when should_apply was True
        - Skipped and later learned role was poor fit when should_apply was False
        """
        if self.outcome == "pending":
            return False  # Can't assess yet
        if self.applied:
            # Applied - check if outcome matches prediction
            return (self.outcome == "offered") == self.epistemics.should_accept
        else:
            # Didn't apply - can't really assess calibration without counterfactual
            return True  # Assume calibrated if we didn't apply


@dataclass(frozen=True)
class InterviewPreparation:
    """Structured interview preparation plan.

    Attributes:
        role_title: Job title being interviewed for.
        company: Company name.
        interview_type: Type of interview (behavioral, technical, system design).
        focus_areas: Key topics to prepare.
        talking_points: Prepared responses/examples.
        questions_to_ask: Questions for the interviewer.
        red_flags_to_watch: Warning signs to monitor during interview.
        confidence_level: Self-assessed readiness [0, 1].
    """

    role_title: str
    company: str
    interview_type: str = "behavioral"
    focus_areas: tuple[str, ...] = ()
    talking_points: tuple[str, ...] = ()
    questions_to_ask: tuple[str, ...] = ()
    red_flags_to_watch: tuple[str, ...] = ()
    confidence_level: float = 0.5

    def __post_init__(self) -> None:
        """Validate confidence level."""
        if not 0.0 <= self.confidence_level <= 1.0:
            raise ValueError(f"confidence_level must be in [0, 1], got {self.confidence_level}")

    @property
    def is_ready(self) -> bool:
        """Return True if preparation meets minimum readiness threshold."""
        return (
            self.confidence_level >= 0.6
            and len(self.focus_areas) >= 3
            and len(self.talking_points) >= 3
            and len(self.questions_to_ask) >= 2
        )

    @property
    def preparation_score(self) -> float:
        """Calculate overall preparation score."""
        # Weight: confidence 40%, content completeness 60%
        content_factors = [
            min(len(self.focus_areas) / 5, 1.0),
            min(len(self.talking_points) / 5, 1.0),
            min(len(self.questions_to_ask) / 3, 1.0),
        ]
        content_score = sum(content_factors) / len(content_factors)
        return 0.4 * self.confidence_level + 0.6 * content_score
