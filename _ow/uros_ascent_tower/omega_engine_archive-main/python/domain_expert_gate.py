"""
--- yaml
title: domain_expert_gate
file_name: domain_expert_gate.py
file_location: ~/anomalon/anomalon_kernel/application/gates/domain_expert_gate.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Domain Expert Quality Gate

Blocks Diamond Press Phase 4 crystallization until domain experts (physics-prof, math-prof)
have verified content accuracy, rigor, and pedagogical fitness. Enforces structured verdicts
(PASS, CONDITIONAL_PASS, FAIL) with evidence trails.

**Tier:** Quality Gate (Phase 3 → Phase 4 junction)

**Governance:** Part of Sovereign SDLC verification pipeline. Escalates to T7 Yeshua (Truth)
for final philosophical alignment and foundational integrity checks.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from datetime import datetime
from typing import Optional
import uuid

from anomalon_kernel.domain.domain_taxonomy import (
    ExpertDomain,
    detect_domains,
    DomainAssignment,
)

__all__ = [
    "ExpertVerdict",
    "ExpertReview",
    "DomainExpertGate",
]


class ExpertVerdict(str, Enum):
    """Structured verdict from domain expert verification."""

    PASS = "PASS"
    """Content is accurate, rigorous, and pedagogically sound."""

    CONDITIONAL_PASS = "CONDITIONAL_PASS"
    """Content passes with corrections/clarifications needed."""

    FAIL = "FAIL"
    """Content contains errors, inconsistencies, or pedagogical issues."""


@dataclass
class ExpertReview:
    """Expert verification review for a piece of content."""

    review_id: str = field(default_factory=lambda: str(uuid.uuid4()))
    """Unique review identifier."""

    content_id: str
    """ID of content being reviewed."""

    expert_agent: str
    """Expert agent name (e.g., 'physics-prof', 'math-prof')."""

    domain: ExpertDomain
    """Primary domain assigned."""

    verdict: ExpertVerdict
    """PASS | CONDITIONAL_PASS | FAIL."""

    confidence: float
    """Confidence in verdict [0.0, 1.0]."""

    checks_passed: list[str] = field(default_factory=list)
    """List of verification checks that passed."""

    checks_failed: list[str] = field(default_factory=list)
    """List of verification checks that failed (if any)."""

    flagged_issues: list[str] = field(default_factory=list)
    """Potential issues requiring attention."""

    citations: list[str] = field(default_factory=list)
    """References supporting the verdict (papers, textbooks, arXiv)."""

    recommendations: list[str] = field(default_factory=list)
    """Suggested corrections if verdict != PASS."""

    reviewed_at: str = field(default_factory=lambda: datetime.utcnow().isoformat())
    """Timestamp of review (ISO 8601)."""

    reviewer_notes: str = ""
    """Free-form notes from the expert."""

    multi_domain_flags: list[str] = field(default_factory=list)
    """Cross-domain interaction warnings."""

    def is_approved(self) -> bool:
        """Returns True if content is approved (PASS or CONDITIONAL_PASS)."""
        return self.verdict in (ExpertVerdict.PASS, ExpertVerdict.CONDITIONAL_PASS)

    def __repr__(self) -> str:
        """Formatted representation."""
        return (
            f"ExpertReview(expert={self.expert_agent}, domain={self.domain.value}, "
            f"verdict={self.verdict.value}, confidence={self.confidence:.2f})"
        )


@dataclass
class DomainExpertGate:
    """
    Quality gate enforcing domain expert verification before content crystallization.

    Integrates with Diamond Press Phase 3 (Jester Red Team audit) to ensure
    content passes both adversarial testing AND domain-expert rigor checks.

    Flow:
    1. Content arrives from Phase 3 (post-Jester audit)
    2. Domain taxonomy auto-detects primary domain(s)
    3. Route to appropriate expert agent(s) (physics-prof, math-prof, etc.)
    4. Expert executes verification skill (physics, mathematics, etc.)
    5. Expert returns structured ExpertReview with verdict
    6. If PASS or CONDITIONAL_PASS → advance to Phase 4 (Crystallization)
    7. If FAIL → reject, flag for revision, escalate to blackrod (enforcement)
    8. If multi-domain + tension → escalate to Woland (Blue Team architecture audit)
    """

    gate_id: str = field(default_factory=lambda: str(uuid.uuid4()))
    """Unique gate instance ID."""

    content_id: str
    """ID of content being validated."""

    domain_assignment: DomainAssignment
    """Domain detection result."""

    expert_reviews: dict[ExpertDomain, ExpertReview] = field(default_factory=dict)
    """Reviews from domain experts per domain."""

    overall_verdict: Optional[ExpertVerdict] = None
    """Final verdict after all expert reviews."""

    created_at: str = field(default_factory=lambda: datetime.utcnow().isoformat())
    """Gate creation timestamp."""

    is_blocked: bool = False
    """True if gate blocks content advancement."""

    blockage_reason: str = ""
    """Explanation if gate is blocked."""

    def add_expert_review(self, review: ExpertReview) -> None:
        """
        Register expert review.

        Args:
            review: ExpertReview from domain expert.
        """
        self.expert_reviews[review.domain] = review
        self._compute_overall_verdict()

    def _compute_overall_verdict(self) -> None:
        """Compute overall verdict from all expert reviews."""
        if not self.expert_reviews:
            self.overall_verdict = None
            self.is_blocked = False
            return

        # If any expert says FAIL → gate blocks
        if any(
            r.verdict == ExpertVerdict.FAIL for r in self.expert_reviews.values()
        ):
            self.overall_verdict = ExpertVerdict.FAIL
            self.is_blocked = True
            failed_experts = [
                e.expert_agent
                for e in self.expert_reviews.values()
                if e.verdict == ExpertVerdict.FAIL
            ]
            self.blockage_reason = (
                f"Domain expert(s) rejected content: {', '.join(failed_experts)}"
            )
            return

        # If all say PASS → content approved
        if all(
            r.verdict == ExpertVerdict.PASS for r in self.expert_reviews.values()
        ):
            self.overall_verdict = ExpertVerdict.PASS
            self.is_blocked = False
            return

        # Mixed: some PASS, some CONDITIONAL_PASS → CONDITIONAL_PASS overall
        self.overall_verdict = ExpertVerdict.CONDITIONAL_PASS
        self.is_blocked = False

    def is_approved(self) -> bool:
        """Returns True if gate approves content advancement."""
        return (
            self.overall_verdict
            in (ExpertVerdict.PASS, ExpertVerdict.CONDITIONAL_PASS)
            and not self.is_blocked
        )

    def get_corrections_summary(self) -> str:
        """Return human-readable summary of corrections needed (if CONDITIONAL_PASS)."""
        if self.overall_verdict != ExpertVerdict.CONDITIONAL_PASS:
            return ""

        corrections = []
        for review in self.expert_reviews.values():
            if review.recommendations:
                corrections.append(
                    f"\n**{review.expert_agent} ({review.domain.value}):**"
                )
                for rec in review.recommendations:
                    corrections.append(f"  - {rec}")

        return "\n".join(corrections) if corrections else ""

    def get_expert_summary(self) -> str:
        """Return human-readable summary of all expert reviews."""
        lines = [
            f"Domain Expert Gate ({self.gate_id})",
            f"Content ID: {self.content_id}",
            f"Primary Domain: {self.domain_assignment.primary_domain.value}",
            f"Overall Verdict: {self.overall_verdict.value if self.overall_verdict else 'PENDING'}",
            f"Approved: {self.is_approved()}",
            "",
            "Expert Reviews:",
        ]

        for domain, review in self.expert_reviews.items():
            lines.append(f"\n  {review.expert_agent} ({domain.value}):")
            lines.append(f"    Verdict: {review.verdict.value}")
            lines.append(f"    Confidence: {review.confidence:.2%}")
            if review.checks_passed:
                lines.append(f"    ✓ Checks Passed: {len(review.checks_passed)}")
            if review.checks_failed:
                lines.append(f"    ✗ Checks Failed: {len(review.checks_failed)}")
                for check in review.checks_failed[:3]:  # Show first 3
                    lines.append(f"      - {check}")
            if review.flagged_issues:
                lines.append(f"    ⚠ Flagged Issues: {len(review.flagged_issues)}")
                for issue in review.flagged_issues[:2]:  # Show first 2
                    lines.append(f"      - {issue}")

        if self.domain_assignment.cross_domain_flags:
            lines.append("\nCross-Domain Flags:")
            for flag in self.domain_assignment.cross_domain_flags:
                lines.append(f"  ⚠ {flag}")

        return "\n".join(lines)

    def __repr__(self) -> str:
        """Formatted representation."""
        return (
            f"DomainExpertGate(content={self.content_id}, "
            f"verdict={self.overall_verdict.value if self.overall_verdict else 'PENDING'}, "
            f"approved={self.is_approved()}, blocked={self.is_blocked})"
        )


def create_domain_expert_gate(content_id: str, content: str) -> DomainExpertGate:
    """
    Create and initialize a domain expert gate for content.

    Automatically detects domains and prepares gate for expert review routing.

    Args:
        content_id: Unique identifier for the content
        content: The content text to be verified

    Returns:
        Initialized DomainExpertGate ready for expert reviews
    """
    domain_assignment = detect_domains(content)

    gate = DomainExpertGate(
        content_id=content_id,
        domain_assignment=domain_assignment,
    )

    return gate


def route_to_expert_agent(
    domain_assignment: DomainAssignment,
) -> list[str]:
    """
    Route content to appropriate expert agent(s) based on domain detection.

    Args:
        domain_assignment: Result of domain taxonomy detection

    Returns:
        List of expert agent names to invoke
    """
    agent_map = {
        ExpertDomain.QUANTUM_MECHANICS: "physics-prof",
        ExpertDomain.QUANTUM_FIELD_THEORY: "physics-prof",
        ExpertDomain.QUANTUM_GRAVITY: "physics-prof",
        ExpertDomain.CONFORMAL_FIELD_THEORY: "physics-prof",
        ExpertDomain.QUANTUM_COMPUTING: "physics-prof",
        ExpertDomain.RELATIVITY: "physics-prof",
        ExpertDomain.THERMODYNAMICS: "physics-prof",
        ExpertDomain.CATEGORY_THEORY: "math-prof",
        ExpertDomain.TOPOS_THEORY: "math-prof",
        ExpertDomain.HOMOLOGICAL_ALGEBRA: "math-prof",
        ExpertDomain.FORMAL_LOGIC: "math-prof",
        ExpertDomain.REAL_ANALYSIS: "math-prof",
        ExpertDomain.ABSTRACT_ALGEBRA: "math-prof",
        ExpertDomain.ALGEBRAIC_TOPOLOGY: "math-prof",
        ExpertDomain.DISCRETE_MATHEMATICS: "math-prof",
        ExpertDomain.COMPUTATIONAL_METHODS: "math-prof",
        ExpertDomain.MATHEMATICAL_PHYSICS: "physics-prof",  # Default to physics for cross-domain
        ExpertDomain.FOUNDATIONAL_MATHEMATICS: "math-prof",
    }

    agents = set()

    # Route primary domain
    agents.add(agent_map.get(domain_assignment.primary_domain, "physics-prof"))

    # Route all significant secondary domains if multidomain
    if domain_assignment.is_multidomain:
        for domain, confidence in domain_assignment.all_domains.items():
            if confidence >= 0.15:  # Threshold for secondary routing
                agents.add(agent_map.get(domain, "physics-prof"))

    return sorted(list(agents))
