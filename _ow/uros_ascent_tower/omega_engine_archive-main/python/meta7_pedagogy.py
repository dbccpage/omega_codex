"""
--- yaml
title: meta7_pedagogy
file_name: meta7_pedagogy.py
file_location: anomalon_kernel/domain/rules/
status: Mature
invariance_level: Tier 8a
logic_system: Pedagogical-Linguistic Engine (Lambdas 61-65)
substrate: Python
---

META7: PEDAGOGICAL-LINGUISTIC ENGINE
====================================

Governance for Magic Gap, scaffold coherence, and prerequisite coverage.
M_gap = I_intrinsic / (I_intrinsic + S_extrinsic); flag if > 0.4 (Stabilizer vs Magic State).
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import List, Optional

from anomalon_kernel.domain.rules.meta9_rules import Issue

__all__ = [
    "ContentEvaluation",
    "MagicGapScore",
    "Meta7Pedagogy",
    "ScaffoldSpec",
    "validate_magic_gap",
    "validate_prerequisite_coverage",
    "validate_scaffold_coherence",
]

# Thresholds from meta7_pedagogy codex
MAGIC_GAP_THRESHOLD: float = 0.4
PREREQUISITE_COVERAGE_THRESHOLD: float = 0.8


class ConceptType(str, Enum):
    """Concept type for scaffold template mapping."""

    CLASSICAL = "classical"
    PROTOTYPE = "prototype"
    COMPOSITIONAL = "compositional"


@dataclass(frozen=True)
class MagicGapScore:
    """Magic Gap: intrinsic vs extrinsic support; score and verdict (Stabilizer/Magic)."""

    intrinsic: float
    extrinsic: float
    score: float
    verdict: str


@dataclass(frozen=True)
class ScaffoldSpec:
    """Specification linking concept type to scaffold template and Bloom level."""

    concept_type: ConceptType
    scaffold_template: str
    bloom_level: str


@dataclass(frozen=True)
class ContentEvaluation:
    """Result of Meta7 evaluation: magic gap, scaffold coherence, prerequisite coverage."""

    magic_gap: MagicGapScore
    scaffold_coherence: float
    prerequisite_coverage: float


# ---------- RULE_M7_001: Magic Gap ----------


def _compute_magic_gap(intrinsic: float, extrinsic: float) -> float:
    """M_gap = I_intrinsic / (I_intrinsic + S_extrinsic)."""
    total = intrinsic + extrinsic
    if total <= 0:
        return 0.0
    return intrinsic / total


def validate_magic_gap(
    content: str,
    evidence_count: int,
    *,
    intrinsic_weight: float = 1.0,
) -> List[Issue]:
    """RULE_M7_001: Flag when M_gap > MAGIC_GAP_THRESHOLD (Magic State / bullshit risk).

    Simplified: intrinsic from content length/assertions, extrinsic from evidence_count.
    """
    issues: List[Issue] = []
    # Heuristic: intrinsic rises with content length (more claims), extrinsic with evidence
    i_val = min(1.0, (len(content) / 5000.0) * intrinsic_weight) if content else 0.0
    s_val = min(1.0, evidence_count / 10.0) if evidence_count >= 0 else 0.0
    score = _compute_magic_gap(i_val, s_val)
    if score > MAGIC_GAP_THRESHOLD:
        issues.append(
            Issue(
                "RULE_M7_001",
                (
                    f"Magic Gap {score:.2f} above threshold {MAGIC_GAP_THRESHOLD}; "
                    "content may be Magic State (unsupported assertion)"
                ),
                subject="content",
                severity="WARN",
                details={"score": score, "evidence_count": evidence_count},
            )
        )
    return issues


# ---------- RULE_M7_002: Scaffold coherence ----------

_SCAFFOLD_TEMPLATES: dict[ConceptType, tuple[str, ...]] = {
    ConceptType.CLASSICAL: ("definition_example_practice", "definition_example"),
    ConceptType.PROTOTYPE: ("exemplar_contrast_boundary", "exemplar_contrast"),
    ConceptType.COMPOSITIONAL: ("build_up_from_parts", "compositional"),
}


def validate_scaffold_coherence(spec: ScaffoldSpec) -> List[Issue]:
    """RULE_M7_002: concept_type must map to correct scaffold_template."""
    issues: List[Issue] = []
    allowed = _SCAFFOLD_TEMPLATES.get(spec.concept_type, ())
    template_normalized = (spec.scaffold_template or "").strip().lower().replace("-", "_")
    if allowed and template_normalized not in allowed:
        issues.append(
            Issue(
                "RULE_M7_002",
                (
                    f"Scaffold template '{spec.scaffold_template}' does not match "
                    f"concept_type {spec.concept_type.value}; expected one of {allowed}"
                ),
                subject="scaffold_spec",
                severity="WARN",
                details={"concept_type": spec.concept_type.value},
            )
        )
    return issues


# ---------- RULE_M7_003: Prerequisite coverage ----------


def validate_prerequisite_coverage(
    concept_graph_size: int,
    concepts_tested: int,
    *,
    threshold: float = PREREQUISITE_COVERAGE_THRESHOLD,
) -> List[Issue]:
    """RULE_M7_003: coverage ratio (concepts_tested / concept_graph_size) must be >= threshold."""
    issues: List[Issue] = []
    if concept_graph_size <= 0:
        return issues
    coverage = concepts_tested / concept_graph_size
    if coverage < threshold:
        issues.append(
            Issue(
                "RULE_M7_003",
                (
                    f"Prerequisite coverage {coverage:.2f} below threshold {threshold}; "
                    f"tested {concepts_tested} of {concept_graph_size} concepts"
                ),
                subject="prerequisite_coverage",
                severity="WARN",
                details={
                    "concept_graph_size": concept_graph_size,
                    "concepts_tested": concepts_tested,
                    "coverage": coverage,
                },
            )
        )
    return issues


# ---------- Composite and orchestrator ----------


def validate_meta7(
    content: str,
    evidence_count: int,
    scaffold_spec: Optional[ScaffoldSpec] = None,
    concept_graph_size: int = 0,
    concepts_tested: int = 0,
) -> List[Issue]:
    """Run all Meta7 rules."""
    issues: List[Issue] = []
    issues += validate_magic_gap(content, evidence_count)
    if scaffold_spec is not None:
        issues += validate_scaffold_coherence(scaffold_spec)
    if concept_graph_size > 0:
        issues += validate_prerequisite_coverage(concept_graph_size, concepts_tested)
    return issues


class Meta7Pedagogy:
    """Pedagogical-Linguistic Engine: evaluates content against Magic Gap and scaffold rules."""

    def evaluate_content(
        self,
        content: str,
        evidence_count: int,
        scaffold_spec: Optional[ScaffoldSpec] = None,
        concept_graph_size: int = 0,
        concepts_tested: int = 0,
        *,
        trace_id: str | None = None,
        step: int | None = None,
    ) -> ContentEvaluation:
        """Produce ContentEvaluation (magic gap, scaffold coherence, prerequisite coverage)."""
        i_val = min(1.0, len(content) / 5000.0) if content else 0.0
        s_val = min(1.0, evidence_count / 10.0) if evidence_count >= 0 else 0.0
        score = _compute_magic_gap(i_val, s_val)
        verdict = "Stabilizer" if score <= MAGIC_GAP_THRESHOLD else "Magic"
        magic_gap = MagicGapScore(
            intrinsic=i_val,
            extrinsic=s_val,
            score=score,
            verdict=verdict,
        )
        scaffold_coherence = 1.0
        if scaffold_spec is not None:
            coh_issues = validate_scaffold_coherence(scaffold_spec)
            scaffold_coherence = 0.0 if coh_issues else 1.0
        prerequisite_coverage = (
            concepts_tested / concept_graph_size
            if concept_graph_size > 0
            else 1.0
        )
        return ContentEvaluation(
            magic_gap=magic_gap,
            scaffold_coherence=scaffold_coherence,
            prerequisite_coverage=prerequisite_coverage,
        )


# ---------- Structlog wrapper ----------

import structlog
from functools import wraps

_log_meta7 = structlog.get_logger()
_orig_evaluate = Meta7Pedagogy.evaluate_content


@wraps(_orig_evaluate)
def _wrapped_evaluate(
    self: Meta7Pedagogy,
    content: str,
    evidence_count: int,
    scaffold_spec: Optional[ScaffoldSpec] = None,
    concept_graph_size: int = 0,
    concepts_tested: int = 0,
    *,
    trace_id: str | None = None,
    step: int | None = None,
) -> ContentEvaluation:
    out = _orig_evaluate(
        self,
        content,
        evidence_count,
        scaffold_spec,
        concept_graph_size,
        concepts_tested,
        trace_id=trace_id,
        step=step,
    )
    _log_meta7.info(
        "meta7.evaluate",
        trace_id=trace_id,
        step=step,
        module=__name__,
        cls=self.__class__.__name__,
        method="evaluate_content",
        verdict=out.magic_gap.verdict,
        scaffold_coherence=out.scaffold_coherence,
        prerequisite_coverage=out.prerequisite_coverage,
    )
    return out


Meta7Pedagogy.evaluate_content = _wrapped_evaluate  # type: ignore[method-assign]
