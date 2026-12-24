"""
--- yaml
title: meta9_rules
file_name: meta9_rules.py
file_location: anomalon_kernel/domain/rules/
status: Mature
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

META9: SYSTEM-OF-SYSTEMS GOVERNANCE
====================================

Rules encoded as pure functions returning structured issues.
All policy is *injectable* -- you provide the mapping/config,
so you can hook real registries without editing this core code.

Rules implemented:
  RULE-004: Embodiment governance (4E mode consistency per tier)
  RULE-009: Dual-Header Protocol (two orthogonal headers required)

Adding a new rule:
  1. Write a validate_rule_NNN function returning List[Issue]
  2. Add it to validate_signature() composite
  3. Write tests in tests/domain/governance/test_meta9_rules.py
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, List, Optional

from anomalon_kernel.domain.rules.meta10_axioms import (
    Intent,
    Signature,
    assert_intent_dual_header,
    assert_signature_shape,
)
from anomalon_kernel.domain.invariants.embodiment import CognitionMode

__all__ = [
    "Issue",
    "Meta9Rules",
    "SimpleRuleset",
    "validate_rule_004",
    "validate_rule_009",
    "validate_signature",
]


@dataclass(frozen=True)
class Issue:
    """A governance finding from a Meta9 validation rule.

    Severity levels:
      ERROR -- hard violation, must fix before merge
      WARN  -- soft constraint, should investigate
      INFO  -- informational, for audit trail
    """

    code: str  # e.g., "RULE_004"
    message: str
    subject: str  # e.g., "lambda-058"
    severity: str = "ERROR"
    details: Optional[Dict[str, Any]] = None


# ---------- RULE 004: Embodiment governance ----------


def validate_rule_004(
    sig: Signature,
    tier_to_mode: Dict[int, CognitionMode],
) -> List[Issue]:
    """Every kernel must have an embodiment mode matching the sanctioned
    mode for its tier.

    Policy is injected via ``tier_to_mode``.  If a tier has no policy
    entry, a WARN is emitted (not an ERROR) so the checker can run
    before full policy is defined.
    """
    issues: List[Issue] = []

    try:
        assert_signature_shape(sig)
    except ValueError as exc:
        issues.append(
            Issue("SHAPE", f"Invalid signature shape: {exc}", subject=sig.id)
        )
        return issues

    configured = tier_to_mode.get(sig.tier)
    if configured is None:
        issues.append(
            Issue(
                "RULE_004",
                f"No embodiment policy configured for tier={sig.tier}",
                subject=sig.id,
                severity="WARN",
            )
        )
        return issues

    actual = sig.embodiment_mode
    if actual != configured:
        issues.append(
            Issue(
                "RULE_004",
                (
                    f"Embodiment mismatch for tier={sig.tier}: "
                    f"expected {configured.value}, got {actual.value}"
                ),
                subject=sig.id,
                details={"expected": configured.value, "actual": actual.value},
            )
        )

    return issues


# ---------- RULE 009: Dual-Header Protocol ----------


def validate_rule_009(intent: Intent) -> List[Issue]:
    """Enforce presence of two orthogonal headers.

    If your org has extra constraints (formatting, whitelist, locale),
    wrap this function with a higher-order validator.
    """
    issues: List[Issue] = []
    try:
        assert_intent_dual_header(intent)
    except ValueError as exc:
        issues.append(
            Issue("RULE_009", f"Dual-Header violation: {exc}", subject="intent")
        )
    return issues


# ---------- Composite validator ----------


def validate_signature(
    sig: Signature,
    tier_to_mode: Dict[int, CognitionMode],
) -> List[Issue]:
    """Run all Meta9 rules against a Signature.

    Add new rules here as they crystallize.
    """
    issues: List[Issue] = []
    issues += validate_rule_004(sig, tier_to_mode)
    return issues


# ---- Pipeline choice (Meta-9 -> kernel) ----


class SimpleRuleset:
    """Minimal ruleset adapter: holds id and materializes problem_spec for scan."""

    def __init__(self, id: str) -> None:
        self.id = id

    def materialize(self, problem_spec: dict) -> dict:
        """Return input for adapter.scan (e.g. files + content)."""
        return problem_spec


class Meta9Rules:
    """Rule selection: chooses which Omega pipeline to run from Meta-10 constraints."""

    def choose_pipeline(
        self,
        constraints: dict,
        *,
        trace_id: str | None = None,
        step: int | None = None,
    ) -> SimpleRuleset:
        """Return ruleset that can materialize(problem_spec) for the kernel."""
        return SimpleRuleset("omega.pipeline.basic")


# Emit wrapper (non-invasive)
import structlog
from functools import wraps

_log_meta9 = structlog.get_logger()

_orig_choose = Meta9Rules.choose_pipeline


@wraps(_orig_choose)
def _wrapped_choose(
    self: Meta9Rules, *args: object, **kwargs: object
) -> SimpleRuleset:
    trace_id = kwargs.pop("trace_id", None)
    step = kwargs.pop("step", None)
    out = _orig_choose(self, *args, **kwargs)
    ruleset_id = getattr(out, "id", None) or str(out)
    _log_meta9.info(
        "meta9.pipeline",
        trace_id=trace_id,
        step=step,
        module=__name__,
        cls=self.__class__.__name__,
        method="choose_pipeline",
        ruleset=ruleset_id,
    )
    return out


Meta9Rules.choose_pipeline = _wrapped_choose  # type: ignore[method-assign]
