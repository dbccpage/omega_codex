"""Mathematical model and claim-hygiene rules. AuthorityEffect: None.

Each class is a shell keyed by rule id; the Rust host decides the rule
(`omega_symbol_game_runtime::paper_rules`).
"""

from __future__ import annotations

from .base_rule import NativePaperRule


class TreeInvertibilityHypothesisRule(NativePaperRule):
    RULE_ID = "R_TREE_INVERTIBILITY"


class NormConsistentMarginRule(NativePaperRule):
    RULE_ID = "R_NORM_CONSISTENT_MARGIN"


class SimulationGlobalMeasurementScopeRule(NativePaperRule):
    RULE_ID = "R_SIMULATION_GLOBAL_SCOPE"


class NonlinearEvaluatorZeroOriginRule(NativePaperRule):
    RULE_ID = "R_NONLINEAR_ZERO_ORIGIN"


class DiagnosticDistinctionRule(NativePaperRule):
    RULE_ID = "R_DIAGNOSTIC_DISTINCTION"


class AuditUndeterminedReportingRule(NativePaperRule):
    RULE_ID = "R_AUDIT_UNDETERMINED_REPORTING"


class ClaimHygieneBannedWordsRule(NativePaperRule):
    RULE_ID = "R_CLAIM_HYGIENE_BANNED_WORDS"


class EvaluatorAuthoritySeparationRule(NativePaperRule):
    RULE_ID = "R_EVALUATOR_AUTHORITY_SEPARATION"


class CategoricalNoMapFallacyRule(NativePaperRule):
    RULE_ID = "R_CATEGORICAL_NO_MAP_FALLACY"


class SchedulerNotPhysicalGuaranteeRule(NativePaperRule):
    RULE_ID = "R_SCHEDULER_NOT_PHYSICAL_GUARANTEE"


__all__ = [
    "TreeInvertibilityHypothesisRule",
    "NormConsistentMarginRule",
    "SimulationGlobalMeasurementScopeRule",
    "NonlinearEvaluatorZeroOriginRule",
    "DiagnosticDistinctionRule",
    "AuditUndeterminedReportingRule",
    "ClaimHygieneBannedWordsRule",
    "EvaluatorAuthoritySeparationRule",
    "CategoricalNoMapFallacyRule",
    "SchedulerNotPhysicalGuaranteeRule",
]
