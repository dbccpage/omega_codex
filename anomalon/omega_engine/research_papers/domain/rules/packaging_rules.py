"""Packaging rules (manifest bijection, path length, directory layout, review dossiers, release verifier, dual witness). AuthorityEffect: None.

Each class is a shell keyed by rule id; the Rust host decides the rule
(`omega_symbol_game_runtime::paper_rules`).
"""

from __future__ import annotations

from .base_rule import NativePaperRule


class ManifestBijectionRule(NativePaperRule):
    RULE_ID = "R_MANIFEST_BIJECTION"


class WindowsMaxPathRule(NativePaperRule):
    RULE_ID = "R_WINDOWS_MAX_PATH"


class RestrictedDirectoryStructureRule(NativePaperRule):
    RULE_ID = "R_RESTRICTED_DIR_STRUCTURE"


class NoInternalReviewDossiersRule(NativePaperRule):
    RULE_ID = "R_NO_INTERNAL_REVIEW_DOSSIERS"


class StandaloneReleaseVerifierRule(NativePaperRule):
    RULE_ID = "R_RELEASE_VERIFIER_PRESENCE"


class DualWitnessCertificateRule(NativePaperRule):
    RULE_ID = "R_DUAL_WITNESS_CERTIFICATE"


__all__ = [
    "ManifestBijectionRule",
    "WindowsMaxPathRule",
    "RestrictedDirectoryStructureRule",
    "NoInternalReviewDossiersRule",
    "StandaloneReleaseVerifierRule",
    "DualWitnessCertificateRule",
]
