from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from .classification_rule import ClassificationRule
from .quality_thresholds import QualityThresholds
from .test_tier_rule import TestTierRule


@dataclass(frozen=True)
class PythonQualityPolicy:
    """Complete, immutable policy consumed by the inventory use case."""

    schema: str
    version: str
    classifications: tuple[ClassificationRule, ...]
    thresholds: QualityThresholds
    test_tiers: tuple[TestTierRule, ...]
    excluded_directories: tuple[str, ...]
    receipt_directory: str = "artifacts/python_quality/test_execution_receipts"
    receipt_max_age_hours: int = 168

    def __post_init__(self) -> None:
        if self.schema != "omega.python_quality_policy.v1":
            raise ValueError(f"unsupported policy schema: {self.schema!r}")
        if not self.version.strip():
            raise ValueError("policy version must not be empty")
        if not self.classifications:
            raise ValueError("policy must contain classification rules")
        tier_names = tuple((tier.name for tier in self.test_tiers))
        if len(tier_names) != len(set(tier_names)):
            raise ValueError("test tier names must be unique")
        if not self.receipt_directory.strip():
            raise ValueError("receipt directory must not be empty")
        if self.receipt_max_age_hours < 1:
            raise ValueError("receipt freshness must be at least one hour")
