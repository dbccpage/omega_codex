from __future__ import annotations

"""Domain contracts for the fail-closed Python quality inventory.

The inventory proves structural facts only.  It deliberately cannot certify that
the implementation has meaningful domain models, useful tests, or semantic DDD.
"""
from dataclasses import dataclass
from enum import Enum
from .python_source_class import PythonSourceClass
from .classification_rule import ClassificationRule
from .quality_thresholds import QualityThresholds
from .test_tier_rule import TestTierRule
from .python_quality_policy import PythonQualityPolicy
from .function_metrics import FunctionMetrics
from .file_quality_record import FileQualityRecord
from .quality_finding import QualityFinding
from .test_tier_evidence import TestTierEvidence
from .quality_inventory_receipt import QualityInventoryReceipt
