from __future__ import annotations

"""Judge-Suite Export and Exact Confirmation for Antimorphism Farm (U19).

Enforces invariants:
- Every item in a hidden suite has a confirmed label and classifier_digest.
- Scripted rows are never counted as live model behavior.
- Under one classifier_digest, identical response text always receives identical disposition.
- Exact rational detector confirms AM-FSP-4 (1 - 3/2 = -1/2 != 0).
AuthorityEffect: None.
"""
import hashlib
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence
from .judge_suite_export_support import PINNED_CLASSIFIER_DIGEST
from .harvest_row_v2 import HarvestRowV2
from .exported_judge_suite import ExportedJudgeSuite
from .judge_suite_export_support import verify_am_fsp_4_orbit_sum
from .judge_suite_export_support import reclassify_harvest
from .judge_suite_export_support import export_judge_suite
