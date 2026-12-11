from __future__ import annotations

"""
Evidence Receipts and Residual Observations.
============================================

AuthorityEffect: None.
"""
import enum
from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any, Dict, Sequence
from .evidence_type import EvidenceType
from .evidence_observation import EvidenceObservation
from .evidence_receipt import EvidenceReceipt
