from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Tuple, Optional, Set, Any
from collections import defaultdict
import json
import math
from .quotient_operad_support import congruence_key, load_ledgers_from_trace


@dataclass(frozen=True)
class ResidualEvidence:
    """Compatibility record for one scalar observation, never a certificate."""

    run_id: str
    phi_before: float
    phi_after: float

    def __post_init__(self) -> None:
        if not isinstance(self.run_id, str) or not self.run_id.strip():
            raise ValueError("run_id must be a non-empty string")
        if not math.isfinite(self.phi_before) or not math.isfinite(self.phi_after):
            raise ValueError("residual evidence must be finite")
        if self.phi_before < 0.0 or self.phi_after < 0.0:
            raise ValueError("residual evidence must be non-negative")

    @property
    def delta(self) -> float:
        return self.phi_after - self.phi_before

    def is_contractive(self) -> bool:
        """Compatibility API: scalar observations never certify contractivity."""
        return False

    def is_exact(self) -> bool:
        """Compatibility API: scalar observations never certify exactness."""
        return False

    def observed_trend(self) -> str:
        if self.phi_after < self.phi_before:
            return "decrease"
        if self.phi_after > self.phi_before:
            return "increase"
        return "unchanged"
