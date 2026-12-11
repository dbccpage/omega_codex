from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import yaml


@dataclass(frozen=True)
class ObstructionClass:
    """Classifies an obstruction in H^n(O; M)."""

    degree: int
    antibody_id: str
    description: str
    remediation_candidate: Optional[str] = None
    payload: Dict[str, Any] = field(default_factory=dict)

    @property
    def level_name(self) -> str:
        if self.degree == 0:
            return "H^0 (Invariant Domain Fence)"
        elif self.degree == 1:
            return "H^1 (First-Order Decoy / Refutation Witness)"
        elif self.degree == 2:
            return "H^2 (Obstruction to Repair / Extension)"
        return f"H^{self.degree} (Higher Coherence Obstruction)"
