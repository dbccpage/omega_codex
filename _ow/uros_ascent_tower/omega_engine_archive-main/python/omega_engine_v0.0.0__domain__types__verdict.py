"""
--- yaml
title: verdict
file_name: verdict.py
file_location: ~/anomalon/anomalon_kernel/domain/types/verdict.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from enum import Enum
from ..constants import VERDICT_DIAMOND, VERDICT_COAL, VERDICT_GOO

class OmegaVerdict(str, Enum):
    """The Subobject Classifier's truth values (Category Ω)."""
    DIAMOND = VERDICT_DIAMOND  # Invariant holds (True)
    COAL = VERDICT_COAL        # Invariant broken (False)
    GOO = VERDICT_GOO          # Undecidable
