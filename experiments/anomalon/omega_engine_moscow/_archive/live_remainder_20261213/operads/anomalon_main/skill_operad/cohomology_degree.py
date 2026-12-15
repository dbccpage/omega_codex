from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import yaml


class CohomologyDegree(Enum):
    H0_INVARIANT_FENCE = 0
    H1_FIRST_ORDER_DEFORMATION = 1
    H2_REPAIR_OBSTRUCTION = 2
    HN_HIGHER_COHERENCE = 3
