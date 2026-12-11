from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import yaml


@dataclass
class OperadicBimodule:
    """Operadic bimodule M mediating left O_left action and right O_right action."""

    id: str
    left_operad_id: str
    right_operad_id: str
    carrier_types: Tuple[str, ...]
    actions: List[Dict[str, Any]] = field(default_factory=list)
