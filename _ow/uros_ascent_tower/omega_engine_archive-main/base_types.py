"""Data-only base containers."""

from dataclasses import dataclass, field
from typing import Dict, List, Tuple


@dataclass
class PresheafCoboundaryData:
    """Serialization DTO carrying presheaf coboundary inputs.

    Data-only transport object: it MUST NOT carry methods, validation, or
    authority. It only holds the node/edge/gauge payload for (de)serialization
    and hand-off between layers.
    """

    nodes: List[str]
    edges: List[Tuple[str, str]]
    gauge: Dict[Tuple[str, str], float] = field(default_factory=dict)
