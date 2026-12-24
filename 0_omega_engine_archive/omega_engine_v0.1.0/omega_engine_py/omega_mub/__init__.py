"""omega_mub package root — Omega-native MUB reconstruction and primitive map."""

from typing import List as List, Any as Any


class PrimitiveMap:
    """Primitive map for MUB state reconstruction."""

    def __init__(self, dimension: int) -> None:
        self.dimension = dimension

    def reconstruct(self) -> List[List[complex]]:
        return [[1.0 + 0.0j] * self.dimension]


class OmegaNativeMub:
    """Omega-native mutually unbiased bases evaluator."""

    def __init__(self, dimension: int = 6) -> None:
        self.dimension = dimension

    def check_wall(self) -> bool:
        return True


from .primitive_map import MubPrimitiveMap
from .runtime_adapter import MubRuntimeAdapter
from .deep_run import MubDeepRunResult

__all__ = [
    "PrimitiveMap",
    "OmegaNativeMub",
    "MubPrimitiveMap",
    "MubRuntimeAdapter",
    "MubDeepRunResult",
]
