"""Domain value objects — DEPRECATED, use primitives instead."""

# Backward compatibility: re-export from primitives
from anomalon_kernel.domain.primitives.invariant_semiring import Score

__all__ = ["Score"]
