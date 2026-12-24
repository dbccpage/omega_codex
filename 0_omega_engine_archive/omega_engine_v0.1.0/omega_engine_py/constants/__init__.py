"""constants package (spine §F36).

Provides F36 weights and PO-MU ordinal signature.
"""

LAMBDA_WEIGHT: float = 1.0
MU_WEIGHT: float = 1.0
OMEGA_WEIGHT: float = 1.0


class POMUOrdinalSignature:
    """PO-MU ordinal signature representing certified lexicographic descent (spine §F36)."""

    def __init__(self, step: int, value: float) -> None:
        self.step = step
        self.value = value

    def __lt__(self, other: "POMUOrdinalSignature") -> bool:
        # Ordinal descent means value decreases or step increases at same value
        if self.value != other.value:
            return self.value < other.value
        return self.step > other.step

    def __repr__(self) -> str:
        return f"POMUOrdinalSignature(step={self.step}, value={self.value})"
