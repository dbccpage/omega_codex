"""Cochain complex C^0 --d0--> C^1 --d1--> C^2.

Validates the coboundary law d1 o d0 = 0 over finite vector spaces.
"""

from .finite_carrier import FiniteVectorSpace, MatrixMap
from omega_types.refusal import Result, Refusal


class CochainComplex:
    """Represents a three-term cochain complex C0 -> C1 -> C2."""

    def __init__(
        self,
        C0: FiniteVectorSpace,
        C1: FiniteVectorSpace,
        C2: FiniteVectorSpace,
        d0: MatrixMap,
        d1: MatrixMap,
    ) -> None:
        self.C0 = C0
        self.C1 = C1
        self.C2 = C2
        self.d0 = d0
        self.d1 = d1

    def check_d1_d0_zero(self) -> Result[bool]:
        """Verify that d1 o d0 is zero.

        Well-formedness expects d0.domain==C0, d0.codomain==C1,
        d1.domain==C1, d1.codomain==C2. A shape mismatch makes the
        composition ill-defined; that is reported as a typed
        ``Refusal("CochainShapeViolation")`` rather than a raw ValueError.
        """
        try:
            composed = self.d1.compose(self.d0)
        except ValueError as e:
            return Refusal("CochainShapeViolation", details=str(e))
        if not composed.is_zero():
            return Refusal(
                reason="CoboundaryLawViolation",
                details="d1 o d0 is not the zero map.",
            )
        return True
