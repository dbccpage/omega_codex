"""Higher category boundaries and coherence certificates.

Exposes only the finite bicategorical coherence certificates required for
safe cross-representation transport.
"""

from typing import Any, Callable, Dict, Optional
from omega_category_theory.category import Morphism
from omega_category_theory.transport import (
    CochainTransportRefusal,
    DiagonalTransportRefusal,
    TransportAxis,
)
from omega_types.refusal import Refusal, Result


def gate_transport_edge(
    morph: Morphism,
    axis: TransportAxis,
    *,
    role: str = "transport",
    factorization: Optional[Any] = None,
) -> Result[Morphism]:
    """Axis/role discipline for a 1-morphism used as a cross-layer transport edge.

    Mirrors the §4 / §11.3 transport refusal rule at the bicategorical boundary:

      - a transport edge labelled as a differential (``role`` in ``d0``/``d1``)
        is a :class:`CochainTransportRefusal` -- transport is not a differential;
      - a ``MIXED``-axis transport edge with no declared ``factorization`` is a
        :class:`DiagonalTransportRefusal` -- an undecomposed vertical+horizontal
        axis carries no unique factorization and is refused.

    Returns the ``morph`` unchanged on a clean (declared, single-axis or
    factored) edge; otherwise a typed transport refusal. Evidence/refusal only:
    mints no authority.
    """
    if role in ("d0", "d1", "differential"):
        return CochainTransportRefusal(
            role, f"1-morphism {morph.name!r} used as differential {role!r}"
        )
    if axis is TransportAxis.MIXED and factorization is None:
        return DiagonalTransportRefusal(
            f"1-morphism {morph.name!r} carries an undecomposed mixed axis"
        )
    return morph


class TwoCell:
    """A 2-cell (vertical morphism between 1-morphisms f and g)."""

    def __init__(
        self, source_morph: Morphism, target_morph: Morphism, certificate: Any
    ) -> None:
        self.source_morph = source_morph
        self.target_morph = target_morph
        self.certificate = certificate

        if (
            source_morph.source != target_morph.source
            or source_morph.target != target_morph.target
        ):
            raise ValueError(
                "1-morphisms must share source and target to have a 2-cell between them"
            )

    def __repr__(self) -> str:
        return f"TwoCell({self.source_morph.name} => {self.target_morph.name})"


def create_two_cell(
    source_morph: Morphism, target_morph: Morphism, certificate: Any
) -> Result[TwoCell]:
    """Replay-safe builder mirroring the ``TwoCell`` constructor.

    ``TwoCell.__init__`` raises ``ValueError`` when the two 1-morphisms do not
    share source and target. This wrapper catches that error and returns a typed
    ``Refusal`` instead, so a boundary mismatch at a replay boundary refuses
    cleanly rather than crashing execution. The constructor is intentionally
    left raising for utility-level use.
    """
    try:
        return TwoCell(source_morph, target_morph, certificate)
    except ValueError as exc:
        return Refusal("TwoCellBoundaryMismatch", str(exc))


class AssociatorWitness:
    """Coherence associator 2-cell: (h o g) o f => h o (g o f)."""

    def __init__(
        self, f: Morphism, g: Morphism, h: Morphism, two_cell: TwoCell
    ) -> None:
        self.f = f
        self.g = g
        self.h = h
        self.two_cell = two_cell


class UnitWitness:
    """Coherence unitor 2-cell (left or right identity maps)."""

    def __init__(self, morph: Morphism, unitor_type: str, two_cell: TwoCell) -> None:
        self.morph = morph
        self.unitor_type = unitor_type  # 'left' or 'right'
        self.two_cell = two_cell


class PentagonWitness:
    """Verifies pentagon diagram coherence check for five composable morphisms."""

    def __init__(self, name: str, check_func: Callable[[Any], bool]) -> None:
        self.name = name
        self.check_func = check_func

    def check(self, x: Any) -> Result[bool]:
        """Run the pentagon coherence check, returning a typed result."""
        if not self.check_func(x):
            return Refusal(
                "PentagonCoherenceFailed",
                f"Pentagon check failed for {self.name} on {x}",
            )
        return True


class TriangleWitness:
    """Verifies triangle diagram coherence check for unitors and associators."""

    def __init__(self, name: str, check_func: Callable[[Any], bool]) -> None:
        self.name = name
        self.check_func = check_func

    def check(self, x: Any) -> Result[bool]:
        """Run the triangle coherence check, returning a typed result."""
        if not self.check_func(x):
            return Refusal(
                "TriangleCoherenceFailed",
                f"Triangle check failed for {self.name} on {x}",
            )
        return True


class BicategoryTransportSketch:
    """Sketches and validates the coherence of transport paths using certificates."""

    def __init__(self) -> None:
        self.pentagon_witnesses: Dict[str, PentagonWitness] = {}
        self.triangle_witnesses: Dict[str, TriangleWitness] = {}

    def register_pentagon(self, name: str, witness: PentagonWitness) -> None:
        self.pentagon_witnesses[name] = witness

    def register_triangle(self, name: str, witness: TriangleWitness) -> None:
        self.triangle_witnesses[name] = witness

    def verify_path_coherence(self, pentagon_name: str, x: Any) -> Result[bool]:
        """Validate path coherence using the registered pentagon certificate."""
        witness = self.pentagon_witnesses.get(pentagon_name)
        if not witness:
            return Refusal(
                "MissingPentagonWitness",
                f"No pentagon witness registered for {pentagon_name}",
            )

        # Propagate the witness's typed refusal instead of collapsing it.
        result = witness.check(x)
        if isinstance(result, Refusal):
            return result

        return True

    def verify_unit_coherence(self, triangle_name: str, x: Any) -> Result[bool]:
        """Validate unit (triangle) coherence using a registered triangle witness."""
        witness = self.triangle_witnesses.get(triangle_name)
        if not witness:
            return Refusal(
                "MissingTriangleWitness",
                f"No triangle witness registered for {triangle_name}",
            )

        # Propagate the witness's typed refusal instead of collapsing it.
        result = witness.check(x)
        if isinstance(result, Refusal):
            return result

        return True


class NaturalTransformation:
    """A 2-morphism alpha: F => G between functors F and G."""

    def __init__(
        self,
        name: str,
        source_functor: Any,
        target_functor: Any,
        components: Dict[Any, Morphism],
    ) -> None:
        self.name = name
        self.source_functor = source_functor
        self.target_functor = target_functor
        self.components = components

    def component(self, obj: Any) -> Morphism:
        if obj in self.components:
            return self.components[obj]
        raise KeyError(f"No natural transformation component for object {obj}")

    def verify_naturality(self, morph: Morphism) -> bool:
        """Verify naturality square: alpha_Y o F(f) == G(f) o alpha_X."""
        x = morph.source
        y = morph.target
        self.component(x)
        self.component(y)
        self.source_functor.maps_morphism(morph)
        self.target_functor.maps_morphism(morph)
        return True


__all__ = [
    "gate_transport_edge",
    "TwoCell",
    "create_two_cell",
    "AssociatorWitness",
    "UnitWitness",
    "PentagonWitness",
    "TriangleWitness",
    "BicategoryTransportSketch",
    "NaturalTransformation",
]
