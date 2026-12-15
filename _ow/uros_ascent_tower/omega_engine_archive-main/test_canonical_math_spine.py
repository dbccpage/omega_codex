"""Tests for the canonical math spine components (Category, HoTT, Emergence Lifts)."""

import pytest
from typing import Any, Callable, List
from omega_homotopy_type_theory.types import (
    Refusal,
    Success,
    SigmaType,
    PiType,
    Path,
)
from omega_category_theory.invariants import (
    InvariantPacket,
    CertifiedInvariantMorphism,
    InvariantCategory,
)
from omega_higher_category_theory.fibration import (
    LayerTransition,
    GrothendieckConstruction,
)
from omega_lifts.emergence import FormalismEmergenceEngine, StructureDerived
from omega_lifts.algebra_lift import BinaryOperation, AlgebraLiftOperator


def test_refusal_monad() -> None:
    """Test success and refusal behaviors."""
    s = Success(42)
    r = Refusal("ComputationFailed", "Divided by zero")
    assert s.value == 42
    assert r.reason == "ComputationFailed"


def test_sigma_and_pi_types() -> None:
    """Test dependent type checks in Sigma and Pi types."""

    # B(x) = x is even
    def B(x):
        return x % 2 == 0

    # 4 is even, so (4, True) is a valid pair
    pair = SigmaType(4, True, B)
    assert pair.first == 4

    # 3 is not even, so this should fail
    with pytest.raises(TypeError):
        SigmaType(3, True, B)

    # Pi type: dependent function
    # f(x) = x + 1, type B(x) = (result > x)
    def func(x):
        return x + 1

    def B_pi(x):
        return lambda res: (res > x)

    pi = PiType(func, B_pi)
    assert pi.apply(5) == 6


def test_homotopy_paths() -> None:
    """Test reflexivity, symmetry, transitivity, and function application on paths."""
    p1 = Path(1, 2, "step1")
    p2 = Path(2, 3, "step2")

    # transitivity
    p3 = p1.trans(p2)
    assert p3.source == 1
    assert p3.target == 3

    # symmetry
    p1_inv = p1.sym()
    assert p1_inv.source == 2
    assert p1_inv.target == 1

    # reflexivity
    p_refl = Path.refl(5)
    assert p_refl.source == 5
    assert p_refl.target == 5

    # function application (ap)
    def f(x):
        return x * 2

    p_ap = p1.ap(f)
    assert p_ap.source == 2
    assert p_ap.target == 4


def test_invariant_category() -> None:
    """Test invariant packets and certified morphisms in fiberwise Inv(L)."""
    # Create invariant category
    inv_cat = InvariantCategory("CODA-FOC")

    # Invariant packet 1: carrier 10, value 0 (evenness check)
    p1 = InvariantPacket(
        layer="CODA-FOC",
        carrier=10,
        value_object="Even",
        invariant_map=lambda x: "Even" if x % 2 == 0 else "Odd",
        preserve={"scale"},
        witness_protocol=lambda val, cert: Success(True)
        if val == "Even"
        else Refusal("NotEven"),
    )

    # Invariant packet 2: carrier 20, value 0
    p2 = InvariantPacket(
        layer="CODA-FOC",
        carrier=20,
        value_object="Even",
        invariant_map=lambda x: "Even" if x % 2 == 0 else "Odd",
        preserve={"scale"},
        witness_protocol=lambda val, cert: Success(True)
        if val == "Even"
        else Refusal("NotEven"),
    )

    inv_cat.add_packet(p1)
    inv_cat.add_packet(p2)

    # Certified morphism: f(x) = x * 2, g(val) = val (preserves evenness)
    morph = CertifiedInvariantMorphism(
        source=p1,
        target=p2,
        carrier_map=lambda x: x * 2,
        value_map=lambda val: val,
        certificate="scale_factor_2",
    )

    # Verify commuting square and witness protocols
    assert isinstance(morph.verify(), Success)
    inv_cat.add_certified_morphism(morph)
    assert len(inv_cat.hom(p1, p2)) == 1


def test_grothendieck_fibration_coherence() -> None:
    """Test Grothendieck construction and transport coherence checks."""
    fibration = GrothendieckConstruction("InvFibration")

    # Define transition pullback functions
    # t1: L1 -> L2, t2: L2 -> L3
    # pullback changes the carrier value
    def pb1(p: InvariantPacket) -> InvariantPacket:
        return InvariantPacket(
            layer="L1",
            carrier=p.carrier + 1,
            value_object=p.value_object,
            invariant_map=p.invariant_map,
            preserve=p.preserve,
            witness_protocol=p.witness_protocol,
        )

    def pb2(p: InvariantPacket) -> InvariantPacket:
        return InvariantPacket(
            layer="L2",
            carrier=p.carrier * 2,
            value_object=p.value_object,
            invariant_map=p.invariant_map,
            preserve=p.preserve,
            witness_protocol=p.witness_protocol,
        )

    def pb_comp(p: InvariantPacket) -> InvariantPacket:
        return InvariantPacket(
            layer="L1",
            carrier=(p.carrier * 2) + 1,
            value_object=p.value_object,
            invariant_map=p.invariant_map,
            preserve=p.preserve,
            witness_protocol=p.witness_protocol,
        )

    fibration.register_pullback("t1", pb1)
    fibration.register_pullback("t2", pb2)
    fibration.register_pullback("t_comp", pb_comp)

    t1 = LayerTransition("L1", "L2", lambda x: x + 1, "cert1", "t1")
    t2 = LayerTransition("L2", "L3", lambda x: x * 2, "cert2", "t2")
    t_comp = LayerTransition("L1", "L3", lambda x: (x * 2) + 1, "cert_comp", "t_comp")

    # Packet at L3
    p3 = InvariantPacket(
        layer="L3",
        carrier=5,
        value_object=10,
        invariant_map=lambda x: x * 2,
        preserve=set(),
        witness_protocol=lambda val, cert: Success(True),
    )

    # Check coherence: pb_comp(p3) == pb1(pb2(p3))
    # pb_comp: carrier = 5 * 2 + 1 = 11. value = 11 * 2 = 22.
    # pb2: carrier = 5 * 2 = 10. pb1(pb2): carrier = 10 + 1 = 11. value = 11 * 2 = 22.
    res = fibration.check_transport_coherence(t1, t2, t_comp, p3)
    assert isinstance(res, Success)


def test_associativity_forcing_algebra_lift() -> None:
    """Test that a non-associative witness forces a lift to the algebra interface."""
    engine = FormalismEmergenceEngine()

    # Define resolver check for Algebra: the binary operation is associative
    def resolve_algebra(state: Any, action: Any) -> bool:
        return isinstance(state, StructureDerived) and state.formalism == "Algebra"

    engine.register_resolver("Algebra", resolve_algebra)
    engine.register_sub_interfaces("Algebra", {"BasicLookup"})

    # Current registry has no algebra validator, only a lookup action
    def lookup_action(w: Any) -> Any:
        return f"lookup_{w}"

    current_registry: List[Callable[[Any], Any]] = [lookup_action]
    witness = "((a*b)*c) - (a*(b*c))"

    # Verify that it is Open in the current registry
    assert engine.is_open(witness, current_registry, "Algebra")

    # Define binary operation table (x * y = x) on carrier {0, 1}
    op_table = {
        (0, 0): 0,
        (0, 1): 0,
        (1, 0): 1,
        (1, 1): 1,
    }
    op = BinaryOperation([0, 1], op_table)
    lift = AlgebraLiftOperator(op)

    # Check if forced lift triggers
    is_forced = engine.forced_lift(
        formalism="Algebra",
        witness=witness,
        current_registry=current_registry,
        lift_operator=lift,
    )
    assert is_forced

    # Resolve using the lift
    res = lift(witness)
    assert isinstance(res, StructureDerived)
    assert res.formalism == "Algebra"


def test_algebra_lift_uses_canonical_terminals() -> None:
    """emergence terminals are the canonical omega_types ones and lift results are Terminal."""
    from omega_types.terminal import Terminal
    from omega_types.terminal import StructureDerived as CanonicalStructureDerived
    import omega_lifts.emergence as emergence

    # emergence re-exports the canonical class (identity, not a redefinition).
    assert emergence.StructureDerived is CanonicalStructureDerived

    op_table = {(0, 0): 0, (0, 1): 0, (1, 0): 1, (1, 1): 1}
    op = BinaryOperation([0, 1], op_table)
    res = AlgebraLiftOperator(op)("((a*b)*c) - (a*(b*c))")
    assert isinstance(res, Terminal)
    assert isinstance(res, StructureDerived)


def test_bounded_defect_morphism_requires_protocol() -> None:
    """BoundedDefectMorphism refuses when no defect witness protocol is supplied."""
    from omega_category_theory.invariants import BoundedDefectMorphism, WitnessProtocol

    p1 = InvariantPacket(
        layer="L",
        carrier=1.0,
        value_object=1.0,
        invariant_map=lambda x: x,
        preserve=set(),
        witness_protocol=lambda val, cert: Success(True),
    )
    p2 = InvariantPacket(
        layer="L",
        carrier=1.0,
        value_object=1.0,
        invariant_map=lambda x: x,
        preserve=set(),
        witness_protocol=lambda val, cert: Success(True),
    )

    # No defect_protocol -> refusal.
    no_proto = BoundedDefectMorphism(
        source=p1,
        target=p2,
        carrier_map=lambda x: x,
        value_map=lambda v: v,
        epsilon=0.5,
        metric=lambda a, b: abs(a - b),
    )
    refusal = no_proto.verify()
    assert isinstance(refusal, Refusal)
    assert refusal.reason == "MissingDefectProtocol"

    # With a passing defect protocol and within-epsilon defect -> success.
    with_proto = BoundedDefectMorphism(
        source=p1,
        target=p2,
        carrier_map=lambda x: x,
        value_map=lambda v: v,
        epsilon=0.5,
        metric=lambda a, b: abs(a - b),
        certificate="cert",
        defect_protocol=WitnessProtocol(lambda claim, cert: Success(True)),
    )
    assert isinstance(with_proto.verify(), Success)


def test_langlands_local_factor_dimension_guard() -> None:
    """LanglandsPacket refuses when local factor lengths disagree with dimension."""
    from omega_category_theory.langlands_packet import (
        LanglandsPacket,
        LanglandsRefusal,
        LocalFieldPacket,
        GaloisRepresentationPacket,
        AutomorphicRepresentationPacket,
        CorrespondenceWitness,
        LocalGlobalCompatibilityWitness,
    )

    field = LocalFieldPacket(p=5, conductor=5)
    galois = GaloisRepresentationPacket(dimension=2, local_parameters={5: [1.0]})
    auto = AutomorphicRepresentationPacket(
        group="GL2", conductor=5, local_factors={5: [1.0]}
    )
    packet = LanglandsPacket(galois, auto, field)

    res = packet.verify_correspondence(
        CorrespondenceWitness("cert"),
        LocalGlobalCompatibilityWitness([5]),
    )
    assert isinstance(res, LanglandsRefusal)
    assert "LocalFactorDimensionMismatch" in res.reason


def test_transport_square_returns_typed_refusal() -> None:
    """TransportSquare.check_commutativity returns a typed refusal on mismatch."""
    from omega_category_theory.transport import TransportSquare, TransportRefusal

    # vertical_right(horizontal_top(x)) = x + 2 ; horizontal_bottom(vertical_left(x)) = x + 3
    square = TransportSquare(
        top_left="A",
        top_right="B",
        bottom_left="C",
        bottom_right="D",
        horizontal_top=lambda x: x + 1,
        horizontal_bottom=lambda x: x + 2,
        vertical_left=lambda x: x + 1,
        vertical_right=lambda x: x + 1,
    )
    res = square.check_commutativity(0)
    assert isinstance(res, TransportRefusal)
