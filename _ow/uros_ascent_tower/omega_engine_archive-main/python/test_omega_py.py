"""Comprehensive unit tests for the omega_py package."""

import pytest
from omega_types import (
    Refusal,
    pipeline,
    Seed,
    Packet,
    LocalEvidence,
    BoundaryEvidence,
    PacketFamily,
    AuthorityTerminal,
    StructureDerived,
    Terminalizer,
    EvidenceLevel,
    EvidenceCeiling,
    assert_no_ceiling_raise,
    EvidenceScope,
)
from omega_abstract_algebra import (
    FiniteVectorSpace,
    MatrixMap,
    CochainComplex,
    QuotientWitness,
    equivalent,
    compute_phi1_exact,
)
from omega_category_theory import (
    Object,
    Morphism,
    Category,
    compose,
    identity,
    check_associativity_finite,
    Functor,
    check_identity_preservation,
    TransportCertificate,
    LossLedger,
    TransportSquare,
    check_pasting,
    check_no_silent_loss,
    LanglandsRefusal,
    LocalFieldPacket,
    GaloisRepresentationPacket,
    AutomorphicRepresentationPacket,
    CorrespondenceWitness,
    LocalGlobalCompatibilityWitness,
    LanglandsPacket,
)
from omega_homotopy_type_theory import (
    PathWitness,
    DependentPair,
    AuthorityRecord,
)
from omega_higher_category_theory import (
    PentagonWitness,
    BicategoryTransportSketch,
)


def test_core_refusal_and_pipeline() -> None:
    """Test refusal monad bind and pipelines."""
    # success pipeline
    stages = [
        lambda x: x + 1,
        lambda x: x * 2,
    ]
    p = pipeline(stages)
    assert p(5) == 12

    # short-circuiting on refusal
    stages_with_refusal = [
        lambda x: x + 1,
        lambda x: Refusal("ZeroDivision"),
        lambda x: x * 2,
    ]
    p2 = pipeline(stages_with_refusal)
    res = p2(5)
    assert isinstance(res, Refusal)
    assert res.reason == "ZeroDivision"


def test_core_packets_lifecycle() -> None:
    """Test parse -> local replay -> boundary check -> terminalize."""
    pf = PacketFamily(
        name="TestFamily",
        parse_func=lambda seed: Packet(seed.data * 2),
        local_replay_func=lambda pkt: LocalEvidence(pkt.payload + 1),
        boundary_check_func=lambda pkt, ev: BoundaryEvidence(
            ev.metrics == pkt.payload + 1
        ),
        terminalize_func=lambda pkt, bnd: StructureDerived("Test", bnd.signature),
    )

    seed = Seed(10)
    res = pf.verify_and_terminalize(seed)
    assert isinstance(res, StructureDerived)
    assert res.certificate is True


def test_core_terminal_separation() -> None:
    """Test terminal types and firewall properties."""
    lvl = EvidenceLevel(2, "Checked")
    auth = Terminalizer.terminalize_authority("auth_token", lvl)
    struct = Terminalizer.terminalize_structure("Algebra", "cert_data")

    assert isinstance(auth, AuthorityTerminal)
    assert isinstance(struct, StructureDerived)
    assert not isinstance(struct, AuthorityTerminal)


def test_core_evidence_ceiling() -> None:
    """Test evidence ceiling raise checks and scope constraints."""
    lvl1 = EvidenceLevel(1, "Low")
    lvl2 = EvidenceLevel(2, "Medium")
    lvl3 = EvidenceLevel(3, "High")

    c1 = EvidenceCeiling(lvl2)
    c2 = EvidenceCeiling(lvl3)

    # Cannot raise ceiling
    with pytest.raises(ValueError):
        assert_no_ceiling_raise(c1, c2)

    # Scope boundaries
    scope = EvidenceScope(c1)
    scope.record_evidence(lvl1)
    assert scope.current_level == lvl1

    # Cannot record evidence exceeding ceiling
    with pytest.raises(ValueError):
        scope.record_evidence(lvl3)


def test_algebraic_carrier_and_cochain() -> None:
    """Test FiniteVectorSpace, MatrixMap, CochainComplex, and QuotientWitness."""
    c0 = FiniteVectorSpace(["a", "b"])
    c1 = FiniteVectorSpace(["x", "y", "z"])
    c2 = FiniteVectorSpace(["u"])

    # d0 maps a -> x, b -> y
    d0 = MatrixMap(c0, c1, {("x", "a"): 1.0, ("y", "b"): 1.0})
    # d1 maps x -> u, y -> -u, z -> u
    # Note that d1 o d0 is not zero here
    d1 = MatrixMap(c1, c2, {("u", "x"): 1.0, ("u", "y"): -1.0})

    cc = CochainComplex(c0, c1, c2, d0, d1)
    # Check coboundary law violation
    res = cc.check_d1_d0_zero()
    assert isinstance(res, Refusal)

    # Correct d1 to make d1 o d0 = 0 (d1 maps x -> 0, y -> 0)
    d1_zero = MatrixMap(c1, c2, {})
    cc_zero = CochainComplex(c0, c1, c2, d0, d1_zero)
    assert cc_zero.check_d1_d0_zero() is True

    # Test equivalence and quotient witness
    # x and y are equivalent modulo image of d0 if x - y = d0(alpha)
    # Let alpha = a - b. d0(alpha) = x - y.
    v_x = c1.basis_element("x")
    v_y = c1.basis_element("y")
    alpha = c0.make_vector({"a": 1.0, "b": -1.0})

    wit = QuotientWitness(alpha)
    assert equivalent(cc_zero, v_x, v_y, wit) is True


def test_algebraic_phi1_exact_lp() -> None:
    """Test exact Phi1 mass computation using scipy linprog."""
    c0 = FiniteVectorSpace(["a"])
    c1 = FiniteVectorSpace(["x", "y"])
    c2 = FiniteVectorSpace([])

    # d0 maps a -> x + y
    d0 = MatrixMap(c0, c1, {("x", "a"): 1.0, ("y", "a"): 1.0})
    d1 = MatrixMap(c1, c2, {})

    cc = CochainComplex(c0, c1, c2, d0, d1)

    # Target vector x_tar = x + 2y
    x_tar = c1.make_vector({"x": 1.0, "y": 2.0})

    # We minimize ||x_tar - d0(alpha)||_1 = |1 - alpha| + |2 - alpha|.
    # Optimal alpha is in [1, 2], e.g., alpha = 1.0 or 1.5 or 2.0.
    # If alpha = 1.0, mass = 0 + 1 = 1.0.
    # If alpha = 2.0, mass = 1 + 0 = 1.0.
    # If alpha = 1.5, mass = 0.5 + 0.5 = 1.0.
    # So the minimum mass is 1.0.
    witness_res = compute_phi1_exact(cc, x_tar)
    assert not isinstance(witness_res, Refusal)
    assert abs(witness_res.primal.mass - 1.0) < 1e-6
    assert (
        abs(witness_res.primal.alpha.coeffs.get("a", 0.0) - 1.0) < 1.01
    )  # typically 1.0 or 2.0


def test_categorical_components() -> None:
    """Test categories, functors, and associativity checks."""
    cat = Category("C")
    obj_a = Object("A")
    obj_b = Object("B")
    obj_c = Object("C")

    cat.add_object(obj_a)
    cat.add_object(obj_b)
    cat.add_object(obj_c)

    f = Morphism(obj_a, obj_b, lambda x: x + 1, "f")
    g = Morphism(obj_b, obj_c, lambda x: x * 2, "g")

    cat.add_morphism(f)
    cat.add_morphism(g)

    # check composition
    g_o_f = compose(g, f)
    assert g_o_f.apply(5) == 12

    # check finite associativity
    test_inputs = {obj_a: [5, 10]}
    assert check_associativity_finite(cat, test_inputs) is True


def test_categorical_functors() -> None:
    """Test functor mapping and identity preservation."""
    c1 = Category("C1")
    c2 = Category("C2")

    a = Object("A")
    b = Object("B")
    c1.add_object(a)
    c1.add_object(b)

    f = Morphism(a, b, lambda x: x + 1, "f")
    c1.add_morphism(f)

    fa = Object("FA")
    fb = Object("FB")
    c2.add_object(fa)
    c2.add_object(fb)

    ff = Morphism(fa, fb, lambda x: x + 2, "ff")
    c2.add_morphism(ff)

    # Functor F maps A -> FA, B -> FB, f -> ff
    func = Functor(
        name="F",
        source=c1,
        target=c2,
        obj_map=lambda obj: fa if obj == a else fb,
        # Identity morphisms must map to the identity of the mapped object,
        # i.e. id_A -> id_FA and id_B -> id_FB (typed as endomorphisms on F(obj)).
        morph_map=lambda m: ff
        if m.name == "f"
        else identity(fa if m.source == a else fb),
    )

    test_inputs = {a: [5]}
    # Identity maps are mapped correctly to identity maps of the target
    assert check_identity_preservation(func, test_inputs) is True


def test_categorical_transport_and_loss() -> None:
    """Test CODA-MUR transport pasting, loss ledger, and restriction squares."""
    # Loss Ledger
    ledger = LossLedger()
    ledger.record_loss("R1", "R2", 0.5)
    assert ledger.total_loss == 0.5

    # Check loss check
    assert check_no_silent_loss(ledger, 0.5) is True
    assert isinstance(check_no_silent_loss(ledger, 0.4), Refusal)

    # Pasting
    t1 = TransportCertificate("X", "Y", lambda x: x + 1, "cert1")
    t2 = TransportCertificate("Y", "Z", lambda x: x * 2, "cert2")
    t_comp = TransportCertificate("X", "Z", lambda x: (x + 1) * 2, "cert_comp")

    assert check_pasting(t1, t2, t_comp, 5) is True

    # Restriction square
    sq = TransportSquare(
        top_left="TL",
        top_right="TR",
        bottom_left="BL",
        bottom_right="BR",
        horizontal_top=lambda x: x + 1,
        horizontal_bottom=lambda x: x + 1,
        vertical_left=lambda x: x * 2,
        vertical_right=lambda x: x * 2,
    )
    # (x + 1) * 2 == (x * 2) + 2 ? No!
    # For x = 1: Top pathway: (1+1)*2 = 4. Left pathway: (1*2)+1 = 3.
    # A non-commuting square yields a typed TransportRefusal (not bare False).
    assert isinstance(sq.check_commutativity(1), Refusal)


def test_theory_hott_dependent_pair() -> None:
    """Test HoTT PathWitness, DependentPair, and AuthorityRecord."""

    # Dependent pair type: B(x, y) = x is even and y is x/2
    def B(x, y):
        return x % 2 == 0 and y == x // 2

    dp = DependentPair(4, 2, B)
    assert dp.first == 4

    # Invalid pair raises TypeError
    with pytest.raises(TypeError):
        DependentPair(5, 2, B)

    # Authority Record
    lvl = EvidenceLevel(3, "High")
    terminal = AuthorityTerminal("authorized_state", lvl)
    path = PathWitness("init", "authorized_state", "proof_cert")
    record = AuthorityRecord(terminal, path)
    assert record.terminal.token == "authorized_state"


def test_theory_higher_category_coherence() -> None:
    """Test higher category pentagon coherence validation."""
    # Pentagon checks
    # Composed associator pathways around the pentagon
    # Let's mock a pentagon check function that always succeeds for 1, fails otherwise
    pw = PentagonWitness("p1", lambda x: x == 1)
    sketch = BicategoryTransportSketch()
    sketch.register_pentagon("p1", pw)

    assert sketch.verify_path_coherence("p1", 1) is True
    assert isinstance(sketch.verify_path_coherence("p1", 2), Refusal)


def test_theory_langlands_packet() -> None:
    """Test Langlands comparison envelope correspondence checks."""
    galois = GaloisRepresentationPacket(
        dimension=2, local_parameters={2: [1.0, -1.0], 3: [0.0, 0.0]}
    )
    automorphic = AutomorphicRepresentationPacket(
        group="GL2", conductor=4, local_factors={2: [1.0, -1.0], 3: [1.0, 1.0]}
    )
    field = LocalFieldPacket(p=2, conductor=4)

    lp = LanglandsPacket(galois, automorphic, field)

    wit = CorrespondenceWitness("cert_data")
    comp = LocalGlobalCompatibilityWitness(compatible_primes=[2, 5])

    # Factors match at prime 2, prime 2 is certified compatible -> Success
    res = lp.verify_correspondence(wit, comp)
    assert res is True

    # Galois parameters and Automorphic parameters mismatch at prime 3
    field_prime3 = LocalFieldPacket(p=3, conductor=4)
    lp_prime3 = LanglandsPacket(galois, automorphic, field_prime3)
    res_mismatch = lp_prime3.verify_correspondence(wit, comp)
    assert isinstance(res_mismatch, LanglandsRefusal)
    assert "FactorMismatch" in res_mismatch.reason

    # Prime 3 is not compatible in prime compatibilities
    comp_prime3 = LocalGlobalCompatibilityWitness(compatible_primes=[2])
    res_uncompat = lp_prime3.verify_correspondence(wit, comp_prime3)
    assert isinstance(res_uncompat, LanglandsRefusal)
