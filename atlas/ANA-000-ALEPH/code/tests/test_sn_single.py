"""Consolidated unit and conformance tests for sn_single.py.

Merged from:
test_sn_core.py, test_sn_realizations.py, test_sn_applications.py,
test_sn_verification.py, test_sn_codec.py, test_sn_audit.py,
and test_sn_grammar.py.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import math
import random
import string
import sys
from pathlib import Path

import pytest

CODE_DIR = Path(__file__).resolve().parent.parent
EDU_DIR = CODE_DIR.parent
if str(CODE_DIR) not in sys.path:
    sys.path.insert(0, str(CODE_DIR))

from sn_single import (
    CASES_PATH,
    SN,
    SN_EBNF_PATH,
    AdjunctionCochain,
    AlternationMonitor,
    AutopoieticAudit,
    DDAEventRecord,
    DaggerArrow,
    DialectProjection,
    DirectedCut,
    DiscreteHodge,
    DownstreamApplication,
    FilteredIndObject,
    Glyph,
    GroundToken,
    HashimotoGraph,
    InnerBody,
    InnerBodyArrow,
    InnerBodyGlyphs,
    InnerBodyPair,
    Kleene3Logic,
    NonDescent,
    Polygraph2,
    RGBChannel,
    ReggeCurvature,
    ReggeMetric,
    RetainedPair,
    RetractionMap,
    S0Ground,
    S1Supply,
    S2Collapse,
    S3Separation,
    S4Orbit,
    S5Continuation,
    S6Descent,
    SectionLift,
    SessionChannel,
    Simplex1,
    SimplexCut,
    Simplicial1Skeleton,
    SnCodecError,
    SnNode,
    SuppliedToken,
    VerificationRGBFirewall,
    atom,
    authority_filter,
    bounded_exists,
    bounded_forall,
    debruijn_shift,
    decode_sn,
    deserialize_sn,
    encode_sn,
    inspect_grammar,
    inspect_grammar_main,
    irreflexive_cut,
    load_grammar_class,
    load_yaml,
    main as sn_main,
    minimum_tag_values,
    parse_packet,
    parse_sn,
    render_packet,
    render_sn,
    run_mirror_checks,
    serialize_sn,
    term,
    topological_relational_join,
    validate_contract,
    verify_wir,
    wire_issue,
)

Grammar = load_grammar_class()
NORMAL_FORMS_DIR = (
    EDU_DIR / "normal_forms"
    if (EDU_DIR / "normal_forms").is_dir()
    else EDU_DIR / "education" / "normal_forms"
)
SCHEMA_PATH = NORMAL_FORMS_DIR / "normal_form_contract_schema.yaml"


@pytest.fixture(scope="module")
def sn_grammar() -> Grammar:
    return Grammar(SN_EBNF_PATH.read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# 1. Core Stages (Track 000)
# ---------------------------------------------------------------------------


def test_s0_ground_inertia():
    s0 = S0Ground()
    assert s0.verify_inertia() is True
    assert s0.s_0 == 0
    assert len(s0.v_0) == 0
    assert len(s0.w_0_active) == 0


def test_s1_supply_subsingleton():
    s1 = S1Supply()
    assert s1.verify_subsingleton("a") is True
    assert s1.verify_subsingleton("b") is True
    assert s1.supply_mark("x") == set()
    assert s1.admit_mark("<ab>") == {"<ab>"}
    assert s1.s_1 == 1


def test_s2_collapse_permutation_action():
    s2 = S2Collapse()
    pair = ("alpha", "beta")
    assert s2.permute_pair(pair) == ("beta", "alpha")
    assert s2.verify_set_equivalence("a", "b") is True
    assert s2.s_2 == 1


def test_s3_separation_cost_floor():
    s3 = S3Separation()
    assert s3.verify_separation("a", "b") is True
    assert s3.verify_separation("a", "a") is False
    assert s3.coboundary_delta(0, 1) == 1
    assert s3.coboundary_delta(1, 0) == -1
    assert s3.cost_floor == 2
    assert s3.s_3 == 1


def test_s4_orbit_closure():
    s4 = S4Orbit()
    vertices = ["v0", "v1", "v2", "v3"]
    edges = s4.complete_edges(vertices)
    assert len(edges) == 6
    assert s4.verify_orbit_closure(vertices) is True
    assert s4.s_4 == 0


def test_s5_continuation_demand():
    s5 = S5Continuation()
    assert s5.verify_continuation_demand() is True
    assert s5.assert_endogenous_inertia({"m1", "m2"}) is True
    assert s5.s_5 == 1
    assert s5.ob_1_active is True


def test_s6_descent_identity_and_status():
    s6 = S6Descent(s_6=1, delta_n=2)
    assert s6.verify_retraction_identity([0, 1, 2, 5, 10]) is True
    assert s6.descent_status((42, 0)) == "DESCENT"
    assert s6.retraction_down((42, 0)) == 42
    assert s6.descent_status((42, 1)) == "NON_DESCENT"
    assert s6.retraction_down((42, 1)) is None

    s6_closed = S6Descent(s_6=0, delta_n=0)
    assert s6_closed.descent_status((42, 1)) == "NON_DESCENT"


# ---------------------------------------------------------------------------
# 2. Mathematical Realizations (Track 010)
# ---------------------------------------------------------------------------


def test_simplex1_boundary_and_reversal():
    s = Simplex1("a", "b")
    assert s.boundary() == {"b": 1, "a": -1}
    s_rev = s.reverse()
    assert s_rev.boundary() == {"a": 1, "b": -1}


def test_simplicial_1_skeleton():
    skel = Simplicial1Skeleton(5)
    assert skel.verify_edge_count() is True
    assert len(skel.generate_edges()) == 10


def test_irreflexive_cut_boundary():
    assert irreflexive_cut("node1", "node2") is True
    with pytest.raises(ValueError, match="Irreflexive violation"):
        irreflexive_cut("node1", "node1")


def test_bounded_quantifiers():
    carrier = {2, 4, 6, 8}
    assert bounded_forall(carrier, lambda x: x % 2 == 0) is True
    assert bounded_forall(carrier, lambda x: x > 5) is False
    assert bounded_exists(carrier, lambda x: x == 6) is True
    assert bounded_exists(carrier, lambda x: x == 5) is False


def test_polygraph2_confluence():
    assert Polygraph2.normal_form("<><><><>") == "<>"
    assert Polygraph2.normal_form("<>" * 6) == "<>"


def test_adjunction_cochain():
    assert AdjunctionCochain.verify_counit([-100, 0, 42, 999]) is True


def test_dagger_arrow_involution():
    arr = DaggerArrow("X", "Y", "morphism")
    assert arr.verify_double_dagger() is True
    dagger = arr.dagger()
    assert dagger.src == "Y"
    assert dagger.tgt == "X"
    assert dagger.label == "morphism"
    assert dagger.reversed is True
    double_dagger = dagger.dagger()
    assert double_dagger.label == "morphism"


def test_debruijn_shift_dynamics():
    assert debruijn_shift("010", "1") == "101"
    assert debruijn_shift("101", "0") == "010"


def test_authority_filter_quarantine():
    assert authority_filter("proposal") == "RED"
    assert authority_filter("verified_solver") == "BLUE"
    assert authority_filter("human_signoff") == "GREEN"
    with pytest.raises(ValueError, match="Unknown stage"):
        authority_filter("untracked_stage")


def test_rgb_channel_firewall():
    rgb = RGBChannel()
    rgb.propose_red("claim_1", "speculative proposal")
    assert "claim_1" in rgb.red
    assert "claim_1" not in rgb.green

    passed = rgb.verify_blue("claim_1", lambda: 3 * 3 == 9)
    assert passed is True
    assert "claim_1" not in rgb.green
    assert rgb.authorize_green("claim_1", lambda: True) is True
    assert "claim_1" in rgb.green
    assert rgb.is_promoted_to_genesis("claim_1") is False

    rgb.propose_red("bad_claim", "invalid")
    failed = rgb.verify_blue("bad_claim", lambda: False)
    assert failed is False
    assert "bad_claim" not in rgb.green


def test_filtered_ind_object():
    valid_sequence = [set(range(i)) for i in range(1, 6)]
    ind = FilteredIndObject(valid_sequence)
    assert ind.verify_finite_filtration() is True

    invalid_sequence = [{1, 2}, {3, 4}]
    ind_bad = FilteredIndObject(invalid_sequence)
    assert ind_bad.verify_finite_filtration() is False


def test_dialect_projection():
    assert DialectProjection.verify_non_empty() is True
    assert DialectProjection.get_projection("Diff") == "Declared distinction"
    assert DialectProjection.get_projection("Carrier") == "Finite Ground Set"


def test_discrete_hodge():
    assert DiscreteHodge.verify_dimension_sum(1, 1, 1, 3) is True
    assert DiscreteHodge.verify_dimension_sum(2, 2, 1, 5) is True
    assert DiscreteHodge.verify_dimension_sum(1, 1, 1, 4) is False


def test_hashimoto_graph():
    hg = HashimotoGraph(num_vertices=4, num_undirected_edges=6)
    assert hg.num_directed_edges == 12


def test_autopoietic_audit():
    state = {"rule_count": 25, "active": True}
    receipt = AutopoieticAudit.reflect_audit(state)
    assert receipt["status"] == "OBSERVED"
    assert receipt["reported_rule_count"] == 25
    assert state["rule_count"] == 25


def test_boundaries_refuse_degenerate_and_invalid_dimension_inputs():
    with pytest.raises(ValueError, match="distinct"):
        Simplex1("a", "a")
    assert DiscreteHodge.verify_dimension_sum(-1, 1, 1, 1) is False
    assert DiscreteHodge.verify_dimension_sum(True, 1, 1, 3) is False
    assert FilteredIndObject([None]).verify_finite_filtration() is False


@pytest.mark.parametrize("label", ["^dagger", "x^dagger^dagger", "", "ordinary"])
def test_dagger_retains_the_entire_opaque_label(label):
    original = DaggerArrow("a", "b", label)
    assert original.dagger().dagger() == original


def test_rechecking_or_replacing_proposal_invalidates_permission():
    rgb = RGBChannel()
    rgb.propose_red("p", "original")
    with pytest.raises(ValueError, match="passing"):
        rgb.authorize_green("p", lambda: True)
    with pytest.raises(TypeError, match="bool"):
        rgb.verify_blue("p", lambda: "false")
    assert rgb.verify_blue("p", lambda: True)
    with pytest.raises(TypeError, match="bool"):
        rgb.authorize_green("p", lambda: 1)
    assert rgb.authorize_green("p", lambda: True)
    assert rgb.verify_blue("p", lambda: False) is False
    assert "p" not in rgb.green
    assert rgb.verify_blue("p", lambda: True)
    assert rgb.authorize_green("p", lambda: True)
    rgb.propose_red("p", "changed")
    assert "p" not in rgb.green
    assert "p" not in rgb.blue


# ---------------------------------------------------------------------------
# 3. Downstream Domain Applications (Track 020)
# ---------------------------------------------------------------------------


def test_topological_relational_join():
    table_a = {("Alice", "Engineering"), ("Bob", "Design")}
    table_b = {("Engineering", "Building1"), ("Design", "Building2")}
    joined = topological_relational_join(table_a, table_b)
    assert len(joined) == 2
    assert ("Alice", "Engineering", "Building1") in joined
    assert ("Bob", "Design", "Building2") in joined

    table_c = {("Marketing", "Building3")}
    disjoint = topological_relational_join(table_a, table_c)
    assert len(disjoint) == 0


def test_session_channel_linear_lifecycle():
    chan = SessionChannel()
    assert chan.state == "INIT"
    assert chan.is_closed is False

    chan.send("DATA_PAYLOAD")
    assert chan.state == "SENT"

    reply = chan.recv()
    assert reply == "ACK"
    assert chan.state == "CLOSED"
    assert chan.is_closed is True

    with pytest.raises(ValueError, match="Linear violation"):
        chan.send("SECOND_SEND")


def test_downstream_application_fences():
    app = DownstreamApplication(name="discrete_regge", domain="physics")
    assert app.verify_fences() is True

    rogue = DownstreamApplication(name="rogue", domain="finance", authority_effect="Full")
    assert rogue.verify_fences() is False

    rogue_layer = DownstreamApplication(name="rogue2", domain="finance", layer=1)
    assert rogue_layer.verify_fences() is False


def test_regge_metric_positivity():
    assert ReggeMetric.verify_positivity(1.0) is True
    assert ReggeMetric.verify_positivity(2.5) is True
    assert ReggeMetric.equilateral_gram_determinant(1.0) == 0.75
    assert ReggeMetric.equilateral_gram_trace(1.0) == 2.0


def test_regge_curvature_deficit():
    dihedrals_flat = [math.pi / 2.0] * 4
    assert ReggeCurvature.is_flat_hinge(dihedrals_flat) is True
    assert math.isclose(ReggeCurvature.deficit_angle(dihedrals_flat), 0.0, abs_tol=1e-9)

    dihedrals_pos = [math.pi / 3.0] * 5
    assert ReggeCurvature.is_positive_curvature(dihedrals_pos) is True
    assert ReggeCurvature.is_flat_hinge(dihedrals_pos) is False


# ---------------------------------------------------------------------------
# 4. Verification Machinery (Track 030)
# ---------------------------------------------------------------------------


def test_alternation_monitor_lifecycle():
    monitor = AlternationMonitor(max_depth=12)
    assert len(monitor.routes) == 11
    assert "ROUTE_REPAIR" in monitor.routes
    assert "ROUTE_REFUSE" in monitor.routes

    assert monitor.evaluate_step(1, "s0", 1) == "ROUTE_CONTINUE"
    assert monitor.evaluate_step(2, "s1", 2) == "ROUTE_CONTINUE"
    assert monitor.evaluate_step(3, "s0", 1) == "ROUTE_REPAIR"
    assert monitor.evaluate_step(13, "s_deep", 100) == "ROUTE_REFUSE"


def test_dda_event_record_fuel_conservation():
    rec_valid = DDAEventRecord(
        budget=50, c_in=10, s_in=2, op="step", cost=5,
        c_out=15, s_out=1, d_in=0, d_out=0, obs_in=1, obs_out=1, delta=5,
    )
    assert rec_valid.fuel_conserved() is True

    rec_depleted = DDAEventRecord(
        budget=3, c_in=10, s_in=2, op="step", cost=5,
        c_out=15, s_out=1, d_in=0, d_out=0, obs_in=1, obs_out=1, delta=5,
    )
    assert rec_depleted.fuel_conserved() is False

    rec_broken = DDAEventRecord(
        budget=50, c_in=10, s_in=2, op="step", cost=5,
        c_out=12, s_out=1, d_in=0, d_out=0, obs_in=1, obs_out=1, delta=5,
    )
    assert rec_broken.fuel_conserved() is False


def test_kleene3_logic():
    K_F, K_T, K_U = Kleene3Logic.K_FALSE, Kleene3Logic.K_TRUE, Kleene3Logic.K_UNKNOWN

    assert Kleene3Logic.kleene_and(K_T, K_T) == K_T
    assert Kleene3Logic.kleene_and(K_F, K_U) == K_F
    assert Kleene3Logic.kleene_and(K_T, K_U) == K_U

    assert Kleene3Logic.kleene_or(K_T, K_U) == K_T
    assert Kleene3Logic.kleene_or(K_F, K_U) == K_U
    assert Kleene3Logic.kleene_or(K_F, K_F) == K_F

    assert Kleene3Logic.kleene_not(K_T) == K_F
    assert Kleene3Logic.kleene_not(K_F) == K_T
    assert Kleene3Logic.kleene_not(K_U) == K_U

    rec_depleted = DDAEventRecord(
        budget=2, c_in=10, s_in=2, op="step", cost=5,
        c_out=15, s_out=1, d_in=0, d_out=0, obs_in=1, obs_out=1, delta=5,
    )
    assert Kleene3Logic.evaluate_fuel_status(rec_depleted) == K_U


def test_verification_rgb_firewall():
    firewall = VerificationRGBFirewall()
    firewall.submit_red("prop_42")
    assert "prop_42" in firewall.red_proposals
    assert "prop_42" not in firewall.green_receipts

    res = firewall.execute_blue("prop_42", lambda: 10 > 5)
    assert res is True
    assert "prop_42" not in firewall.green_receipts
    assert firewall.authorize_green("prop_42", lambda: True)
    assert "prop_42" in firewall.green_receipts

    with pytest.raises(KeyError, match="Untracked proposition"):
        firewall.execute_blue("untracked", lambda: True)

    with pytest.raises(PermissionError, match="ERR_AUTHORITY_ESCALATION"):
        firewall.promote_to_genesis("prop_42")

    with pytest.raises(TypeError, match="bool"):
        firewall.execute_blue("prop_42", lambda: "false")
    assert "prop_42" not in firewall.green_receipts
    with pytest.raises(ValueError, match="passing"):
        firewall.authorize_green("prop_42", lambda: True)
    assert firewall.execute_blue("prop_42", lambda: True)
    assert firewall.authorize_green("prop_42", lambda: True)
    firewall.submit_red("prop_42")
    assert "prop_42" not in firewall.blue_verifications
    assert "prop_42" not in firewall.green_receipts


# ---------------------------------------------------------------------------
# 5. AST Codec Round-Trip & Refusals
# ---------------------------------------------------------------------------


def test_ground_roundtrip(sn_grammar: Grammar):
    ast = GroundToken()
    wire = serialize_sn(ast)
    assert wire == "<>"
    assert sn_grammar.accepts("sn_presentation", wire)
    assert deserialize_sn(wire) == ast


def test_supplied_roundtrip(sn_grammar: Grammar):
    for ch in ["a", "z", "0", "9"]:
        ast = SuppliedToken(mark=Glyph(ch))
        wire = serialize_sn(ast)
        assert wire == f"<{ch}>"
        assert sn_grammar.accepts("sn_presentation", wire)
        assert deserialize_sn(wire) == ast


def test_retained_pair_roundtrip(sn_grammar: Grammar):
    ast = RetainedPair(first=Glyph("a"), second=Glyph("b"))
    wire = serialize_sn(ast)
    assert wire == "<ab>"
    assert sn_grammar.accepts("sn_presentation", wire)
    assert deserialize_sn(wire) == ast


def test_directed_cut_roundtrip(sn_grammar: Grammar):
    ast = DirectedCut(src=Glyph("a"), tgt=Glyph("b"))
    wire = serialize_sn(ast)
    assert wire == "<a->b>"
    assert sn_grammar.accepts("sn_presentation", wire)
    assert deserialize_sn(wire) == ast


def test_simplex_cut_roundtrip(sn_grammar: Grammar):
    ast = SimplexCut(v0=Glyph("a"), v1=Glyph("b"))
    wire = serialize_sn(ast)
    assert wire == "[a,b]"
    assert sn_grammar.accepts("sn_presentation", wire)
    assert deserialize_sn(wire) == ast


def test_section_lift_roundtrip(sn_grammar: Grammar):
    bodies = [
        InnerBodyArrow(src=Glyph("a"), tgt=Glyph("b")),
        InnerBodyPair(first=Glyph("x"), second=Glyph("y")),
        InnerBodyGlyphs(glyphs=()),
        InnerBodyGlyphs(glyphs=(Glyph("a"),)),
        InnerBodyGlyphs(glyphs=(Glyph("a"), Glyph("b"), Glyph("c"))),
    ]
    for stage in [0, 1, 6, 42]:
        for b in bodies:
            ast = SectionLift(stage=stage, body=b)
            wire = serialize_sn(ast)
            assert sn_grammar.accepts("sn_presentation", wire)
            assert deserialize_sn(wire) == ast


def test_retraction_map_roundtrip(sn_grammar: Grammar):
    bodies = [
        InnerBodyArrow(src=Glyph("c"), tgt=Glyph("d")),
        InnerBodyPair(first=Glyph("0"), second=Glyph("1")),
        InnerBodyGlyphs(glyphs=()),
        InnerBodyGlyphs(glyphs=(Glyph("z"),)),
    ]
    for stage in [0, 1, 3, 10]:
        for b in bodies:
            ast = RetractionMap(stage=stage, body=b)
            wire = serialize_sn(ast)
            assert sn_grammar.accepts("sn_presentation", wire)
            assert deserialize_sn(wire) == ast


def test_nondescent_roundtrip(sn_grammar: Grammar):
    ast = NonDescent()
    wire = serialize_sn(ast)
    assert wire == "NON_DESCENT"
    assert sn_grammar.accepts("sn_presentation", wire)
    assert deserialize_sn(wire) == ast


def test_conformance_cases_roundtrip(sn_grammar: Grammar):
    cases = json.loads(CASES_PATH.read_text(encoding="utf-8"))
    for c in cases:
        if c["start"] == "sn_presentation":
            text = c["text"]
            if c["accept"]:
                ast = deserialize_sn(text)
                wire = serialize_sn(ast)
                assert wire == text
                assert sn_grammar.accepts("sn_presentation", wire)
            else:
                with pytest.raises(SnCodecError):
                    deserialize_sn(text)


VALID_CHARS = string.ascii_lowercase + string.digits


def _random_glyph(rng: random.Random) -> Glyph:
    return Glyph(rng.choice(VALID_CHARS))


def _random_inner_body(rng: random.Random) -> InnerBody:
    choice = rng.randint(0, 2)
    if choice == 0:
        return InnerBodyArrow(src=_random_glyph(rng), tgt=_random_glyph(rng))
    if choice == 1:
        return InnerBodyPair(first=_random_glyph(rng), second=_random_glyph(rng))
    k = rng.randint(0, 5)
    return InnerBodyGlyphs(glyphs=tuple(_random_glyph(rng) for _ in range(k)))


def _random_ast(rng: random.Random) -> SnNode:
    tag = rng.randint(0, 7)
    if tag == 0:
        return GroundToken()
    if tag == 1:
        return SuppliedToken(mark=_random_glyph(rng))
    if tag == 2:
        return RetainedPair(first=_random_glyph(rng), second=_random_glyph(rng))
    if tag == 3:
        return DirectedCut(src=_random_glyph(rng), tgt=_random_glyph(rng))
    if tag == 4:
        return SimplexCut(v0=_random_glyph(rng), v1=_random_glyph(rng))
    if tag == 5:
        return SectionLift(stage=rng.randint(0, 20), body=_random_inner_body(rng))
    if tag == 6:
        return RetractionMap(stage=rng.randint(0, 20), body=_random_inner_body(rng))
    return NonDescent()


def test_generative_property_roundtrip(sn_grammar: Grammar):
    """For the seeded generated sample, deserialize(serialize(ast)) == ast and grammar accepts."""
    rng = random.Random(20261005)
    for _ in range(200):
        ast = _random_ast(rng)
        wire = serialize_sn(ast)
        assert sn_grammar.accepts("sn_presentation", wire), f"Grammar rejected wire: {wire}"
        recovered = deserialize_sn(wire)
        assert recovered == ast, f"AST mismatch for {wire}: {recovered} != {ast}"
        assert serialize_sn(recovered) == wire


@pytest.mark.parametrize(
    "bad_wire",
    [
        "", "   ", "<", ">", "<abc>", "<a->>", "<->b>", "[a]", "[a,b,c]",
        "u_<abc>", "u_-1<a>", "r_<a>", "NON_DESCENT_EXTRA", "Op<1>", "<A>", "<a-b>",
    ],
)
def test_codec_refusals(bad_wire: str):
    with pytest.raises(SnCodecError):
        deserialize_sn(bad_wire)


@pytest.mark.parametrize("bad_wire", ["<١>", "<²>", "u_١<a>", "r_１<a>", "u_1<١>"])
def test_codec_rejects_unicode_digits_outside_the_ascii_grammar(bad_wire):
    with pytest.raises(SnCodecError):
        deserialize_sn(bad_wire)


@pytest.mark.parametrize("stage", [True, 1.5, "1", -1])
def test_stage_requires_an_actual_nonnegative_integer(stage):
    with pytest.raises(SnCodecError):
        SectionLift(stage, InnerBodyGlyphs(()))


# ---------------------------------------------------------------------------
# 6. Audit, WIR, Chromatic & Contract Validation
# ---------------------------------------------------------------------------


def test_wire_v1_parsing_and_rendering():
    cases = [
        ("<>", SN("ground")),
        ("NON_DESCENT", SN("non_descent")),
        ("<a>", SN("mark", ("a",))),
        ("<ab>", SN("pair", ("a", "b"))),
        ("<a->b>", SN("cut", ("a", "b"))),
        ("[a,b]", SN("simplex", ("a", "b"))),
        ("u_6<a->b>", SN("u", ("6", SN("legacy_body", ("a->b",))))),
        ("r_6<ab>", SN("r", ("6", SN("legacy_body", ("ab",))))),
    ]
    for wire, expected_node in cases:
        node = parse_sn(wire, "sn-wire-v1")
        assert node == expected_node
        assert render_sn(node, "sn-wire-v1") == wire
        assert wire_issue(wire, "sn-wire-v1") is None


def test_wire_v2_recursive_parsing_and_rendering():
    cases = [
        ("u_0<<>>", SN("u", ("0", SN("ground")))),
        ("r_6<u_6<<ab>>>", SN("r", ("6", SN("u", ("6", SN("pair", ("a", "b"))))))),
    ]
    for wire, expected_node in cases:
        node = parse_sn(wire, "sn-wire-v2")
        assert node == expected_node
        assert render_sn(node, "sn-wire-v2") == wire
        assert wire_issue(wire, "sn-wire-v2") is None


def test_wire_profile_rejection():
    with pytest.raises(ValueError, match="Outside sn-wire-v1"):
        parse_sn("r_6<u_6<<ab>>>", "sn-wire-v1")
    assert wire_issue("r_6<u_6<<ab>>>", "sn-wire-v1") is not None

    with pytest.raises(ValueError, match="Declare sn-wire-v1 or sn-wire-v2"):
        parse_sn("<>", "unknown-profile")


def test_packet_parsing_and_rendering():
    parsed = parse_packet("<<rat><pos><1><1>>")
    assert parsed.kind == "composite"
    rendered = render_packet(parsed)
    assert rendered == "<<rat><pos><1><1>>"


def test_tagged_codec_rational():
    rational = term("rat", atom("pos"), atom("1"), atom("1"))
    assert render_packet(rational) == "<<rat><pos><1><1>>"


def test_tagged_codec_v1_legacy_body_roundtrip():
    source = parse_sn("u_6<a->b>", "sn-wire-v1")
    code = encode_sn(source)
    assert render_packet(code) == "<<u><6><<bodycut><a><b>>>"
    assert decode_sn(code, "sn-wire-v1") == source


def test_tagged_codec_v2_nested_roundtrip():
    nested = parse_sn("r_6<u_6<<ab>>>", "sn-wire-v2")
    code = encode_sn(nested)
    assert decode_sn(code, "sn-wire-v2") == nested


def test_verify_wir_single_oriented():
    res = verify_wir(("false", "true"), {("false", "true"): 1, ("true", "false"): 0})
    assert res == {
        "carrier_size": 2,
        "primitive_endpoint_arity": 2,
        "asserted_pair_count": 1,
        "witness_occurrence_count": 1,
    }


def test_verify_wir_symmetric_multi_witness():
    res = verify_wir(("a", "b"), {("a", "b"): 2, ("b", "a"): 1})
    assert res == {
        "carrier_size": 2,
        "primitive_endpoint_arity": 2,
        "asserted_pair_count": 2,
        "witness_occurrence_count": 3,
    }


def test_verify_wir_self_loop_refused():
    with pytest.raises(ValueError, match="Irreflexivity violated"):
        verify_wir(("a", "b"), {("a", "a"): 1})


def test_verify_wir_duplicate_carrier_identities_refused():
    with pytest.raises(ValueError, match="Carrier identities must be unique"):
        verify_wir(("a", "a"), {("a", "b"): 1})


def test_verify_wir_no_inhabited_primitive_distinction():
    with pytest.raises(ValueError, match="No inhabited primitive distinction"):
        verify_wir(("a", "b"), {("a", "b"): 0})


def test_minimum_tag_values_single_pair():
    assert minimum_tag_values(("a", "b"), (("a", "b"),)) == 2


def test_minimum_tag_values_triangle():
    triangle_edges = (("a", "b"), ("b", "c"), ("a", "c"))
    assert minimum_tag_values(("a", "b", "c"), triangle_edges) == 3


def test_minimum_tag_values_even_cycle():
    c4_edges = (("a", "b"), ("b", "c"), ("c", "d"), ("d", "a"))
    assert minimum_tag_values(("a", "b", "c", "d"), c4_edges) == 2


def test_minimum_tag_values_budget_exceeded():
    with pytest.raises(ValueError, match="Declared finite search budget exceeded"):
        minimum_tag_values(("a", "b", "c", "d", "e", "f", "g"), ())


def test_validate_all_normal_form_contracts():
    schema = load_yaml(SCHEMA_PATH)
    contracts = [p.name for p in sorted(NORMAL_FORMS_DIR.glob("nf.*.yaml"))]
    assert len(contracts) == 8
    for contract_file in contracts:
        path = NORMAL_FORMS_DIR / contract_file
        assert path.is_file(), f"Missing contract {contract_file}"
        contract_data = load_yaml(path)
        issues = validate_contract(contract_data, schema)
        assert issues == [], f"Validation findings in {contract_file}: {issues}"


def test_validate_contract_detects_schema_defect():
    schema = load_yaml(SCHEMA_PATH)
    contract_data = load_yaml(NORMAL_FORMS_DIR / "nf.epistemic.pvnf.yaml")
    del contract_data["certification"]["loss_ledger_trigger_id"]
    issues = validate_contract(contract_data, schema)
    assert any("Missing certification.loss_ledger_trigger_id" in issue for issue in issues)


# ---------------------------------------------------------------------------
# 7. Grammar Conformance & Mirror CLI Smoke
# ---------------------------------------------------------------------------


def _load_cases():
    return json.loads(CASES_PATH.read_text(encoding="utf-8"))


@pytest.mark.parametrize(
    "case", _load_cases(), ids=lambda c: f"{c['id']}_{c['start']}_{c['text']}_{c['accept']}"
)
def test_sn_conformance_case(sn_grammar: Grammar, case: dict):
    actual = sn_grammar.accepts(case["start"], case["text"])
    assert actual == case["accept"], (
        f"Failed case {case['id']}: start={case['start']!r}, text={case['text']!r}, "
        f"expected={case['accept']}, got={actual}"
    )


def test_sn_grammar_all_rules_defined(sn_grammar: Grammar):
    assert len(sn_grammar.rules) >= 15
    assert "sn_presentation" in sn_grammar.rules
    assert "ground_token" in sn_grammar.rules
    assert "supplied_token" in sn_grammar.rules
    assert "relation_token" in sn_grammar.rules
    assert "section_lift" in sn_grammar.rules
    assert "retraction_map" in sn_grammar.rules
    assert "non_descent" in sn_grammar.rules


def test_multi_adapter_receipt_packet_conformance(sn_grammar: Grammar):
    """Validate multi-adapter receipt packets for example levels E10-E21."""
    multi_adapter_packets = [
        ("u_10<a>", 10, True),
        ("u_11<a->b>", 11, True),
        ("r_12<a->b>", 12, True),
        ("u_13<ab>", 13, True),
        ("r_14<a,b>", 14, True),
        ("u_15<a->b>", 15, True),
        ("r_16<ab>", 16, True),
        ("u_17<a->b>", 17, True),
        ("u_18<a,b>", 18, True),
        ("r_19<a->b>", 19, True),
        ("u_20<a,b>", 20, True),
        ("u_21<a->b>", 21, True),
    ]
    for wire, expected_stage, should_accept in multi_adapter_packets:
        assert sn_grammar.accepts("sn_presentation", wire) == should_accept, f"EBNF failed for wire {wire!r}"
        ast_node = deserialize_sn(wire)
        assert isinstance(ast_node, (SectionLift, RetractionMap))
        assert ast_node.stage == expected_stage


def test_mirror_checks_and_main_dispatch():
    run_mirror_checks()
    assert sn_main(["mirror"]) == 0


def test_inspect_grammar_cross_oracle_matrix_and_probes(capsys):
    report = inspect_grammar(SN_EBNF_PATH, CASES_PATH)
    assert report["duplicate_productions"] == []
    assert report["undefined_references"] == []
    assert report["unreachable_rules"] == []
    summary = report["summary"]
    assert summary["ebnf_mismatch_ids"] == []
    assert summary["probe_ebnf_mismatch_names"] == []
    assert summary["audit_v2_vs_ebnf_case_ids"]
    assert summary["probe_audit_v2_vs_ebnf_names"]
    assert all(r["semantic_status"] == "syntax_only_not_admitted" for r in report["rows"])
    assert all(p["semantic_status"] == "syntax_only_not_admitted" for p in report["probes"])
    assert summary["probe_flag_counts"].get("leading_zero_stage", 0) >= 1
    assert summary["probe_flag_counts"].get("reflexive_directed_cut", 0) >= 1

    rc = sn_main(["inspect-grammar"])
    assert rc == 0
    out = capsys.readouterr().out
    parsed = json.loads(out)
    assert parsed["summary"]["cases_total"] == summary["cases_total"]

