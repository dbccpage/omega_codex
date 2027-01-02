"""G2 presentation, transport, and productive-failure tests.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
from pathlib import Path


from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    ChoiceRecord,
    FailureOutcomeKind,
    NecessityChoiceDebtJudgment,
    NecessityProposition,
    PresentationRecord,
    PresentationTransition,
    TransportMorphism,
    UniquenessClaim,
    check_boolean_parity_triangle,
    classify_failure_outcome,
    evaluate_constraint_relaxations,
    evaluate_probe_separator,
    evaluate_reciprocal_transport_and_holonomy,
    validate_extension_judgment,
    validate_presentation_transition,
)

REPO_ROOT = Path(__file__).resolve().parents[5]


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()




def test_g2_t3_presentation_transition_10_fields_and_independent_judgments() -> None:
    """T3: Validate 10-field PresentationTransition, reject vacuous necessity & unjustified uniqueness."""
    valid_judgment = NecessityChoiceDebtJudgment(
        necessity=NecessityProposition(
            comparison_class="finite_observer_extensions",
            property_name="carries_parity_separation_bit",
            status="ESTABLISHED",
            witnessed_successful_members=("P1_parity_lift",),
        ),
        uniqueness=UniquenessClaim(claimed=False),
        choice=ChoiceRecord(
            chosen_id="P1_parity_lift",
            alternatives=("P1_parity_lift", "P1_redundant_bit_lift"),
            rationale="Minimal finite carrier lifting the parity obstruction.",
        ),
        debt_obligations=("OWE-EXT-MINIMALITY",),
    )
    transition = PresentationTransition(
        transition_id="TR-P0-P1",
        from_presentation_id="P0_three_window",
        to_presentation_id="P1_parity_lift",
        transport_kind="extension",
        original_obstruction="DER-52 three-window parity frustration on {0,1}^3",
        operations_tried=("finite_local_gluing_search_2^3",),
        successor_construction="Add explicit cocycle witness register on finite carrier",
        preserved_content=("pairwise_window_satisfaction",),
        lost_content=("strict_single_valued_section_without_cocycle",),
        added_expressibility=("distinguishes_frustrated_vs_consistent_triple",),
        new_terms=("T_cocycle_register",),
        necessity_choice_debt=valid_judgment,
        competitors=("P1_redundant_bit_lift",),
        distinguishing_test="Minimal bit-width cost under shared pairwise-readout task",
        source_edition="7d9d38a0f50d9f27484dd2235b721c8318a70433",
    )
    assert validate_presentation_transition(transition).is_ok

    # Negative control 1: Vacuous necessity (ESTABLISHED with empty comparison class witnesses) -> rejected
    vacuous = NecessityChoiceDebtJudgment(
        necessity=NecessityProposition(
            comparison_class="empty_class",
            property_name="any_property",
            status="ESTABLISHED",
            witnessed_successful_members=(),
        ),
        uniqueness=UniquenessClaim(claimed=False),
        choice=ChoiceRecord(chosen_id="P1"),
    )
    assert validate_extension_judgment(vacuous).is_err

    # Negative control 2: Unjustified uniqueness (old-readout recovery without equivalence witness) -> rejected
    unjust_no_wit = NecessityChoiceDebtJudgment(
        necessity=NecessityProposition("finite_ext", "prop", status="UNRESOLVED"),
        uniqueness=UniquenessClaim(claimed=True, equivalence_relation="iso", equivalence_witness_id=""),
        choice=ChoiceRecord(chosen_id="P1"),
    )
    assert validate_extension_judgment(unjust_no_wit).is_err

    # Negative control 3: Second distinct successful extension defeats uniqueness claim -> rejected
    unjust_two_ext = NecessityChoiceDebtJudgment(
        necessity=NecessityProposition("finite_ext", "prop", status="UNRESOLVED"),
        uniqueness=UniquenessClaim(
            claimed=True,
            equivalence_relation="iso",
            known_distinct_extensions=("P1_parity_lift", "P1_redundant_bit_lift"),
            equivalence_witness_id="WIT-1",
        ),
        choice=ChoiceRecord(chosen_id="P1_parity_lift"),
    )
    assert validate_extension_judgment(unjust_two_ext).is_err


def test_g2_t3_reciprocal_transport_without_derivation_cycle_and_observable_holonomy() -> None:
    """T3: Witnessed reciprocal transport between two presentation families preserves acyclic derivation & nontrivial holonomy."""
    p0 = PresentationRecord(
        presentation_id="P0_gauge",
        family="gauge_frame_A",
        carrier_states=("+a", "-a", "+b", "-b"),
        readouts={
            "gauge_invariant_class": {"+a": "A", "-a": "A", "+b": "B", "-b": "B"},
            "sign_representative": {"+a": "+", "-a": "-", "+b": "+", "-b": "-"},
        },
        terms=("T_finite_gauge",),
    )
    p1 = PresentationRecord(
        presentation_id="P1_chart",
        family="chart_frame_B",
        carrier_states=("c0", "c1", "c2", "c3"),
        readouts={
            "gauge_invariant_class": {"c0": "A", "c1": "A", "c2": "B", "c3": "B"},
        },
        terms=("T_finite_gauge",),
    )
    f_map = TransportMorphism(
        morphism_id="M_P0_TO_P1",
        from_presentation="P0_gauge",
        to_presentation="P1_chart",
        state_map={"+a": "c0", "-a": "c1", "+b": "c2", "-b": "c3"},
        preserved_readouts=("gauge_invariant_class",),
        lost_readouts=(),
        terms=("T_finite_gauge",),
        witness_id="WIT-ISO-F",
    )
    # Return map swaps representative signs (+a <-> -a, +b <-> -b): nontrivial holonomy!
    g_map = TransportMorphism(
        morphism_id="M_P1_TO_P0",
        from_presentation="P1_chart",
        to_presentation="P0_gauge",
        state_map={"c0": "-a", "c1": "+a", "c2": "-b", "c3": "+b"},
        preserved_readouts=("gauge_invariant_class",),
        lost_readouts=("sign_representative",),
        terms=("T_finite_gauge",),
        witness_id="WIT-ISO-G",
    )
    res = evaluate_reciprocal_transport_and_holonomy(
        presentations={"P0_gauge": p0, "P1_chart": p1},
        derivation_edges=[("OWE-01", "DER-10"), ("DER-10", "DER-20")],
        transport_morphisms={"M_P0_TO_P1": f_map, "M_P1_TO_P0": g_map},
        loop_morphism_ids=("M_P0_TO_P1", "M_P1_TO_P0"),
    )
    assert res.is_ok, res
    hol = res.unwrap()
    assert hol.derivation_graph_acyclic is True
    assert hol.is_trivial_holonomy is False
    assert hol.displaced_pairs == (("+a", "-a"), ("-a", "+a"), ("+b", "-b"), ("-b", "+b"))
    assert "gauge_invariant_class" in hol.preserved_readouts
    assert "sign_representative" in hol.broken_readouts

    # Negative control: derivation cycle is rejected even with valid transport
    bad_cycle = evaluate_reciprocal_transport_and_holonomy(
        presentations={"P0_gauge": p0, "P1_chart": p1},
        derivation_edges=[("DER-10", "DER-20"), ("DER-20", "DER-10")],
        transport_morphisms={"M_P0_TO_P1": f_map, "M_P1_TO_P0": g_map},
        loop_morphism_ids=("M_P0_TO_P1", "M_P1_TO_P0"),
    )
    assert bad_cycle.is_err

    # Negative control: out-of-carrier image state rejected
    bad_image_f = TransportMorphism(
        morphism_id="M_BAD_IMG",
        from_presentation="P0_gauge",
        to_presentation="P1_chart",
        state_map={"+a": "OUT_OF_CARRIER", "-a": "c1", "+b": "c2", "-b": "c3"},
        preserved_readouts=("gauge_invariant_class",),
        lost_readouts=(),
        terms=("T_finite_gauge",),
        witness_id="WIT-BAD-IMG",
    )
    assert evaluate_reciprocal_transport_and_holonomy(
        presentations={"P0_gauge": p0, "P1_chart": p1},
        derivation_edges=[("OWE-01", "DER-10")],
        transport_morphisms={"M_BAD_IMG": bad_image_f, "M_P1_TO_P0": g_map},
        loop_morphism_ids=("M_BAD_IMG", "M_P1_TO_P0"),
    ).is_err

    # Negative control: dishonest preserved_readouts claim (claims sign_representative preserved despite swap) rejected
    dishonest_f = TransportMorphism(
        morphism_id="M_DISHONEST",
        from_presentation="P0_gauge",
        to_presentation="P1_chart",
        state_map={"+a": "c2", "-a": "c1", "+b": "c0", "-b": "c3"},
        preserved_readouts=("gauge_invariant_class",),
        lost_readouts=(),
        terms=("T_finite_gauge",),
        witness_id="WIT-DISHONEST",
    )
    assert evaluate_reciprocal_transport_and_holonomy(
        presentations={"P0_gauge": p0, "P1_chart": p1},
        derivation_edges=[("OWE-01", "DER-10")],
        transport_morphisms={"M_DISHONEST": dishonest_f, "M_P1_TO_P0": g_map},
        loop_morphism_ids=("M_DISHONEST", "M_P1_TO_P0"),
    ).is_err


def test_g2_t8_productive_failure_parity_triangle_relaxations_and_probe_library() -> None:
    """T8: Distinguish 4 failure kinds, reject Boolean parity triangle joint realization, test relaxations & probe library."""
    f_digest = classify_failure_outcome(
        target_id="DER-10", failed_inference="hash_check", terms=("S0",), digest_valid=False
    )
    f_route = classify_failure_outcome(
        target_id="DER-10", failed_inference="support", terms=("S0",), route_present=False
    )
    f_exhaust = classify_failure_outcome(
        target_id="DER-10", failed_inference="search", terms=("S0",), search_exhausted=True, search_bound={"steps": 64}
    )
    f_ce = classify_failure_outcome(
        target_id="OWE-3665",
        failed_inference="shift_invariance",
        terms=("S0",),
        counterexample_witness={"scores": [0, 1], "shifted": [100, 101]},
        counterexample_reproduced=True,
    )
    assert f_digest.outcome_kind == FailureOutcomeKind.OPERATIONAL_MALFORMED_DIGEST
    assert f_digest.is_operational_error is True and f_digest.is_refutation is False
    assert f_route.outcome_kind == FailureOutcomeKind.MISSING_ROUTE_UNSUPPORTED and f_route.is_refutation is False
    assert f_exhaust.outcome_kind == FailureOutcomeKind.EXHAUSTED_FINITE_SEARCH and f_exhaust.is_refutation is False
    assert f_ce.outcome_kind == FailureOutcomeKind.VALID_MATHEMATICAL_COUNTEREXAMPLE and f_ce.is_refutation is True

    # Boolean parity triangle: each single & each pair satisfiable, triple unsatisfiable!
    tri = check_boolean_parity_triangle()
    assert tri.individually_all_satisfiable is True
    assert tri.pairwise_all_satisfiable is True
    assert len(tri.pairwise_witnesses) == 3
    assert tri.jointly_realizable is False
    assert tri.joint_solutions == ()
    assert tri.obstruction_kind == "LOCAL_PAIRWISE_GLOBAL_FRUSTRATION"

    # Single-constraint relaxations record exact removed constraints and restore satisfiability
    relaxations = evaluate_constraint_relaxations(
        variables=("x0", "x1", "x2"),
        domain=(0, 1),
        constraints={
            "c01_eq": lambda a: a["x0"] == a["x1"],
            "c12_eq": lambda a: a["x1"] == a["x2"],
            "c20_neq": lambda a: a["x2"] != a["x0"],
        },
    )
    assert len(relaxations) == 3
    assert all(opt.restores_joint_realization for opt in relaxations)
    assert {opt.removed_constraint for opt in relaxations} == {"c01_eq", "c12_eq", "c20_neq"}

    # Probe library separator vs missing separator
    probe_ok = evaluate_probe_separator(
        state_a="s1", state_b="s2", probe_library={"p_const": {"s1": 0, "s2": 0}, "p_sep": {"s1": 0, "s2": 1}}
    )
    assert probe_ok.separated is True and probe_ok.separating_probe_id == "p_sep"

    probe_gap = evaluate_probe_separator(
        state_a="s1", state_b="s2", probe_library={"p_const": {"s1": 0, "s2": 0}}
    )
    assert probe_gap.separated is False
    assert probe_gap.outcome_kind == FailureOutcomeKind.EXHAUSTED_FINITE_SEARCH


# ---------------------------------------------------------------------------
# G3 (T4, T6, T10): Closures, Packet Fidelity, Symbol Spans & Atomic Publication
# ---------------------------------------------------------------------------


