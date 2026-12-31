"""Edge-derived dual-cell Bianchi word. The scalar counterexample stays in place."""

from __future__ import annotations

import sympy as sp

from gr_l1.domain.regge.dual_cell_word import edge_derived_dual_cell_word
from gr_l1.domain.regge.freudenthal_bianchi import four_torus_linearized_scalar_bianchi


def test_edge_derived_word_is_identity_and_controls_fail() -> None:
    word = edge_derived_dual_cell_word()
    assert word.is_ok()
    value = word.value
    assert value["geometric_bianchi"] == "unresolved"
    assert value["algebraic_control_is_identity"] is True
    assert value["edge_derived_word_is_identity"] is False
    assert value["omitted_transport_is_identity"] is False
    assert value["reversed_factor_is_identity"] is False
    assert value["lorentz_boost_refusal"] == "NON_ORTHOGONAL_FACTOR"
    assert value["base_point"] == 0
    assert value["orientations"] == [1, 1]
    assert value["authority_effect"] == "None"
    identity = [
        ["1", "0", "0"],
        ["0", "1", "0"],
        ["0", "0", "1"],
    ]
    assert value["algebraic_control_product"] == identity
    assert value["edge_derived_product"] == [
        ["-3/125", "-608/625", "-144/625"],
        ["96/125", "81/625", "-392/625"],
        ["16/25", "-24/125", "93/125"],
    ]


def test_scalar_bianchi_counterexample_is_preserved() -> None:
    scalar = four_torus_linearized_scalar_bianchi()
    printed = scalar["d2_epsilon_derivative_at_flat_metric"]
    assert printed == "sqrt(3)/2 + 1"
    assert sp.sympify(str(printed)) == 1 + sp.sqrt(3) / 2
    assert scalar["authority_effect"] == "None"
