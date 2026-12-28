"""Finite checks for fiber descent, section selection, and uniqueness boundaries.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util
import sys
from fractions import Fraction
from pathlib import Path
from types import ModuleType


def _load() -> ModuleType:
    module_name = "band003_fiber_descent"
    if module_name in sys.modules:
        return sys.modules[module_name]
    module_path = Path(__file__).resolve().with_name("fiber_descent.py")
    spec = importlib.util.spec_from_file_location(module_name, module_path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module


FD = _load()


def test_truth_tables_and_quarter_turn_composition() -> None:
    assert FD.truth_table(FD.hidden_toggle) == (
        ((False, False), (False, True)),
        ((False, True), (False, False)),
        ((True, False), (True, True)),
        ((True, True), (True, False)),
    )
    assert FD.truth_table(FD.hidden_leak) == (
        ((False, False), (False, False)),
        ((False, True), (True, True)),
        ((True, False), (True, False)),
        ((True, True), (False, True)),
    )
    assert FD.truth_table(FD.visible_toggle) == (
        ((False, False), (True, False)),
        ((False, True), (True, True)),
        ((True, False), (False, False)),
        ((True, True), (False, True)),
    )
    assert FD.truth_table(FD.quarter_turn) == (
        ((False, False), (False, True)),
        ((False, True), (True, True)),
        ((True, False), (False, False)),
        ((True, True), (True, False)),
    )
    chosen = FD.selected(FD.report, FD.quarter_turn, FD.section)
    assert chosen(False) is False
    assert chosen(True) is False
    square = FD.compose(FD.quarter_turn, FD.quarter_turn)
    chosen_square = FD.selected(FD.report, square, FD.section)
    assert chosen_square(False) is True
    assert chosen_square(True) is False
    assert chosen_square(False) != chosen(chosen(False))


def test_six_predicate_profiles() -> None:
    expected = {
        "hidden_toggle": (True, False, False, False, False, True, (False, True)),
        "hidden_leak": (False, True, False, False, True, True, ()),
        "visible_toggle": (False, False, True, False, True, True, ()),
        "quarter_turn": (True, True, True, True, False, True, (False,)),
    }
    for name, transform in FD.NAMED_TRANSFORMS.items():
        profile = FD.predicate_profile(transform)
        assert (
            profile.escapes,
            profile.descent_failure,
            profile.projected_motion,
            profile.composition_defect,
            profile.literal_invariance,
            profile.observational_zero,
            profile.escape_at,
        ) == expected[name]
    leak_pairs = FD.obstruction_pairs(
        FD.CARRIER,
        FD.report,
        lambda state: FD.report(FD.hidden_leak(state)),
    )
    assert ((False, False), (False, True)) in leak_pairs
    assert FD.descends(FD.CARRIER, FD.report, FD.hidden_toggle) is True
    assert FD.descends(FD.CARRIER, FD.report, FD.hidden_leak) is False


def test_enumerate_256_maps_and_four_sections() -> None:
    exhaustion = FD.exhaust_transformations()
    assert exhaustion.map_count == 256
    assert exhaustion.section_count == 4
    assert exhaustion.descent_count == 64
    assert exhaustion.law_matches_existence is True
    assert exhaustion.sections_agree_when_descent_holds is True
    assert exhaustion.composition_iff_fiber_law is True
    assert exhaustion.observational_zero_always is True
    assert len(FD.boolean_tables()) == 4
    assert len(FD.sections()) == 4


def test_empty_source_and_nonsurjective_uniqueness() -> None:
    cases = {case.name: case for case in FD.uniqueness_controls()}
    empty_one = cases["empty_source_singleton_mark"]
    assert empty_one.source_size == 0
    assert empty_one.descended_maps == 1
    assert empty_one.surjective is False
    assert empty_one.unique is True
    assert empty_one.subsingleton_marks is True

    empty_two = cases["empty_source_two_marks"]
    assert empty_two.descended_maps == 4
    assert empty_two.surjective is False
    assert empty_two.unique is False

    missed = cases["unrealized_bool_mark"]
    assert missed.descended_maps == 2
    assert missed.surjective is False
    assert missed.unique is False

    onto = cases["surjective_negation"]
    assert onto.descended_maps == 1
    assert onto.surjective is True
    assert onto.unique is True


def test_tfqm_population_is_descent_failure() -> None:
    witness = FD.population_descent()
    assert witness.shared_population == (Fraction(9, 25), Fraction(16, 25))
    assert FD.population(FD.PSI_PLUS) == FD.population(FD.PSI_MINUS)
    assert witness.same_report is True
    assert witness.rotated_plus == (Fraction(-7, 25), Fraction(24, 25))
    assert witness.rotated_minus == (Fraction(1), Fraction(0))
    assert witness.population_plus == (Fraction(49, 625), Fraction(576, 625))
    assert witness.population_minus == (Fraction(1), Fraction(0))
    assert witness.split_demand is True
    assert "rotation_population_witness" in FD.TFQM_PROVENANCE
    assert "010_theory_of_finite_quantum_mechanics" in FD.TFQM_PROVENANCE
