"""Signed triangular overlap. The unsigned patch-label fit stays a countermodel."""

from __future__ import annotations

from fractions import Fraction
from itertools import permutations

from gr_l1.application.pipelines.presheaf_lp_coupling import (
    evaluate_signed_triangular_overlap,
    unsigned_patch_label_fit,
)
from gr_l1.domain.geometry.complex import build_4simplex_boundary_3sphere
from gr_l1.domain.presheaf import CausalEvent, CausalSet, DensityMatrix, QuantumPresheaf
from gr_l1.domain.result import Err, Ok

ZERO = (0, 0, 0)
AGREE = ((1, -1, 0), (1, -1, 0))
SPLIT = ((1, 0, 0), (0, 0, 0))


def _same_signed_permutation(
    left_repair: tuple[object, ...],
    left_witness: tuple[object, ...],
    right_repair: tuple[object, ...],
    right_witness: tuple[object, ...],
) -> bool:
    for order in permutations(range(3)):
        for sign in (1, -1):
            repair = tuple(sign * left_repair[index] for index in order)
            witness = tuple(sign * left_witness[index] for index in order)
            if repair == right_repair and witness == right_witness:
                return True
    return False


def test_compatible_triangle_is_zero_and_matrix_is_refused() -> None:
    complex_obj = build_4simplex_boundary_3sphere()
    outcome = evaluate_signed_triangular_overlap(
        complex_obj, (0, 1, 2), AGREE, (ZERO, ZERO), (1, 1)
    )
    assert isinstance(outcome, Ok)
    report = outcome.value
    assert report.hasse_restriction_defect == 0
    assert report.shared_past_mismatch == 0
    assert report.certified_repair_cost == 0
    assert report.verdict == "compatible"
    assert report.repairs_unsigned_countermodel is False
    assert report.inlet_solve_consumer is False
    assert report.authority_effect == "None"
    refused = evaluate_signed_triangular_overlap(
        complex_obj,
        (0, 1, 2),
        AGREE,
        (ZERO, ZERO),
        repair_matrix=[[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    )
    assert isinstance(refused, Err)
    assert refused.error.code == "REPAIR_MATRIX_SUPPLIED"


def test_obstructed_triangle_is_not_a_relabeling_of_the_compatible_case() -> None:
    complex_obj = build_4simplex_boundary_3sphere()
    outcome = evaluate_signed_triangular_overlap(
        complex_obj, (0, 1, 2), SPLIT, (ZERO, ZERO), (1, 1)
    )
    assert isinstance(outcome, Ok)
    report = outcome.value
    assert report.hasse_restriction_defect == 1
    assert report.shared_past_mismatch == 0
    assert report.certified_repair_cost == 1
    assert report.verdict == "obstructed"
    assert report.repair_on_edges == (Fraction(-2, 3), Fraction(1, 3), Fraction(1, 3))
    assert report.dual_witness == (Fraction(-1), Fraction(-1), Fraction(-1))


def test_relabeling_and_orientation_preserve_the_verdict() -> None:
    complex_obj = build_4simplex_boundary_3sphere()
    original = evaluate_signed_triangular_overlap(
        complex_obj, (0, 1, 2), SPLIT, ((1, 0, 0), (0, 0, 0)), (1, 1)
    )
    cycled = evaluate_signed_triangular_overlap(
        complex_obj,
        (1, 2, 0),
        ((0, 0, 1), (0, 0, 0)),
        ((0, 0, 1), (0, 0, 0)),
        (1, 1),
    )
    flipped = evaluate_signed_triangular_overlap(
        complex_obj, (0, 1, 2), SPLIT, ((1, 0, 0), (0, 0, 0)), (-1, -1)
    )
    assert isinstance(original, Ok) and isinstance(cycled, Ok) and isinstance(flipped, Ok)
    assert original.value.verdict == cycled.value.verdict == flipped.value.verdict == "obstructed"
    assert _same_signed_permutation(
        original.value.repair_on_edges,
        original.value.dual_witness,
        cycled.value.repair_on_edges,
        cycled.value.dual_witness,
    )
    assert _same_signed_permutation(
        original.value.repair_on_edges,
        original.value.dual_witness,
        flipped.value.repair_on_edges,
        flipped.value.dual_witness,
    )
    assert original.value.shared_past_mismatch == cycled.value.shared_past_mismatch == 1
    assert flipped.value.shared_past_mismatch == 1
    mixed = evaluate_signed_triangular_overlap(
        complex_obj,
        (0, 1, 2),
        ((-2, -1, 2), (0, 0, 0)),
        (ZERO, ZERO),
        (1, 1),
    )
    reversed_mixed = evaluate_signed_triangular_overlap(
        complex_obj,
        (0, 1, 2),
        ((-2, -1, 2), (0, 0, 0)),
        (ZERO, ZERO),
        (-1, -1),
    )
    assert isinstance(mixed, Ok) and isinstance(reversed_mixed, Ok)
    assert mixed.value.hasse_restriction_defect == 5
    assert reversed_mixed.value.hasse_restriction_defect == 5
    assert mixed.value.shared_past_mismatch == reversed_mixed.value.shared_past_mismatch == 0
    assert mixed.value.certified_repair_cost == reversed_mixed.value.certified_repair_cost == 1
    assert mixed.value.verdict == reversed_mixed.value.verdict == "obstructed"
    assert _same_signed_permutation(
        mixed.value.repair_on_edges,
        mixed.value.dual_witness,
        reversed_mixed.value.repair_on_edges,
        reversed_mixed.value.dual_witness,
    )
    assert Fraction(0) not in mixed.value.repair_on_edges
    assert Fraction(0) not in reversed_mixed.value.repair_on_edges


def _product_diamond(patches: tuple[tuple[int, DensityMatrix], ...]) -> QuantumPresheaf:
    root = DensityMatrix.from_raw(2, [1, 0, 0, 0])
    assignments = ((0, root), (1, root), *patches)
    causal = CausalSet.from_relations(
        [CausalEvent(label) for label, _ in assignments],
        [(root_label, label) for root_label in (0, 1) for label, _ in patches],
    )
    presheaf = QuantumPresheaf(causal_set=causal, event_indexed_qubits=True)
    for label, state in assignments:
        assigned = presheaf.try_assign_state(CausalEvent(label), state)
        assert isinstance(assigned, Ok)
        presheaf = assigned.value
    return presheaf


def test_unsigned_fit_moves_when_patch_labels_swap() -> None:
    diagonal = [0] * 64
    diagonal[0] = 1
    good = DensityMatrix.from_raw(8, diagonal)
    diagonal = [0] * 64
    diagonal[54] = 1
    bad = DensityMatrix.from_raw(8, diagonal)
    low = unsigned_patch_label_fit(_product_diamond(((5, good), (6, bad))))
    high = unsigned_patch_label_fit(_product_diamond(((5, bad), (6, good))))
    assert isinstance(low, Ok) and isinstance(high, Ok)
    assert low.value["unsigned_scalar_fit"] == 0
    assert high.value["unsigned_scalar_fit"] == 4
    assert low.value["hasse_restriction_defect"] == high.value["hasse_restriction_defect"] == 4
    assert low.value["shared_past_mismatch"] == high.value["shared_past_mismatch"] == 2
    assert low.value["repairs_signed_triangle"] is False
    triangle = evaluate_signed_triangular_overlap(
        build_4simplex_boundary_3sphere(), (0, 1, 2), SPLIT, (ZERO, ZERO), (1, 1)
    )
    assert isinstance(triangle, Ok)
    assert triangle.value.repairs_unsigned_countermodel is False
    assert triangle.value.verdict == "obstructed"
