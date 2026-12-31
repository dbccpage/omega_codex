"""Gluing detects a defect, repairs that defect, and forgets a kernel datum."""

from __future__ import annotations

from fractions import Fraction

from gr_l1.domain.cochain.gluing_detection import (
    EXPOSED_EXTENSION,
    KERNEL_DATUM,
    OLD_CLOSED_DATUM,
    REPAIRED_EXTENSION,
    circulation,
    coboundary_matrix,
    gluing_detection_report,
    restrict_to_old,
)
from gr_l1.domain.cochain.relative_extension import (
    triangle_attachment,
    verify_restriction_contractivity_and_loss,
)
from gr_l1.domain.geometry.two_patch_carrier import (
    EDGES_EXTENDED,
    EDGES_K,
    FACE_ATTACHED,
    FACE_K,
    VERTICES_EXTENDED,
    VERTICES_K,
)
from gr_l1.domain.result import Ok
from gr_l1.domain.solvers.exact_lp import solve_exact_l1_quotient_checked


def test_three_readings_stay_separate_and_h1_drop_does_not_repair() -> None:
    outcome = gluing_detection_report()
    assert isinstance(outcome, Ok)
    report = outcome.value
    assert report.coefficient_ring == "Q"
    assert report.weights == (1, 1, 1, 1, 1)
    assert all(weight > 0 for weight in report.weights)
    assert report.connecting_class_old_face_attachment == 1
    assert report.connecting_class == report.connecting_class_old_face_attachment
    assert report.closure_defect_old_face == 1
    assert report.filled_datum_closed is False
    assert report.l1_hollow == 1
    assert report.l1_filled_same_edges == 1
    assert report.l1_certified is True
    assert report.h1_hollow == 1
    assert report.h1_filled == 0
    assert report.h1_drop_leaves_repair_open is True
    assert report.authority_effect == "None"
    assert circulation(OLD_CLOSED_DATUM, FACE_K) == report.connecting_class_old_face_attachment


def test_attachment_exposes_a_defect_and_the_update_repairs_it() -> None:
    assert restrict_to_old(EXPOSED_EXTENSION) == OLD_CLOSED_DATUM
    assert restrict_to_old(REPAIRED_EXTENSION) == OLD_CLOSED_DATUM
    assert circulation(EXPOSED_EXTENSION, FACE_ATTACHED) == 1
    assert circulation(REPAIRED_EXTENSION, FACE_ATTACHED) == 0
    outcome = gluing_detection_report()
    assert isinstance(outcome, Ok)
    report = outcome.value
    assert report.old_readings_preserved is True
    assert report.repaired_old_readings == (1, 0, 0)
    assert report.closure_defect_exposed == 1
    assert report.closure_defect_repaired == 0
    assert report.l1_exposed == 1
    assert report.l1_repaired == 1


def test_restriction_kernel_is_the_information_loss() -> None:
    assert restrict_to_old(KERNEL_DATUM) == (0, 0, 0)
    assert KERNEL_DATUM != (0, 0, 0, 0, 0)
    forgotten = tuple(
        left + right for left, right in zip(EXPOSED_EXTENSION, KERNEL_DATUM, strict=True)
    )
    assert restrict_to_old(forgotten) == restrict_to_old(EXPOSED_EXTENSION)
    assert circulation(forgotten, FACE_ATTACHED) == 0
    assert circulation(EXPOSED_EXTENSION, FACE_ATTACHED) == 1
    outcome = gluing_detection_report()
    assert isinstance(outcome, Ok)
    report = outcome.value
    assert report.kernel_restricts_to_zero is True
    assert report.forgotten_pair_restricts_equally is True
    assert report.forgotten_defects == (Fraction(1), Fraction(0))


def test_solver_certificate_and_reused_controls() -> None:
    hollow = solve_exact_l1_quotient_checked(
        OLD_CLOSED_DATUM,
        coboundary_matrix(EDGES_K, VERTICES_K),
        weights=(1, 1, 1),
    )
    exposed = solve_exact_l1_quotient_checked(
        EXPOSED_EXTENSION,
        coboundary_matrix(EDGES_EXTENDED, VERTICES_EXTENDED),
        weights=(1, 1, 1, 1, 1),
    )
    assert isinstance(hollow, Ok)
    assert isinstance(exposed, Ok)
    assert hollow.value.is_certified is True
    assert hollow.value.duality_gap == 0
    assert hollow.value.primal_obj == 1
    assert exposed.value.primal_obj == 1
    assert hollow.value.primal_obj <= exposed.value.primal_obj
    triangle = triangle_attachment()
    loss = verify_restriction_contractivity_and_loss()
    assert triangle["dim_H1_before"] == 1
    assert triangle["dim_H1_after"] == 0
    assert triangle["phi_before"] == 1
    assert triangle["phi_after_face_attachment"] == 1
    assert loss["phi_before"] == 2
    assert loss["phi_after"] == 0
    assert loss["loss_cocycle_holds"] is True
    assert loss["restriction_contractivity"] is True
    manual = (Fraction(0), Fraction(0), Fraction(0))
    residual = tuple(
        Fraction(OLD_CLOSED_DATUM[row])
        - sum(
            Fraction(coboundary_matrix(EDGES_K, VERTICES_K)[row][col]) * manual[col]
            for col in range(3)
        )
        for row in range(3)
    )
    assert sum(abs(entry) for entry in residual) == 1
