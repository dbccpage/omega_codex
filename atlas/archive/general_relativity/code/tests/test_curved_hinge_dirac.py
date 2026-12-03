"""One curved hinge. The flat star is the control, not the witness."""

from __future__ import annotations

from fractions import Fraction

from gr_l1.domain.regge.curved_hinge_dirac import (
    QSqrt2,
    curved_hinge_dirac_report,
    doppler_spin_lift,
    metric_projection,
    spin_det,
)
from gr_l1.domain.result import Ok

IDENTITY = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))


def test_declared_lifts_project_onto_the_boost() -> None:
    expected = {
        Fraction(2): (Fraction(5, 4), Fraction(3, 4)),
        Fraction(4): (Fraction(17, 8), Fraction(15, 8)),
        Fraction(16): (Fraction(257, 32), Fraction(255, 32)),
    }
    for doppler, image in expected.items():
        lifted = doppler_spin_lift(doppler)
        assert isinstance(lifted, Ok)
        assert spin_det(lifted.value) == QSqrt2(Fraction(1), Fraction(0))
        projected = metric_projection(lifted.value)
        assert isinstance(projected, Ok)
        assert projected.value == image


def test_hinge_holonomy_and_joint_frame_change() -> None:
    outcome = curved_hinge_dirac_report()
    assert isinstance(outcome, Ok)
    report = outcome.value
    cosine = Fraction(257, 32)
    sine = Fraction(255, 32)
    assert report.boost_matrix == ((cosine, sine), (sine, cosine))
    assert cosine ** 2 - sine ** 2 == 1
    assert report.boost_matrix != IDENTITY
    assert report.is_flat_certified is False
    assert report.polynomial_flatness_residual == 0
    assert sorted(report.sector_dopplers) == [Fraction(2), Fraction(2), Fraction(4)]
    assert report.spin_matches_metric is True
    assert report.action_before == report.action_after_joint_change
    assert report.action_before != report.action_after_connection_only
    assert report.flat_control_is_flat is True
    assert report.flat_control_used_as_witness is False
    assert report.nondegenerate is True
    assert report.tfq_1137 == "OPEN"
    assert report.coefficient_field == "Q(sqrt(2))"
    assert report.authority_effect == "None"
