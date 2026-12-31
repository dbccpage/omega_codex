"""Executable checks for the S4b Lorentzian branch certificate.

AuthorityEffect: None. The certificate does not discharge OWE-10710.
"""

from __future__ import annotations

import importlib.util
import sys
from fractions import Fraction
from pathlib import Path

from gr_l1.domain.regge.s4b_branch_certificate import (
    _excludes,
    _spin_product,
    cells,
    certify_s4b_branch,
    edge_table,
    rational_return_controls,
    refuse_offset,
    strict_sign,
    vanishes_on_closed_interval,
)

REPO = Path(__file__).resolve().parents[5]
LEAN_SPIN = REPO / "atlas" / "ANA-669-CHALMERS" / "lean4" / "JointLorentzianCausalSpinor.lean"
PILOT = REPO / "atlas" / "ANA-669-CHALMERS" / "code" / "python" / "s4b_coupled_capstone.py"
WIDE = (Fraction(1, 12), Fraction(1, 4))
NARROW = (
    (Fraction(1, 12), Fraction(1, 8)),
    (Fraction(1, 6), Fraction(1, 4)),
)
DESIGNED_REFUSALS = {
    "SHEET_NOT_SEPARATED",
    "ANGLE_BRANCH",
    "HINGE_BRANCH_CUT",
    "DEGENERATE_GRAM_MINOR",
}


def _pilot():
    spec = importlib.util.spec_from_file_location("s4b_coupled_capstone_pilot", PILOT)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {PILOT}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def _closed_certificates() -> list[dict[str, object]]:
    wide = certify_s4b_branch(*WIDE)
    if wide.is_ok():
        return [wide.value]
    assert wide.is_err() and wide.is_refusal()
    assert wide.error.code in DESIGNED_REFUSALS, wide.error.code
    closed = []
    for interval in NARROW:
        got = certify_s4b_branch(*interval)
        assert got.is_ok(), got.error.code if got.is_err() else got
        assert Fraction(interval[0]) <= Fraction(1, 10) <= Fraction(interval[1]) or (
            Fraction(interval[0]) <= Fraction(1, 5) <= Fraction(interval[1])
        )
        closed.append(got.value)
    return closed


def test_sturm_detects_roots_and_squares() -> None:
    quadratic = (Fraction(6), Fraction(-5), Fraction(1))
    assert vanishes_on_closed_interval(quadratic, Fraction(1), Fraction(4))
    assert not vanishes_on_closed_interval(quadratic, Fraction(0), Fraction(1))
    no_root = (Fraction(1), Fraction(0), Fraction(1))
    assert not vanishes_on_closed_interval(no_root, Fraction(-2), Fraction(2))
    square = (Fraction(1), Fraction(-2), Fraction(1))
    assert vanishes_on_closed_interval(square, Fraction(0), Fraction(2))
    assert strict_sign(no_root, Fraction(-1), Fraction(1)) == 1
    assert strict_sign((Fraction(-1), Fraction(1)), Fraction(0), Fraction(2)) == 0
    assert strict_sign((Fraction(-3), Fraction(1)), Fraction(0), Fraction(2)) == -1


def test_incidence_matches_the_chalmers_pilot() -> None:
    pilot = _pilot()
    assert cells() == tuple(pilot.cells())
    assert edge_table(Fraction(0)) == pilot.edge_table(Fraction(0))
    assert edge_table(Fraction(1, 10)) == pilot.edge_table(Fraction(1, 10))
    assert pilot.EDGE == (6, 15)
    assert pilot.HINGE == (6, 7, 15)


def test_flat_step_lift_source_is_plus_one() -> None:
    text = LEAN_SPIN.read_text(encoding="utf-8")
    assert "| .flat => (1, 0)" in text


def test_flat_limit_enclosure_contains_minus_one_and_excludes_plus_one() -> None:
    spin = _spin_product(Fraction(0), Fraction(0), flip_first=False)
    assert spin.re_lo <= -1 <= spin.re_hi
    assert spin.im_lo <= 0 <= spin.im_hi
    assert _excludes(spin, Fraction(1), Fraction(0))
    vector = spin.mul(spin)
    assert vector.re_lo <= 1 <= vector.re_hi
    assert vector.im_lo <= 0 <= vector.im_hi


def test_rational_return_distinguishes_reversal_and_frame_covariance() -> None:
    controls = rational_return_controls()
    assert controls.is_ok()
    value = controls.value
    assert value["rational_return_distinguishes_reversal"] is True
    assert value["identity_does_not_distinguish_reversal"] is True
    assert value["half_turn_does_not_distinguish_reversal"] is True
    assert value["conjugated_return_distinguishes_reversal"] is True
    assert value["frame_covariance"] is True
    assert value["authority_effect"] == "None"


def test_offset_three_is_refused_and_a_pilot_offset_builds() -> None:
    refused = refuse_offset(Fraction(3))
    assert refused.is_ok()
    assert refused.value["refused"] is True
    assert refused.value["authority_effect"] == "None"
    built = refuse_offset(Fraction(1, 10))
    assert built.is_err() and built.is_refusal()
    assert built.error.code == "OFFSET_NOT_REFUSED"


def test_fixture_subintervals_distinguish_vector_reversal() -> None:
    for interval in NARROW:
        got = certify_s4b_branch(*interval)
        assert got.is_ok(), got.error.code if got.is_err() else got
        assert got.value["vector_return_excludes_I"] is True
        assert got.value["vector_return_excludes_minus_I"] is True
        assert got.value["s4b_reversal_distinguished"] is True


def test_flipped_bond_contains_the_pilot_sign_flip() -> None:
    pilot = _pilot()
    row = pilot.evaluate(pilot.Q(1, 10), flip_first_lift=True)
    readout = row["phase_readout"]
    certified = certify_s4b_branch(*WIDE)
    assert certified.is_ok(), certified.error.code if certified.is_err() else certified
    flipped = tuple(Fraction(item) for item in certified.value["flipped_bond_enclosure"])
    wrong = tuple(Fraction(item) for item in certified.value["wrong_sheet_enclosure"])
    assert flipped[0] <= readout.lo <= readout.hi <= flipped[1]
    assert wrong[0] <= readout.lo <= readout.hi <= wrong[1]


def test_branch_certificate_separates_the_short_arc_sheet() -> None:
    certificates = _closed_certificates()
    assert certificates
    for cert in certificates:
        assert cert["authority_effect"] == "None"
        assert cert["scope_obligation"] == "OWE-10710"
        assert cert["discharges_obligation"] is False
        assert cert["sample_inertia"] == [1, 3, 0]
        assert cert["cells"] == 24
        assert cert["boundary_edges"] == 64
        assert cert["interior_edge"] == [6, 15]
        assert cert["leading_minors_constant_sign"] is True
        assert cert["gram_library_bound"] is True
        assert cert["projected_cosine_identity"] is True
        assert cert["flat_limit"]["sector_wise_flat_spin"] == "-1"
        assert cert["flat_limit"]["earlier_stepLift_flat"] == "+1"
        assert cert["flat_limit"]["same_flat_reference"] is False
        assert cert["detector"] == "2 + 2 Re(z)"
        assert cert["wrong_sheet_detector"] == "2 - 2 Re(z)"
        chosen = tuple(Fraction(item) for item in cert["detector_enclosure"])
        wrong = tuple(Fraction(item) for item in cert["wrong_sheet_enclosure"])
        flipped = tuple(Fraction(item) for item in cert["flipped_bond_enclosure"])
        assert chosen[1] < wrong[0] or wrong[1] < chosen[0]
        assert chosen[1] < flipped[0] or flipped[1] < chosen[0]
        assert not (wrong[1] < flipped[0] or flipped[1] < wrong[0])
        assert cert["rational_return_controls"]["rational_return_distinguishes_reversal"] is True
        assert isinstance(cert["s4b_reversal_distinguished"], bool)
        assert cert["comparison_class"].startswith("One 24-cell lapse-2 family")
