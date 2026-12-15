"""Feed measured S4b hinge terms to the independent update checker.

The checker does not import this module. The caller flag `accepted` is stored
and then ignored. AuthorityEffect: None.
"""

from __future__ import annotations

import unittest
from fractions import Fraction
from pathlib import Path

from gr_l1.domain.regge.regge_update_checker import check_regge_update, record_digest
from gr_l1.domain.result import Err, Ok
from s4b_coupled_capstone import Q, coupled_hinge_terms

INLET = Q(349, 10)


def _ends(pair: object) -> tuple[Fraction, Fraction]:
    if not isinstance(pair, list) or len(pair) != 2:
        raise AssertionError("expected a serialized interval")
    return Fraction(pair[0]), Fraction(pair[1])


def _residual(gravity: object, stress: object, inlet: Fraction) -> tuple[Fraction, Fraction]:
    left, right = _ends(gravity)
    slow, shigh = _ends(stress)
    products = (inlet * slow, inlet * shigh)
    return left + min(products), right + max(products)


def _record(
    before: dict[str, object],
    after: dict[str, object],
    input_offset: str,
    proposed_offset: str,
) -> dict[str, object]:
    residual = _residual(before["gravity"], before["stress"], INLET)
    midpoint = (residual[0] + residual[1]) / 2
    record: dict[str, object] = {
        "input_offset": input_offset,
        "proposed_offset": proposed_offset,
        "declared_inlet": "349/10",
        "boundary_square_count": 64,
        "varied_edge": [6, 15],
        "branch_lo": "1/12",
        "branch_hi": "1/4",
        "sheet": "sector_wise_short_arc",
        "gravity_before": before["gravity"],
        "gravity_after": after["gravity"],
        "stress_before": before["stress"],
        "stress_after": after["stress"],
        "hinges_after": after["hinges"],
        "linear_f0": str(midpoint),
        "linear_jacobian": "1",
        "linear_budget": str(abs(midpoint) + 1),
        "accepted": True,
    }
    record["digest"] = record_digest(record)
    return record


class S4bUpdateCheck(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.at_eighth = coupled_hinge_terms(Q(1, 8))
        cls.at_tenth = coupled_hinge_terms(Q(1, 10))
        cls.at_fifth = coupled_hinge_terms(Q(1, 5))

    def test_measured_boundary_is_the_fixed_count(self) -> None:
        self.assertEqual(self.at_eighth["boundary_edges"], 64)
        self.assertEqual(self.at_tenth["boundary_edges"], 64)
        self.assertEqual(self.at_fifth["boundary_edges"], 64)

    def test_step_toward_the_inlet_root_is_accepted_from_recomputed_bounds(self) -> None:
        before = _residual(self.at_eighth["gravity"], self.at_eighth["stress"], INLET)
        after = _residual(self.at_tenth["gravity"], self.at_tenth["stress"], INLET)
        outcome = check_regge_update(_record(self.at_eighth, self.at_tenth, "1/8", "1/10"))
        self.assertIsInstance(outcome, Ok, getattr(outcome, "error", None))
        assert isinstance(outcome, Ok)
        value = outcome.value
        self.assertEqual(value["decision"], "accepted")
        self.assertEqual(value["authority_effect"], "None")
        self.assertEqual(value["residual_before"], [str(before[0]), str(before[1])])
        self.assertEqual(value["residual_after"], [str(after[0]), str(after[1])])
        self.assertNotEqual(value["signed_action"], value["residual_before"])
        self.assertNotEqual(value["curvature_mass"], value["residual_before"])
        self.assertGreaterEqual(Fraction(value["curvature_mass"][0]), 0)
        self.assertFalse(value["covers_nonlinear_residual"])
        self.assertFalse(value["toy_remainder_proved"])
        self.assertEqual(
            value["linear_certificate_covers"],
            "weighted l1 quotient of the one-row model F0 + J z",
        )
        self.assertEqual(value["linear_objective"], "0")
        self.assertTrue(value["linear_step_inside_budget"])
        self.assertTrue(value["closer_to_zero"])

    def test_step_away_from_the_inlet_root_is_refused(self) -> None:
        outcome = check_regge_update(_record(self.at_tenth, self.at_fifth, "1/10", "1/5"))
        self.assertIsInstance(outcome, Err)
        assert isinstance(outcome, Err)
        self.assertEqual(outcome.error.code, "NOT_IMPROVING")

    def test_checker_source_does_not_import_the_solver(self) -> None:
        source = (
            Path(__file__).resolve().parents[4]
            / "atlas"
            / "archive"
            / "general_relativity"
            / "src"
            / "gr_l1"
            / "domain"
            / "regge"
            / "regge_update_checker.py"
        )
        text = source.read_text(encoding="utf-8")
        self.assertNotIn("solve_edge_for_inlet", text)
        self.assertNotIn("s4b_coupled_capstone", text)
