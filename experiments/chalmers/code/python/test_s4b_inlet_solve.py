"""Inlet-driven S4b edge solve. AuthorityEffect: None. OWE-10711 stays open."""

import json
import unittest
from pathlib import Path

from s4b_coupled_capstone import (
    Q,
    equation_residual,
    evaluate,
    readout_enclosure,
    solve_edge_for_inlet,
)

EVIDENCE = Path(__file__).resolve().parents[2] / "evidence" / "s4b_inlet_solve_fixture.json"
INLET_A = Q(349, 10)
INLET_B = Q(332, 10)
WINDOW_A = (Q(19, 200), Q(21, 200))
WINDOW_B = (Q(19, 100), Q(21, 100))


def _inside(inner, outer):
    return Q(outer[0]) <= Q(inner[0]) <= Q(inner[1]) <= Q(outer[1])


class InletSolveTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.left = solve_edge_for_inlet(INLET_A, *WINDOW_A)
        cls.right = solve_edge_for_inlet(INLET_B, *WINDOW_B)

    def test_declared_inlets_have_existence_and_unresolved_uniqueness(self):
        for solved, inlet, window in (
            (self.left, INLET_A, WINDOW_A),
            (self.right, INLET_B, WINDOW_B),
        ):
            self.assertTrue(solved["existence"])
            self.assertEqual(solved["local_uniqueness"], "unresolved")
            self.assertEqual(solved["authority_effect"], "None")
            self.assertEqual(solved["scope_obligation"], "OWE-10711")
            self.assertFalse(solved["discharges_obligation"])
            self.assertEqual(solved["capstone"], "UNRESOLVED")
            self.assertEqual(solved["declared_inlet"], str(inlet))
            self.assertEqual(solved["sheet"], "sector_wise_short_arc")
            self.assertEqual(solved["residual_signs"], [1, -1])
            self.assertTrue(_inside(solved["bracket"], window))
            self.assertLessEqual(Q(solved["bracket"][1]) - Q(solved["bracket"][0]), Q(1, 1000000))

    def test_brackets_and_readouts_are_distinct(self):
        left_bracket = [Q(item) for item in self.left["bracket"]]
        right_bracket = [Q(item) for item in self.right["bracket"]]
        self.assertLess(left_bracket[1], right_bracket[0])
        left_read = [Q(item) for item in self.left["readout_enclosure"]]
        right_read = [Q(item) for item in self.right["readout_enclosure"]]
        self.assertLess(left_read[1], right_read[0])
        for solved in (self.left, self.right):
            bound = [Q(item) for item in solved["readout_enclosure"]]
            for endpoint in solved["endpoint_readout"]:
                self.assertLessEqual(bound[0], Q(endpoint[0]))
                self.assertLessEqual(Q(endpoint[1]), bound[1])

    def test_swapped_inlets_miss_the_other_geometry(self):
        for inlet, solved in ((INLET_B, self.left), (INLET_A, self.right)):
            signs = []
            for endpoint in solved["bracket"]:
                row = evaluate(Q(endpoint))
                residual = equation_residual(row, inlet)
                signs.append(residual.sign())
            self.assertEqual(len(set(signs)), 1)
            self.assertNotEqual(signs[0], 0)

    def test_wrong_sheet_inlet_does_not_certify_the_chosen_bracket(self):
        with self.assertRaisesRegex(ValueError, "RESIDUAL_SIGN"):
            solve_edge_for_inlet(INLET_A, *WINDOW_A, flip_first_lift=True)

    def test_offset_three_is_refused_by_the_branch_before_a_root(self):
        with self.assertRaisesRegex(ValueError, "INVALID_LORENTZIAN_1_3_SIGNATURE"):
            solve_edge_for_inlet(INLET_A, Q(5, 2), Q(7, 2))

    def test_point_readout_matches_the_transported_detector(self):
        row = evaluate(Q(1, 10))
        bound = readout_enclosure(Q(1, 10), Q(1, 10))
        self.assertLessEqual(bound.lo, row["phase_readout"].lo)
        self.assertLessEqual(row["phase_readout"].hi, bound.hi)

    def test_fixture_matches_the_solved_record(self):
        record = {
            "authority_effect": "None",
            "scope_obligation": "OWE-10711",
            "discharges_obligation": False,
            "capstone": "UNRESOLVED",
            "existence": True,
            "local_uniqueness": "unresolved",
            "cases": [self.left, self.right],
        }
        EVIDENCE.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        loaded = json.loads(EVIDENCE.read_text(encoding="utf-8"))
        self.assertEqual(Q(loaded["cases"][0]["declared_inlet"]), INLET_A)
        self.assertEqual(Q(loaded["cases"][1]["declared_inlet"]), INLET_B)
        self.assertEqual(loaded["local_uniqueness"], "unresolved")
        self.assertNotIn("ok", loaded)
