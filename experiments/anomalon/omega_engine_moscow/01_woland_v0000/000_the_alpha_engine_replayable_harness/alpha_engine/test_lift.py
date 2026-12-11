"""Driver B — the Lift Driver: contracts B1–B5 on the canonical obstruction."""

from __future__ import annotations

import unittest

from alpha_engine.dcnf import check_kind_and_grade
from alpha_engine.grades import Grade
from alpha_engine.lift import (
    AdmitCell,
    LiftRefusal,
    attach,
    d2_zero,
    filled_triangle,
    hollow_triangle,
    in_span,
    is_boundary,
    is_cycle,
    lift,
    replay_lift,
    triangle_cycle,
    witness_obstruction,
)


class TestLiftDriver(unittest.TestCase):
    def test_hollow_triangle_cycle_is_a_witnessed_obstruction(self) -> None:
        cx, omega = hollow_triangle(), triangle_cycle()
        self.assertTrue(is_cycle(cx, omega))
        self.assertFalse(is_boundary(cx, omega, 1))
        self.assertIsNotNone(witness_obstruction(cx, omega, 1))

    def test_lift_caps_the_obstruction_and_certifies(self) -> None:
        cx, omega = hollow_triangle(), triangle_cycle()
        res = lift(cx, omega, 1, "abc", "p", "cap the cycle")
        self.assertEqual(res.after.cell("abc").boundary, omega)  # B2: ∂c = ω
        self.assertTrue(is_boundary(res.after, omega, 1))  # B2: [ω] = 0
        self.assertTrue(d2_zero(res.after))  # B3
        self.assertEqual(res.after.cells[: len(cx.cells)], cx.cells)  # B5
        self.assertEqual(replay_lift(cx, [res.event]), res.after)  # B4
        self.assertEqual(res.record.kind, "constructed")
        self.assertEqual(res.record.grade, Grade.REPRESENTATION)
        check_kind_and_grade(
            res.record.kind, res.record.grade, res.record.justification, res.record.scope
        )

    def test_lift_does_not_fire_on_an_exact_cycle(self) -> None:
        with self.assertRaises(LiftRefusal) as ctx:
            lift(filled_triangle(), triangle_cycle(), 1, "abc2", "p", "j")
        self.assertIn("B1", str(ctx.exception))

    def test_lift_does_not_fire_on_a_non_cycle(self) -> None:
        with self.assertRaises(LiftRefusal) as ctx:
            lift(hollow_triangle(), frozenset({"ab"}), 1, "x", "p", "j")
        self.assertIn("B1", str(ctx.exception))

    def test_attach_refuses_a_boundary_that_is_not_a_cycle(self) -> None:
        with self.assertRaises(LiftRefusal) as ctx:
            attach(hollow_triangle(), AdmitCell("bad", 2, frozenset({"ab"})))
        self.assertIn("B3", str(ctx.exception))

    def test_gf2_span_membership(self) -> None:
        a, b = frozenset({"x", "y"}), frozenset({"y", "z"})
        self.assertTrue(in_span([a, b], frozenset({"x", "z"})))
        self.assertFalse(in_span([a, b], frozenset({"x"})))
        self.assertTrue(in_span([], frozenset()))


if __name__ == "__main__":
    unittest.main()
