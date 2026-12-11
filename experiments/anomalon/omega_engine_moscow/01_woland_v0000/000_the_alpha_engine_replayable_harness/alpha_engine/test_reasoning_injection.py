"""The injection standard for the reasoning upgrade: each contract is proved by
seeding the defect it exists to catch, observing a failure that names it, and
recovering when the defect is reversed."""

from __future__ import annotations

import unittest

from alpha_engine.branch import Authorization, BranchRecord, ExploreAll, explore
from alpha_engine.candidates import Bounds
from alpha_engine.dcnf import DCNFViolation, census_ok, check_kind_and_grade
from alpha_engine.engine import Node, genesis_l_node
from alpha_engine.grades import Grade
from alpha_engine.lift import (
    Cell,
    Complex,
    LiftRefusal,
    certify_lift,
    filled_triangle,
    hollow_triangle,
    lift,
    triangle_cycle,
)


class _Fabricating:
    policy_id = "fabricating_probe"

    def select(self, node: Node) -> tuple[Authorization, ...]:
        return (Authorization(len(node.children) + 99, "fabricated"),)


class _ForcedWording:
    policy_id = "forced_probe"

    def select(self, node: Node) -> tuple[Authorization, ...]:
        return (Authorization(0, "this branch is forced"),)


class _ScopedWording:
    policy_id = "scoped_probe"

    def select(self, node: Node) -> tuple[Authorization, ...]:
        return (Authorization(0, "minimal within the declared grammar"),)


class TestReasoningInjection(unittest.TestCase):
    def setUp(self) -> None:
        self.bounds = Bounds(max_arity=2)

    def test_injection_A2_fabricated_branch_names_tie_set_and_recovers(self) -> None:
        with self.assertRaises(DCNFViolation) as ctx:
            explore(genesis_l_node(), _Fabricating(), "mu1", self.bounds)
        self.assertIn("A2", str(ctx.exception))
        self.assertIn("retained tie set", str(ctx.exception))
        recovered = explore(genesis_l_node(), ExploreAll(), "mu1", self.bounds)
        self.assertEqual(set(recovered.record.selected), set(recovered.record.tie_set))

    def test_injection_A3_forced_wording_names_guarded_word_and_recovers(self) -> None:
        with self.assertRaises(DCNFViolation) as ctx:
            explore(genesis_l_node(), _ForcedWording(), "mu1", self.bounds)
        self.assertIn("A3", str(ctx.exception))
        self.assertIn("forced", str(ctx.exception))
        # a guarded word WITH a declared scope is allowed
        rec = BranchRecord(
            "n",
            ("k",),
            ("k",),
            "p",
            "minimal within the declared grammar",
            (),
            scope="declared grammar",
        )
        check_kind_and_grade(rec.kind, rec.grade, rec.justification, rec.scope)

    def test_injection_A3_grade_inflation_names_representation_and_recovers(self) -> None:
        inflated = BranchRecord("n", ("k",), ("k",), "p", "chosen", (), grade=Grade.DERIVATION)
        with self.assertRaises(DCNFViolation) as ctx:
            check_kind_and_grade(
                inflated.kind, inflated.grade, inflated.justification, inflated.scope
            )
        self.assertIn("A3", str(ctx.exception))
        self.assertIn("REPRESENTATION", str(ctx.exception))
        honest = BranchRecord("n", ("k",), ("k",), "p", "chosen", ())
        check_kind_and_grade(honest.kind, honest.grade, honest.justification, honest.scope)

    def test_injection_bad_kind_is_refused(self) -> None:
        with self.assertRaises(DCNFViolation) as ctx:
            check_kind_and_grade("derived", Grade.REPRESENTATION, "x", "")
        self.assertIn("kind", str(ctx.exception))

    def test_injection_A5_silent_prune_names_census_and_recovers(self) -> None:
        with self.assertRaises(DCNFViolation) as ctx:
            census_ok(explored=1, pruned=0, open_=0, tie_size=3)
        self.assertIn("A5", str(ctx.exception))
        self.assertIn("dropped silently", str(ctx.exception))
        census_ok(explored=1, pruned=1, open_=1, tie_size=3)

    def test_injection_B1_fire_on_exact_names_B1_and_recovers(self) -> None:
        with self.assertRaises(LiftRefusal) as ctx:
            lift(filled_triangle(), triangle_cycle(), 1, "abc2", "p", "j")
        self.assertIn("B1", str(ctx.exception))
        recovered = lift(hollow_triangle(), triangle_cycle(), 1, "abc", "p", "j")
        self.assertTrue(recovered.record.d2_zero_preserved)

    def test_injection_B2_bad_cap_names_B2_and_recovers(self) -> None:
        hollow, omega = hollow_triangle(), triangle_cycle()
        bad = Complex(hollow.cells + (Cell("abc", 2, frozenset({"ab", "bc"})),))
        ok, reason = certify_lift(hollow, bad, omega, 1, "abc")
        self.assertFalse(ok)
        self.assertIn("B2", reason)
        good = lift(hollow, omega, 1, "abc", "p", "j").after
        self.assertTrue(certify_lift(hollow, good, omega, 1, "abc")[0])

    def test_injection_B3_noncycle_boundary_names_B3(self) -> None:
        from alpha_engine.lift import AdmitCell, attach

        with self.assertRaises(LiftRefusal) as ctx:
            attach(hollow_triangle(), AdmitCell("bad", 2, frozenset({"ab"})))
        self.assertIn("B3", str(ctx.exception))

    def test_injection_B5_tampered_prior_cell_names_B5_and_recovers(self) -> None:
        hollow, omega = hollow_triangle(), triangle_cycle()
        good = lift(hollow, omega, 1, "abc", "p", "j").after
        tampered = Complex((Cell("a", 0, frozenset({"b"})),) + good.cells[1:])
        ok, reason = certify_lift(hollow, tampered, omega, 1, "abc")
        self.assertFalse(ok)
        self.assertIn("B5", reason)
        self.assertTrue(certify_lift(hollow, good, omega, 1, "abc")[0])


if __name__ == "__main__":
    unittest.main()
