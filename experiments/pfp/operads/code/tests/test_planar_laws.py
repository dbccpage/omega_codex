"""Falsifying tests for planar operad unit laws, sequential/parallel associativity, and value evaluation."""

from __future__ import annotations

import pathlib
import sys
import unittest

_CODE_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(_CODE_ROOT))

from pfp_operads import (
    MAX_OP_COST,
    Colour,
    Leaf,
    Node,
    Ok,
    OpResolver,
    OperadOp,
    PolarizedOperad,
    Refusal,
    RefusalCode,
    ResidualEffect,
    checked_total_cost,
    compose_at,
    corolla,
    evaluate_tree,
    identity_op,
    normalise_tree,
    tree_digest,
    validate_tree,
)


def _require_ok(res):
    if not isinstance(res, Ok):
        raise AssertionError(f"Expected Ok, got Refusal({res.code.value}: {res.message})")
    return res.value


class TestPlanarOperadLaws(unittest.TestCase):
    def setUp(self) -> None:
        # Multi-arity non-associative/non-commutative concrete algebra over strings/ints
        # to catch any slot-order, reindexing, or evaluation bug!
        self.op_f = OperadOp(
            op_id="f_ternary",
            inputs=(Colour.CODE, Colour.AUDIT, Colour.STATE),
            output=Colour.RECEIPT,
            cost=3,
        )
        self.op_g = OperadOp(
            op_id="g_binary",
            inputs=(Colour.PAPER, Colour.PROOF),
            output=Colour.AUDIT,
            cost=2,
        )
        self.op_h = OperadOp(
            op_id="h_binary",
            inputs=(Colour.CONTRACT, Colour.DIAGRAM),
            output=Colour.PROOF,
            cost=5,
        )
        self.op_k = OperadOp(
            op_id="k_binary",
            inputs=(Colour.LEDGER, Colour.POST),
            output=Colour.STATE,
            cost=7,
        )
        self.op_null = OperadOp(
            op_id="null_code",
            inputs=(),
            output=Colour.CODE,
            cost=1,
        )
        self.op_repeat = OperadOp(
            op_id="pair_code",
            inputs=(Colour.CODE, Colour.CODE),
            output=Colour.AUDIT,
            cost=2,
        )
        self.executors = {
            "f_ternary": lambda args: f"F({args[0]}|{args[1]}|{args[2]})",
            "g_binary": lambda args: f"G({args[0]},{args[1]})",
            "h_binary": lambda args: f"H({args[0]};{args[1]})",
            "k_binary": lambda args: f"K({args[0]}/{args[1]})",
            "null_code": lambda args: "CONST_CODE",
            "pair_code": lambda args: (args[0], args[1]),
        }

    def test_left_and_right_unit_laws_on_trees_and_values(self) -> None:
        tf = corolla(self.op_f)
        # Left unit: id_Receipt o_0 f == f (after normalise) and identical evaluation
        left = _require_ok(compose_at(corolla(identity_op(Colour.RECEIPT)), 0, tf))
        self.assertEqual(_require_ok(normalise_tree(left)), tf)

        vals = ("c0", "a1", "s2")
        eval_f = _require_ok(evaluate_tree(tf, vals, self.executors))
        eval_left = _require_ok(evaluate_tree(left, vals, self.executors))
        self.assertEqual(eval_left.value, eval_f.value)
        self.assertEqual(eval_left.total_cost, eval_f.total_cost)

        # Right unit at every slot i in {0, 1, 2}
        for idx, col in enumerate(self.op_f.inputs):
            right = _require_ok(compose_at(tf, idx, corolla(identity_op(col))))
            self.assertEqual(_require_ok(normalise_tree(right)), tf)
            eval_right = _require_ok(evaluate_tree(right, vals, self.executors))
            self.assertEqual(eval_right.value, eval_f.value)
            self.assertEqual(eval_right.total_cost, eval_f.total_cost)

    def test_sequential_associativity_on_trees_and_values(self) -> None:
        # (f o_1 g) o_{1+1} h == f o_1 (g o_1 h)
        tf = corolla(self.op_f)
        tg = corolla(self.op_g)
        th = corolla(self.op_h)

        lhs_mid = _require_ok(compose_at(tf, 1, tg))
        lhs = _require_ok(compose_at(lhs_mid, 1 + 1, th))

        rhs_mid = _require_ok(compose_at(tg, 1, th))
        rhs = _require_ok(compose_at(tf, 1, rhs_mid))

        self.assertEqual(lhs, rhs)
        self.assertEqual(tree_digest(lhs), tree_digest(rhs))
        self.assertEqual(
            lhs.leaf_colours,
            (Colour.CODE, Colour.PAPER, Colour.CONTRACT, Colour.DIAGRAM, Colour.STATE),
        )

        vals = ("c0", "p1", "ct2", "d3", "s4")
        ev_l = _require_ok(evaluate_tree(lhs, vals, self.executors))
        ev_r = _require_ok(evaluate_tree(rhs, vals, self.executors))
        self.assertEqual(ev_l.value, "F(c0|G(p1,H(ct2;d3))|s4)")
        self.assertEqual(ev_l.value, ev_r.value)
        self.assertEqual(ev_l.total_cost, 3 + 2 + 5)
        self.assertEqual(ev_l.total_cost, ev_r.total_cost)

    def test_parallel_associativity_including_nullary_reindexing(self) -> None:
        tf = corolla(self.op_f)
        tg = corolla(self.op_g)
        tk = corolla(self.op_k)

        # Case 1: binary g (|g| = 2) at i=1, binary k at j=2 => j + |g| - 1 = 3
        lhs = _require_ok(compose_at(_require_ok(compose_at(tf, 2, tk)), 1, tg))
        rhs = _require_ok(compose_at(_require_ok(compose_at(tf, 1, tg)), 2 + tg.arity - 1, tk))
        self.assertEqual(lhs, rhs)
        self.assertEqual(tree_digest(lhs), tree_digest(rhs))

        vals = ("c0", "p1", "pr2", "l3", "po4")
        ev_l = _require_ok(evaluate_tree(lhs, vals, self.executors))
        ev_r = _require_ok(evaluate_tree(rhs, vals, self.executors))
        self.assertEqual(ev_l.value, "F(c0|G(p1,pr2)|K(l3/po4))")
        self.assertEqual(ev_l.value, ev_r.value)
        self.assertEqual(ev_l.total_cost, 3 + 2 + 7)

        # Case 2: nullary g (|g| = 0) at i=0, binary k at j=2 => j + 0 - 1 = 1
        tnull = corolla(self.op_null)
        lhs_null = _require_ok(compose_at(_require_ok(compose_at(tf, 2, tk)), 0, tnull))
        rhs_null = _require_ok(compose_at(_require_ok(compose_at(tf, 0, tnull)), 2 + 0 - 1, tk))
        self.assertEqual(lhs_null, rhs_null)
        self.assertEqual(lhs_null.leaf_colours, (Colour.AUDIT, Colour.LEDGER, Colour.POST))
        ev_nl = _require_ok(evaluate_tree(lhs_null, ("a0", "l1", "po2"), self.executors))
        ev_nr = _require_ok(evaluate_tree(rhs_null, ("a0", "l1", "po2"), self.executors))
        self.assertEqual(ev_nl.value, "F(CONST_CODE|a0|K(l1/po2))")
        self.assertEqual(ev_nl.value, ev_nr.value)

    def test_legacy_defect_fixes_spoofed_identity_tuples_repeated_colours_exceptions(self) -> None:
        # Defect 3: op named 'id_Code' without is_identity=True must NOT be treated as identity
        spoofed = OperadOp(
            op_id="id_Code",
            inputs=(Colour.CODE,),
            output=Colour.CODE,
            is_identity=False,
            cost=4,
        )
        t_spoof = corolla(spoofed)
        self.assertEqual(_require_ok(normalise_tree(t_spoof)), t_spoof)
        ev_spoof = _require_ok(evaluate_tree(t_spoof, ("x",), {"id_Code": lambda a: f"MUT:{a[0]}"}))
        self.assertEqual(ev_spoof.value, "MUT:x")
        self.assertEqual(ev_spoof.total_cost, 4)

        # Defect 5 & 7: repeated colours consume distinct positional values, and 1-tuples stay atomic
        t_rep = corolla(self.op_repeat)
        ev_rep = _require_ok(evaluate_tree(t_rep, (("only_one",), "second"), self.executors))
        self.assertEqual(ev_rep.value, (("only_one",), "second"))

        # Defect 4: distinct tree shapes have distinct content-addressed digests
        op_u = OperadOp(op_id="u", inputs=(Colour.CODE,), output=Colour.CODE)
        t_left_slot = _require_ok(compose_at(t_rep, 0, corolla(op_u)))
        t_right_slot = _require_ok(compose_at(t_rep, 1, corolla(op_u)))
        self.assertNotEqual(tree_digest(t_left_slot), tree_digest(t_right_slot))

        # Defect 1: executor exception converts into typed EXECUTOR_FAILED refusal
        def _boom(_args):
            raise ZeroDivisionError("boom")

        boom_res = evaluate_tree(corolla(op_u), ("v",), {"u": _boom})
        self.assertIsInstance(boom_res, Refusal)
        self.assertEqual(boom_res.code, RefusalCode.EXECUTOR_FAILED)

    def test_hostile_refusals_arity_colour_bounds_invalid_identity(self) -> None:
        tf = corolla(self.op_f)
        tg = corolla(self.op_g)

        # Arity mismatch on manually built Node
        bad_arity = Node(op=self.op_f, children=(Leaf(Colour.CODE), Leaf(Colour.AUDIT)))
        r_arity = validate_tree(bad_arity)
        self.assertIsInstance(r_arity, Refusal)
        self.assertEqual(r_arity.code, RefusalCode.ARITY_MISMATCH)

        # Colour mismatch on graft (g outputs Audit, slot 0 expects Code)
        r_col = compose_at(tf, 0, tg)
        self.assertIsInstance(r_col, Refusal)
        self.assertEqual(r_col.code, RefusalCode.COLOUR_MISMATCH)

        # Out-of-bounds graft index (negative and >= arity, and bool rejected as non-int)
        for bad_idx in (-1, 3, 99, True):
            r_oob = compose_at(tf, bad_idx, tg)
            self.assertIsInstance(r_oob, Refusal)
            self.assertEqual(r_oob.code, RefusalCode.SLOT_OUT_OF_RANGE)

        # Invalid identity signature rejected by OperadOp constructor
        with self.assertRaises(ValueError):
            OperadOp(
                op_id="bad_id",
                inputs=(Colour.CODE,),
                output=Colour.AUDIT,
                is_identity=True,
                cost=0,
            )

        # Non-neutral residual on is_identity=True rejected at construction and tree validation
        with self.assertRaises(ValueError):
            OperadOp(
                op_id="bad_id_dilative",
                inputs=(Colour.CODE,),
                output=Colour.CODE,
                residual_effect=ResidualEffect.DILATIVE,
                is_identity=True,
                cost=0,
            )

        forged_id = object.__new__(OperadOp)
        object.__setattr__(forged_id, "op_id", "forged_id")
        object.__setattr__(forged_id, "inputs", (Colour.CODE,))
        object.__setattr__(forged_id, "output", Colour.CODE)
        object.__setattr__(forged_id, "polarity", identity_op(Colour.CODE).polarity)
        object.__setattr__(forged_id, "residual_effect", ResidualEffect.DILATIVE)
        object.__setattr__(forged_id, "capability_slice", "TECHNE")
        object.__setattr__(forged_id, "terms", identity_op(Colour.CODE).terms)
        object.__setattr__(forged_id, "is_identity", True)
        object.__setattr__(forged_id, "cost", 0)
        forged_tree = corolla(forged_id)
        for check_res in (validate_tree(forged_tree), normalise_tree(forged_tree)):
            self.assertIsInstance(check_res, Refusal)
            assert isinstance(check_res, Refusal)
            self.assertEqual(check_res.code, RefusalCode.INVALID_IDENTITY)

        # Out-of-domain cost > MAX_OP_COST refused
        with self.assertRaises(ValueError):
            OperadOp(
                op_id="too_expensive",
                inputs=(Colour.CODE,),
                output=Colour.AUDIT,
                cost=MAX_OP_COST + 1,
            )

    def test_aggregate_cost_overflow_refused_before_execution_and_resolution(self) -> None:
        op_f = OperadOp(op_id="f_max", inputs=(Colour.STATE,), output=Colour.CODE, cost=MAX_OP_COST)
        op_g = OperadOp(op_id="g_one", inputs=(Colour.CODE,), output=Colour.PROOF, cost=1)
        tree = _require_ok(compose_at(corolla(op_g), 0, corolla(op_f)))

        cost_res = checked_total_cost(tree)
        self.assertIsInstance(cost_res, Refusal)
        assert isinstance(cost_res, Refusal)
        self.assertEqual(cost_res.code, RefusalCode.INVALID_RATIONAL)
        with self.assertRaises(OverflowError):
            _ = tree.total_cost

        calls = [0]

        def _exec(args):
            calls[0] += 1
            return args[0]

        eval_res = evaluate_tree(tree, ("s",), {"f_max": _exec, "g_one": _exec})
        self.assertIsInstance(eval_res, Refusal)
        assert isinstance(eval_res, Refusal)
        self.assertEqual(eval_res.code, RefusalCode.INVALID_RATIONAL)
        self.assertEqual(calls[0], 0)

        resolved = OpResolver(PolarizedOperad(constructive_ops=(op_f, op_g))).resolve(
            [Colour.STATE], Colour.PROOF
        )
        self.assertIsInstance(resolved, Refusal)
        assert isinstance(resolved, Refusal)
        self.assertEqual(resolved.code, RefusalCode.INVALID_RATIONAL)


if __name__ == "__main__":
    unittest.main()
