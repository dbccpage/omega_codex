"""Falsifying tests for PolarizedOperad, OpResolver, AgentSlice confinement, and SomaticWeight."""

from __future__ import annotations

from fractions import Fraction
import pathlib
import sys
import unittest

_CODE_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(_CODE_ROOT))

from pfp_operads import (
    AgentSlice,
    AntiOpGuard,
    Colour,
    GraftSite,
    Leaf,
    Node,
    Ok,
    OpResolver,
    OperadOp,
    Polarity,
    PolarizedOperad,
    Refusal,
    RefusalCode,
    SomaticWeight,
    SwarmWing,
    corolla,
    normalise_tree,
    verify_tree_confinement,
)
from pfp_operads.cli import build_default_parity_operad


class TestPolarizedResolverAndSlices(unittest.TestCase):
    def setUp(self) -> None:
        self.operad = build_default_parity_operad()
        self.resolver = OpResolver(self.operad)

    def test_identity_resolution_fixes_legacy_no_admissible_path_bug(self) -> None:
        res = self.resolver.resolve([Colour.PAPER], Colour.PAPER, max_ops=0)
        self.assertIsInstance(res, Ok)
        assert isinstance(res, Ok)
        self.assertEqual(res.value.non_identity_ops, 0)
        self.assertEqual(res.value.total_cost, 0)
        self.assertIsInstance(res.value.tree, Node)
        assert isinstance(res.value.tree, Node)
        self.assertTrue(res.value.tree.op.is_identity)
        self.assertEqual(res.value.tree.op.op_id, "id_Paper")
        norm = normalise_tree(res.value.tree)
        self.assertIsInstance(norm, Ok)
        assert isinstance(norm, Ok)
        self.assertEqual(norm.value, Leaf(Colour.PAPER))

    def test_deterministic_tie_breaking_and_planar_order(self) -> None:
        # Both lint_code and lint_code_b map Code -> Audit with 1 op; 'lint_code' wins canonical tie-break
        res = self.resolver.resolve([Colour.CODE], Colour.AUDIT)
        self.assertIsInstance(res, Ok)
        assert isinstance(res, Ok)
        assert isinstance(res.value.tree, Node)
        self.assertEqual(res.value.tree.op.op_id, "lint_code")

        # (Code, State) -> Receipt succeeds via compile_receipt(lint_code(Code), State)
        ok_planar = self.resolver.resolve([Colour.CODE, Colour.STATE], Colour.RECEIPT)
        self.assertIsInstance(ok_planar, Ok)
        assert isinstance(ok_planar, Ok)
        self.assertEqual(ok_planar.value.non_identity_ops, 2)
        self.assertEqual(ok_planar.value.used_leaves, (Colour.CODE, Colour.STATE))

        # Reversed (State, Code) -> Receipt MUST fail planar subsequence check
        bad_planar = self.resolver.resolve([Colour.STATE, Colour.CODE], Colour.RECEIPT)
        self.assertIsInstance(bad_planar, Refusal)
        assert isinstance(bad_planar, Refusal)
        self.assertEqual(bad_planar.code, RefusalCode.NO_ADMISSIBLE_PATH)

    def test_cycle_and_composition_limit_refusals(self) -> None:
        op_loop = OperadOp(op_id="loop_code", inputs=(Colour.CODE,), output=Colour.CODE)
        op_end = OperadOp(op_id="code_to_post", inputs=(Colour.CODE,), output=Colour.POST)
        cyc_operad = PolarizedOperad(constructive_ops=(op_loop, op_end))
        cyc_resolver = OpResolver(cyc_operad)

        ok = cyc_resolver.resolve([Colour.CODE], Colour.POST, max_ops=4)
        self.assertIsInstance(ok, Ok)
        assert isinstance(ok, Ok)
        self.assertEqual(ok.value.non_identity_ops, 1)

        # Unreachable colour terminates cleanly with NO_ADMISSIBLE_PATH
        no_path = cyc_resolver.resolve([Colour.CODE], Colour.PROOF, max_ops=4)
        self.assertIsInstance(no_path, Refusal)
        assert isinstance(no_path, Refusal)
        self.assertEqual(no_path.code, RefusalCode.NO_ADMISSIBLE_PATH)

        # Out-of-bounds max_ops refuses with COMPOSITION_LIMIT
        over = cyc_resolver.resolve([Colour.CODE], Colour.POST, max_ops=99)
        self.assertIsInstance(over, Refusal)
        assert isinstance(over, Refusal)
        self.assertEqual(over.code, RefusalCode.COMPOSITION_LIMIT)

    def test_polarized_anti_op_fail_closed_and_downgrade(self) -> None:
        subject = {"immutable": "payload"}
        # Fired anti-op blocks with POLARITY_BLOCKED
        blocked = self.resolver.resolve(
            [Colour.CODE, Colour.STATE],
            Colour.RECEIPT,
            detectors={"anti_hype_lint": lambda _s: True},
            subject=subject,
        )
        self.assertIsInstance(blocked, Refusal)
        assert isinstance(blocked, Refusal)
        self.assertEqual(blocked.code, RefusalCode.POLARITY_BLOCKED)
        self.assertEqual(subject, {"immutable": "payload"})

        # Missing detector fails closed with DETECTOR_FAILED
        missing = self.resolver.resolve(
            [Colour.CODE, Colour.STATE],
            Colour.RECEIPT,
            detectors={},
            subject=subject,
        )
        self.assertIsInstance(missing, Refusal)
        assert isinstance(missing, Refusal)
        self.assertEqual(missing.code, RefusalCode.DETECTOR_FAILED)

        # Raising detector fails closed with DETECTOR_FAILED
        def _bad_det(_s):
            raise RuntimeError("detector crashed")

        crashed = self.resolver.resolve(
            [Colour.CODE, Colour.STATE],
            Colour.RECEIPT,
            detectors={"anti_hype_lint": _bad_det},
            subject=subject,
        )
        self.assertIsInstance(crashed, Refusal)
        assert isinstance(crashed, Refusal)
        self.assertEqual(crashed.code, RefusalCode.DETECTOR_FAILED)

        # Downgraded anti-op (DIAGNOSTIC_ONLY) permits execution even when firing
        downgraded_ok = self.resolver.resolve(
            [Colour.CODE, Colour.STATE],
            Colour.RECEIPT,
            detectors={"anti_hype_lint": lambda _s: True},
            subject=subject,
            downgraded_anti_ops=frozenset({"anti_hype_lint"}),
        )
        self.assertIsInstance(downgraded_ok, Ok)

    def test_guard_slot_preflight_validation_and_somatic_decay(self) -> None:
        op = self.operad.get_op("lint_code")
        assert op is not None
        # Out-of-range guard slot refused
        bad_slot = self.operad.register_anti_op(
            AntiOpGuard(
                anti_op_id="bad_slot_guard",
                target_op_id="lint_code",
                slot=3,
                inspects=Colour.CODE,
                graft_site=GraftSite.EDGE,
            )
        )
        self.assertIsInstance(bad_slot, Refusal)
        assert isinstance(bad_slot, Refusal)
        self.assertEqual(bad_slot.code, RefusalCode.GUARD_SLOT_INVALID)

        # Wrong inspected colour refused
        bad_col = self.operad.register_anti_op(
            AntiOpGuard(
                anti_op_id="bad_col_guard",
                target_op_id="lint_code",
                slot=0,
                inspects=Colour.PAPER,
            )
        )
        self.assertIsInstance(bad_col, Refusal)
        assert isinstance(bad_col, Refusal)
        self.assertEqual(bad_col.code, RefusalCode.GUARD_SLOT_INVALID)

        # Non-PLUS op refused in constructive registry
        minus_op = OperadOp(
            op_id="minus_only",
            inputs=(Colour.CODE,),
            output=Colour.AUDIT,
            polarity=Polarity.MINUS,
        )
        r_pol = self.operad.register_op(minus_op)
        self.assertIsInstance(r_pol, Refusal)
        assert isinstance(r_pol, Refusal)
        self.assertEqual(r_pol.code, RefusalCode.POLARITY_BLOCKED)

        # Exact rational somatic decay: (3/4) * (1/2)^3 = 3/32
        sw = SomaticWeight(weight=Fraction(3, 4), decay_num=1, decay_den=2)
        decayed = sw.decay(3)
        self.assertIsInstance(decayed, Ok)
        assert isinstance(decayed, Ok)
        self.assertEqual(decayed.value.weight, Fraction(3, 32))
        bad_step = sw.decay(-1)
        self.assertIsInstance(bad_step, Refusal)
        assert isinstance(bad_step, Refusal)
        self.assertEqual(bad_step.code, RefusalCode.INVALID_RATIONAL)

    def test_agent_slice_confinement_pass_and_violations(self) -> None:
        techne_slice = AgentSlice(
            agent_id="techne_builder",
            wing=SwarmWing.TECHNE,
            licensed_operations=frozenset({"lint_code", "compile_receipt"}),
            allowed_inputs=frozenset({Colour.CODE, Colour.AUDIT, Colour.STATE}),
            allowed_outputs=frozenset({Colour.AUDIT, Colour.RECEIPT}),
        )
        ok_res = self.resolver.resolve([Colour.CODE, Colour.STATE], Colour.RECEIPT, agent_slice=techne_slice)
        self.assertIsInstance(ok_res, Ok)
        assert isinstance(ok_res, Ok)
        self.assertIsInstance(verify_tree_confinement(ok_res.value.tree, techne_slice), Ok)

        # Trying to reach Post requires draft_post (OOUTWIRE, unlicensed) -> SLICE_VIOLATION
        escape = self.resolver.resolve([Colour.CODE, Colour.STATE], Colour.POST, agent_slice=techne_slice)
        self.assertIsInstance(escape, Refusal)
        assert isinstance(escape, Refusal)
        self.assertEqual(escape.code, RefusalCode.SLICE_VIOLATION)

        # Direct confinement check on out-of-wing op refuses with SLICE_VIOLATION
        op_pub = self.operad.get_op("draft_post")
        assert op_pub is not None
        conf = verify_tree_confinement(corolla(op_pub), techne_slice)
        self.assertIsInstance(conf, Refusal)
        assert isinstance(conf, Refusal)
        self.assertEqual(conf.code, RefusalCode.SLICE_VIOLATION)

    def test_op_local_screening_monotone_vs_whole_tree_counterexample(self) -> None:
        from pfp_operads import compose_at

        op_f = OperadOp(op_id="f", inputs=(Colour.CODE,), output=Colour.AUDIT)
        op_g = OperadOp(op_id="g", inputs=(Colour.AUDIT,), output=Colour.PAPER)
        guard_f = AntiOpGuard(
            anti_op_id="guard_f",
            target_op_id="f",
            slot=0,
            inspects=Colour.CODE,
        )
        operad = PolarizedOperad(constructive_ops=(op_f, op_g), anti_ops=(guard_f,))
        tree_f = corolla(op_f)
        grafted_res = compose_at(corolla(op_g), 0, tree_f)
        self.assertIsInstance(grafted_res, Ok)
        assert isinstance(grafted_res, Ok)
        tree_gf = grafted_res.value

        # Op-local screening (matching Lean checkOp) preserves refusal monotonically under grafting.
        op_det = {"guard_f": lambda op: op.op_id == "f"}
        r_f = operad.screen_tree_ops(tree_f, op_det)
        r_gf = operad.screen_tree_ops(tree_gf, op_det)
        self.assertIsInstance(r_f, Refusal)
        self.assertIsInstance(r_gf, Refusal)
        assert isinstance(r_f, Refusal) and isinstance(r_gf, Refusal)
        self.assertEqual(r_f.code, RefusalCode.POLARITY_BLOCKED)
        self.assertEqual(r_gf.code, RefusalCode.POLARITY_BLOCKED)

        # Contrast: a whole-tree predicate checking root op clears g(f(x)) even though f(x) was blocked.
        def _root_is_f(subj: object) -> bool:
            return isinstance(subj, Node) and subj.op.op_id == "f"

        w_f = operad.screen_tree(tree_f, {"guard_f": _root_is_f}, tree_f)
        w_gf = operad.screen_tree(tree_gf, {"guard_f": _root_is_f}, tree_gf)
        self.assertIsInstance(w_f, Refusal)
        self.assertIsInstance(w_gf, Ok)

    def test_stale_tree_guard_binding_refused_zero_detector_calls(self) -> None:
        reg_f = OperadOp(op_id="f", inputs=(Colour.CODE,), output=Colour.CODE)
        guard = AntiOpGuard(
            anti_op_id="guard",
            target_op_id="f",
            slot=0,
            inspects=Colour.CODE,
        )
        operad = PolarizedOperad(constructive_ops=(reg_f,), anti_ops=(guard,))

        stale_nullary = corolla(OperadOp(op_id="f", inputs=(), output=Colour.CODE))
        stale_wrong_col = corolla(OperadOp(op_id="f", inputs=(Colour.STATE,), output=Colour.CODE))

        for stale_tree in (stale_nullary, stale_wrong_col):
            calls = [0]

            def _det(_arg: object) -> bool:
                calls[0] += 1
                return False

            r_whole = operad.screen_tree(stale_tree, {"guard": _det}, stale_tree)
            self.assertIsInstance(r_whole, Refusal)
            assert isinstance(r_whole, Refusal)
            self.assertEqual(r_whole.code, RefusalCode.GUARD_SLOT_INVALID)
            self.assertEqual(calls[0], 0)

            r_ops = operad.screen_tree_ops(stale_tree, {"guard": _det})
            self.assertIsInstance(r_ops, Refusal)
            assert isinstance(r_ops, Refusal)
            self.assertEqual(r_ops.code, RefusalCode.GUARD_SLOT_INVALID)
            self.assertEqual(calls[0], 0)


if __name__ == "__main__":
    unittest.main()
