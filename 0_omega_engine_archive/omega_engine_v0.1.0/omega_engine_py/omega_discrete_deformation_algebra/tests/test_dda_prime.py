"""Unit tests for DDA and Algorithm Prime package."""

from __future__ import annotations

import unittest

try:
    from .types import (
        DiagnosticClass,
        RoutingTerminal,
        AuthorityStatus,
        DdaLetter,
        CohomologicalStatus,
    )
    from omega_terminalizers import classify_phi_gamma
    from .dda import DdaTraceEngine
    from .cochain import (
        CoboundaryComplex,
        square_zero_check,
        residual_verdict,
    )
    from omega_contracts import (
        ProposalEnvelope,
        FidelityPacket,
        ObstructionDescentPacket,
        CochainComplexData,
        assert_packet_type_separation,
    )
    from .pfp import PfpFrontendEngine, false_green_blocked
    from .lce import LceEngine, ContextExtensionRequest
    from .prime000 import Prime000Packet, run_prime000
    from .dda_demos import (
        demo1_boundary_cancellation,
        demo2_lggr_triangle,
        demo3_stabilized_survivor,
    )
    from .round9 import (
        DiagnosticFamily,
        SourceLocus,
        validate_diagnostic_packet,
        LossLedger,
        LossEntry,
    )
except ImportError:
    from omega_discrete_deformation_algebra.types import (
        DdaLetter,
        CohomologicalStatus,
    )
    from omega_terminalizers import classify_phi_gamma
    from omega_discrete_deformation_algebra.dda import DdaTraceEngine
    from omega_discrete_deformation_algebra.cochain import (
        CoboundaryComplex,
        square_zero_check,
        residual_verdict,
    )
    from omega_contracts import (
        ProposalEnvelope,
        FidelityPacket,
        ObstructionDescentPacket,
        CochainComplexData,
        assert_packet_type_separation,
    )

    from omega_discrete_deformation_algebra.pfp import (
        PfpFrontendEngine,
        false_green_blocked,
    )
    from omega_discrete_deformation_algebra.prime000 import Prime000Packet, run_prime000
    from omega_discrete_deformation_algebra.dda_demos import (
        demo1_boundary_cancellation,
        demo2_lggr_triangle,
        demo3_stabilized_survivor,
    )


class TestTerminalizer(unittest.TestCase):
    def test_trichotomy(self):
        self.assertEqual(
            classify_phi_gamma(0, 0).cohomological, CohomologicalStatus.ExactRepair
        )
        self.assertEqual(
            classify_phi_gamma(1, 0).cohomological, CohomologicalStatus.ClosedSurvivor
        )
        self.assertEqual(
            classify_phi_gamma(1, 1).cohomological,
            CohomologicalStatus.ActiveClosureFailure,
        )

    def test_authority_none(self):
        self.assertEqual(classify_phi_gamma(0, 0).authority_effect, "None")


class TestDda(unittest.TestCase):
    def test_law2_terminal_absorption(self):
        t = DdaTraceEngine("t")
        t.emit_step(DdaLetter.C, "a", "b", "c", "d0", "d1", "w")
        t.emit_step(DdaLetter.T, "b", "z", "c", "d1", "d1", "w2")
        with self.assertRaises(AssertionError):
            t.emit_step(DdaLetter.E, "z", "x", "c", "d1", "d1", "w3")

    def test_law1(self):
        t = DdaTraceEngine("t")
        r = t.emit_step(DdaLetter.C, "a", "b", "c", "d0", "d1", "w")
        self.assertEqual(r.authority_effect, "None")
        self.assertEqual(len(r.input_state_hash), 64)


class TestCochain(unittest.TestCase):
    def test_path_square_zero(self):
        self.assertTrue(square_zero_check(CoboundaryComplex.path_graph_exact(3))["ok"])

    def test_broken(self):
        self.assertFalse(
            square_zero_check(CoboundaryComplex.broken_square_zero())["ok"]
        )

    def test_residual_verdict(self):
        v = residual_verdict(CoboundaryComplex.path_graph_exact(2), (0,))
        self.assertEqual(v.cohomological.value, "ExactRepair")


class TestPackets(unittest.TestCase):
    def test_fidelity(self):
        pe = ProposalEnvelope("p1", "fam1", "hash1", "hash2", "ref1")
        p = FidelityPacket(pe, "v1", True, True, "report1")
        self.assertTrue(p.semantic_check_passed)
        self.assertEqual(p.authority_effect, "None")

    def test_separation(self):
        pe = ProposalEnvelope("p1", "fam1", "hash1", "hash2", "ref1")
        cd = CochainComplexData(["n1"], [], {"e1": 1.0})
        odp = ObstructionDescentPacket("odp1", cd, "obs1")
        fp = FidelityPacket(pe, "v1", True, True, "report1")
        assert_packet_type_separation(pe, fp, odp)


class TestPfp(unittest.TestCase):
    def test_pfp_flow(self):
        eng = PfpFrontendEngine()
        pe = ProposalEnvelope("p1", "fam1", "hash1", "hash2", "ref1")
        fp = eng.verify_proposal(pe, "clean input")
        self.assertTrue(fp.shape_check_passed)
        fg_res = false_green_blocked(
            local_checks_pass=True, global_descent_present=False, fluency_only=False
        )
        self.assertEqual(fg_res["routing"], "Refusal")


class TestPrime000(unittest.TestCase):
    def test_prime000_pass(self):
        p = Prime000Packet(
            domain="d",
            carrier="c",
            primitive_difference="p",
            zero_rel="z",
            justify_cochain=True,
            cochain_square_zero=True,
            phi1=0.0,
            gamma2=0.0,
            observer="o",
            witnesses=["w"],
        )
        r = run_prime000(p)
        self.assertIsNone(r["refused"])
        self.assertTrue(r["terminalized"])

    def test_prime000_refused(self):
        p = Prime000Packet(
            domain="d",
            carrier="c",
            primitive_difference="p",
            zero_rel="z",
            justify_cochain=False,
            cochain_square_zero=False,
            phi1=0.0,
            gamma2=0.0,
            observer="o",
            witnesses=["w"],
        )
        r = run_prime000(p)
        self.assertEqual(r["refused"], "MISSING_unjustified_cochain")


class TestDdaDemos(unittest.TestCase):
    def test_demos_run(self):
        r1 = demo1_boundary_cancellation()
        self.assertEqual(r1["verdict"], "ExactRepair")
        r2 = demo2_lggr_triangle()
        self.assertEqual(r2["name"], "lggr_triangle")
        r3 = demo3_stabilized_survivor()
        self.assertIn("cohomological", r3)


if __name__ == "__main__":
    unittest.main()
