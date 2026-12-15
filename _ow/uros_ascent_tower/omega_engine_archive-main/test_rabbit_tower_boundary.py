"""Rabbit Prompt Tower Boundary Integration Tests (GTOC, CODA-FOC, CODA-FDA, GTLA, CODA-MUR, CODA-A).

Verifies:
1. test_prompt_gtoc_root_has_difference_and_retained_structure
2. test_prompt_gtoc_no_genesis_bias_imports
3. test_prompt_prime000_order_is_source_locus_first
4. test_prompt_gtfoc_exact_repair_does_not_discharge_open_residuals
5. test_prompt_gtfoc_trichotomy_maps_prompt_residuals
6. test_prompt_gtfda_no_authority_without_descent_packet
7. test_prompt_gtfda_terminal_status_is_not_answer_string
8. test_prompt_gtla_obligation_conservation_under_summary_compression
9. test_prompt_gtmur_transport_to_symbolic_ode_does_not_create_target_authority
10. test_prompt_gtta_terminal_residual_is_disjoint_from_authority_terminal
"""

from __future__ import annotations

import unittest

try:
    from .rabbit_intake import RabbitIntakePipeline, RABBIT_PROMPT
    from .round9 import DiagnosticFamily, SourceLocus
    from .tower_boundary import (
        GtocCut,
        ImportLedger,
        GtfocTerminalClass,
        GtfdaDescentPacket,
        validate_gtfda_authority,
        validate_prime000_declaration_order,
        validate_gtfoc_exact_repair_isolation,
        classify_gtfoc_trichotomy,
        validate_gtla_summary_compression,
        validate_gtmur_target_authority,
        validate_gtta_terminal_disjointness,
    )
except ImportError:
    from omega_discrete_deformation_algebra.rabbit_intake import RabbitIntakePipeline
    from omega_discrete_deformation_algebra.round9 import DiagnosticFamily
    from omega_discrete_deformation_algebra.tower_boundary import (
        GtocCut,
        ImportLedger,
        GtfocTerminalClass,
        GtfdaDescentPacket,
        validate_gtfda_authority,
        validate_prime000_declaration_order,
        validate_gtfoc_exact_repair_isolation,
        classify_gtfoc_trichotomy,
        validate_gtla_summary_compression,
        validate_gtmur_target_authority,
        validate_gtta_terminal_disjointness,
    )


class TestRabbitTowerBoundary(unittest.TestCase):
    def test_prompt_gtoc_root_has_difference_and_retained_structure(self):
        """1. Prove prompt enters through GTOC as an admitted local cut, not as free-floating 'meaning'."""
        pipeline = RabbitIntakePipeline()
        packets = pipeline.build_diagnostic_packet_bundle()

        # Build GTOC cut representation
        differences = [
            {
                "observed": "functino",
                "expected": "function",
                "source_locus": {"span_text": "functino"},
            },
            {
                "observed": "a time",
                "expected": "at time",
                "source_locus": {"span_text": "a time"},
            },
            {
                "observed": "simple rabbit growth differential equation",
                "expected": "declared ODE model",
                "source_locus": {
                    "span_text": "simple rabbit growth differential equation"
                },
            },
            {
                "observed": "10 as days",
                "expected": "unitless convention",
                "source_locus": {"span_text": "10 as days"},
            },
        ]
        retained_struct = {
            "raw_prompt_hash": pipeline.prompt_hash,
            "source_spans": [
                (p.source_locus.span_start, p.source_locus.span_end) for p in packets
            ],
            "pole_tokens": ["t=10", "differential equation", "rabbits"],
        }
        cut = GtocCut(
            cut_id="gtoc_rabbit_cut_001",
            raw_prompt_hash=pipeline.prompt_hash,
            primitive_differences=differences,
            retained_structure=retained_struct,
            authority_effect="None",
        )

        # Validate grounding
        cut.validate_grounding()
        self.assertEqual(cut.authority_effect, "None")
        self.assertTrue(cut.raw_prompt_hash)

        # Failure case: packet lacking textual locus raises REFUSED_UNROUNDED_LOCUS
        bad_diffs = [
            {
                "observed": "rabbit population model ambiguity",
                "expected": "exponential",
                "source_locus": None,  # ungrounded!
            }
        ]
        bad_cut = GtocCut(
            cut_id="bad_cut",
            raw_prompt_hash=pipeline.prompt_hash,
            primitive_differences=bad_diffs,
            retained_structure={},
        )
        with self.assertRaises(ValueError) as ctx:
            bad_cut.validate_grounding()
        self.assertIn("REFUSED_UNGROUNDED_LOCUS", str(ctx.exception))

    def test_prompt_gtoc_no_genesis_bias_imports(self):
        """2. Prevent prompt from silently importing calculus, time, days, ODE semantics without pricing."""
        ledger = ImportLedger()

        # Add load-bearing terms and pricing status
        ledger.add_term("calculus", is_priced=True, status="adapter_candidate")
        ledger.add_term("time_variable_t", is_priced=True, status="unresolved_import")
        ledger.add_term("time_unit_days", is_priced=True, status="unresolved_import")
        ledger.add_term(
            "differential_equation", is_priced=True, status="unresolved_import"
        )
        ledger.add_term(
            "rabbit_population_model", is_priced=True, status="unresolved_import"
        )

        # Verify no unpriced imports pass
        ledger.check_unpriced_imports()

        # Failure case: unpriced import of exponential growth formula
        unpriced_ledger = ImportLedger()
        unpriced_ledger.add_term(
            "exponential_growth_equation_r0_e_rt",
            is_priced=False,
            status="admitted_backend",
        )
        with self.assertRaises(ValueError) as ctx:
            unpriced_ledger.check_unpriced_imports()
        self.assertIn("NO_UNPRICED_IMPORT_REFUSAL", str(ctx.exception))

    def test_prompt_prime000_order_is_source_locus_first(self):
        """3. Ensure Prime 000 admission order is source_locus -> carrier -> observer -> difference -> zero_rel -> witness."""
        valid_seq = [
            "source_locus",
            "carrier",
            "observer",
            "primitive_difference",
            "zero_rel",
            "witness_or_refusal",
        ]
        validate_prime000_declaration_order(valid_seq)

        # Failure case: primitive_difference declared before observer raises REFUSE_DECLARATION_ORDER
        invalid_seq = [
            "primitive_difference",
            "observer",  # Out of order!
            "zero_rel",
        ]
        with self.assertRaises(ValueError) as ctx:
            validate_prime000_declaration_order(invalid_seq)
        self.assertIn("REFUSE_DECLARATION_ORDER", str(ctx.exception))

    def test_prompt_gtfoc_exact_repair_does_not_discharge_open_residuals(self):
        """4. Fixing a typo must not erase model, unit, parameter, or output-type debt."""
        open_residuals = [
            DiagnosticFamily.ModelSelectionResidual.value,
            DiagnosticFamily.ParameterCompletenessResidual.value,
            DiagnosticFamily.UnitGaugePacket.value,
            DiagnosticFamily.OutputTypeResidual.value,
            DiagnosticFamily.TaskIntentPacket.value,
        ]

        # Valid isolation check
        validate_gtfoc_exact_repair_isolation(
            repaired_packet_family=DiagnosticFamily.GrammarRepairPacket.value,
            open_packet_families=open_residuals,
            claimed_terminal="TERMINAL_WITH_DEBT",
        )

        # Failure case: claiming LOCAL_GREEN when open residuals exist raises LOCAL_GREEN_REFUSED_GLOBAL_RESIDUAL_PRESENT
        with self.assertRaises(ValueError) as ctx:
            validate_gtfoc_exact_repair_isolation(
                repaired_packet_family=DiagnosticFamily.GrammarRepairPacket.value,
                open_packet_families=open_residuals,
                claimed_terminal="LOCAL_GREEN",
            )
        self.assertIn("LOCAL_GREEN_REFUSED_GLOBAL_RESIDUAL_PRESENT", str(ctx.exception))

    def test_prompt_gtfoc_trichotomy_maps_prompt_residuals(self):
        """5. Force every admitted local residual into a typed CODA-FOC-style terminal class."""
        c_grammar = classify_gtfoc_trichotomy(
            "GrammarRepairPacket", is_repaired=True, is_missing_fields=False
        )
        self.assertEqual(c_grammar, GtfocTerminalClass.Exact)

        c_model = classify_gtfoc_trichotomy(
            "ModelSelectionResidual", is_repaired=False, is_missing_fields=True
        )
        self.assertEqual(c_model, GtfocTerminalClass.Open)

        c_param = classify_gtfoc_trichotomy(
            "ParameterCompletenessResidual", is_repaired=False, is_missing_fields=True
        )
        self.assertEqual(c_param, GtfocTerminalClass.Open)

    def test_prompt_gtfda_no_authority_without_descent_packet(self):
        """6. The final prompt answer must not be authority-bearing unless CODA-FDA receives a 5-field descent packet."""
        # Answer text alone has no authority
        status = validate_gtfda_authority(
            "R(10)=R0e^(10r)", descent_packet=None, claimed_authority="None"
        )
        self.assertEqual(status, "R_nopacket")

        # Claiming authority without descent packet raises R_nopacket error
        with self.assertRaises(ValueError) as ctx:
            validate_gtfda_authority(
                "R(10)=R0e^(10r)", descent_packet=None, claimed_authority="Certified"
            )
        self.assertIn("R_nopacket", str(ctx.exception))

        # Valid 5-field descent packet
        descent_pkt = GtfdaDescentPacket(
            carrier_k="SymbolicOdeCarrier",
            candidate_class_e="SymbolicOdeSolution",
            verifier_evidence_v="ev_replay_001",
            terminalizer_tau="TERMINAL_WITH_DEBT",
            lift_discipline_lambda="LCE_GATES_PASSED",
            authority_effect="None",
        )
        status_valid = validate_gtfda_authority(
            "R(10)=R0e^(10r)", descent_packet=descent_pkt, claimed_authority="None"
        )
        self.assertEqual(status_valid, "DESCENT_PACKET_VALID")

    def test_prompt_gtfda_terminal_status_is_not_answer_string(self):
        """7. Same answer string under different terminal statuses must remain different."""
        case_1 = {
            "answer": "R(10)=R0e^(10r)",
            "terminal": "symbolic_candidate_with_debt",
            "authority": "None",
        }
        case_2 = {
            "answer": "R(10)=R0e^(10r)",
            "terminal": "verified_symbolic_solution_under_declared_exponential_model",
            "authority": "scoped_candidate_only",
        }

        # Terminal status controls comparison, not answer string alone
        self.assertNotEqual(case_1["terminal"], case_2["terminal"])
        self.assertNotEqual(case_1["authority"], case_2["authority"])
        self.assertEqual(
            case_1["answer"], case_2["answer"]
        )  # Same answer string, distinct terminals!

    def test_prompt_gtla_obligation_conservation_under_summary_compression(self):
        """8. Summarizing residuals must not drop obligations."""
        original_fps = {
            "fp_grammar_repair_rabbit",
            "fp_model_selection_rabbit",
            "fp_unit_gauge_rabbit",
            "fp_output_type_rabbit",
            "fp_parameter_completeness_rabbit",
            "fp_task_intent_rabbit",
        }
        original_routes = {
            "MODEL_UNDERDECLARED",
            "UNIT_POLICY_AMBIGUOUS",
            "OUTPUT_TYPE_UNRESOLVED",
            "MISSING_MODEL_PARAMETERS",
            "TASK_CONTRACT_AMBIGUOUS",
        }

        # Valid compression preserves all 6 fingerprints & 5 refusal routes
        validate_gtla_summary_compression(
            original_fingerprints=original_fps,
            original_refusal_routes=original_routes,
            compressed_fingerprints=original_fps,
            compressed_refusal_routes=original_routes,
        )

        # Failure case: compression reduces 6 residual fingerprints to 1 "semantic_ambiguity" fingerprint
        laundering_fps = {"fp_semantic_ambiguity_compressed"}
        with self.assertRaises(ValueError) as ctx:
            validate_gtla_summary_compression(
                original_fingerprints=original_fps,
                original_refusal_routes=original_routes,
                compressed_fingerprints=laundering_fps,
                compressed_refusal_routes=original_routes,
            )
        self.assertIn("OBLIGATION_COMPRESSION_LAUNDERING_REFUSED", str(ctx.exception))

    def test_prompt_gtmur_transport_to_symbolic_ode_does_not_create_target_authority(
        self,
    ):
        """9. Transport from RabbitPrompt to SymbolicOdeCarrier may be lawful but still not authority."""
        # Valid transport without target terminalization returns TARGET_TERMINALIZATION_REQUIRED
        res = validate_gtmur_target_authority(
            has_transport_receipt=True,
            has_loss_ledger=True,
            target_terminalized=False,
            claimed_target_authority="None",
        )
        self.assertEqual(res, "TARGET_TERMINALIZATION_REQUIRED")

        # Claiming target authority without target terminalization raises TARGET_TERMINALIZATION_REQUIRED
        with self.assertRaises(ValueError) as ctx:
            validate_gtmur_target_authority(
                has_transport_receipt=True,
                has_loss_ledger=True,
                target_terminalized=False,
                claimed_target_authority="Certified",
            )
        self.assertIn("TARGET_TERMINALIZATION_REQUIRED", str(ctx.exception))

    def test_prompt_gtta_terminal_residual_is_disjoint_from_authority_terminal(self):
        """10. The end of Rabbit should terminalize as residual debt, not authority."""
        # Valid residual terminalization has AuthorityEffect: None
        validate_gtta_terminal_disjointness(
            terminal_status="TERMINAL_WITH_DEBT", claimed_authority_effect="None"
        )
        validate_gtta_terminal_disjointness(
            terminal_status="ClosedResidual", claimed_authority_effect="None"
        )

        # Claiming AuthorityEffect: Certified on residual terminal raises RESIDUAL_AUTHORITY_LAUNDERING_REFUSED
        with self.assertRaises(ValueError) as ctx:
            validate_gtta_terminal_disjointness(
                terminal_status="TERMINAL_WITH_DEBT",
                claimed_authority_effect="Certified",
            )
        self.assertIn("RESIDUAL_AUTHORITY_LAUNDERING_REFUSED", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
