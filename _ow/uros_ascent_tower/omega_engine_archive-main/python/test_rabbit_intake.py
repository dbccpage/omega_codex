"""Rabbit-specific integration tests for the intake stack and DDA trace lowering.

Verifies:
1. test_rabbit_intake_emits_closed_diagnostic_packet_bundle
2. test_rabbit_model_selection_does_not_silently_choose_exponential
3. test_rabbit_unit_gauge_and_output_type_residuals_are_not_collapsed_into_semantics
4. test_rabbit_intake_trace_does_not_inflate_dda_trace
5. test_rabbit_admitted_trace_shape_and_terminal_debt
6. test_rabbit_source_loci_cover_claimed_witness_strings
7. test_rabbit_residual_fingerprints_are_content_addressed
8. test_rabbit_symbolic_descent_requires_real_loss_ledger
9. test_rabbit_lambda_requires_lce_and_prime001_transport_receipt
10. test_rabbit_cochain_lowering_refused_without_certificate
"""

from __future__ import annotations

import unittest

try:
    from .rabbit_intake import (
        RabbitIntakePipeline,
        IntakeTrace,
        RABBIT_PROMPT,
        validate_silent_model_selection,
        CochainLoweringCertificate,
        Prime001TransportReceipt,
    )
    from .round9 import (
        DiagnosticFamily,
        DiagnosticResidualPacket,
        validate_diagnostic_packet,
        verify_content_addressed_fingerprint,
        compute_content_addressed_fingerprint,
        LossLedger,
        LossEntry,
    )
    from .dda import DdaTraceEngine
    from .types import DdaLetter
    from .prime000 import Prime000Packet, run_prime000
    from omega_contracts import ObstructionDescentPacket
except ImportError:
    from omega_discrete_deformation_algebra.rabbit_intake import (
        RabbitIntakePipeline,
        IntakeTrace,
        RABBIT_PROMPT,
        validate_silent_model_selection,
        CochainLoweringCertificate,
        Prime001TransportReceipt,
    )
    from omega_discrete_deformation_algebra.round9 import (
        DiagnosticFamily,
        DiagnosticResidualPacket,
        validate_diagnostic_packet,
        verify_content_addressed_fingerprint,
        LossLedger,
        LossEntry,
    )
    from omega_discrete_deformation_algebra.dda import DdaTraceEngine
    from omega_discrete_deformation_algebra.types import DdaLetter
    from omega_discrete_deformation_algebra.prime000 import Prime000Packet, run_prime000
    from omega_contracts import ObstructionDescentPacket


class TestRabbitIntake(unittest.TestCase):
    def test_rabbit_intake_emits_closed_diagnostic_packet_bundle(self):
        """1. Prove raw Rabbit prompt emits typed diagnostic residual packets, not ad-hoc dictionaries."""
        pipeline = RabbitIntakePipeline()
        packets = pipeline.build_diagnostic_packet_bundle()

        self.assertEqual(len(packets), 6)

        expected_families = {
            DiagnosticFamily.GrammarRepairPacket.value,
            DiagnosticFamily.ModelSelectionResidual.value,
            DiagnosticFamily.UnitGaugePacket.value,
            DiagnosticFamily.OutputTypeResidual.value,
            DiagnosticFamily.ParameterCompletenessResidual.value,
            DiagnosticFamily.TaskIntentPacket.value,
        }
        emitted_families = {p.family_id for p in packets}
        self.assertEqual(emitted_families, expected_families)

        for p in packets:
            self.assertIsNotNone(p.source_locus)
            self.assertIsNotNone(p.source_locus.artifact_hash)
            self.assertIsNotNone(p.source_locus.source_text_hash)
            self.assertTrue(p.observer)
            self.assertTrue(p.zero_rel)
            self.assertTrue(p.residual_fingerprint)
            self.assertEqual(p.support_grade, "DiagnosticOnly")
            self.assertEqual(p.authority_effect, "None")

        # Verify rejection of unknown fields
        bad_unknown_field_dict = {
            "family_id": DiagnosticFamily.GrammarRepairPacket.value,
            "family_version": "v1",
            "source_locus": {
                "artifact_hash": "sha256:art",
                "span_start": 0,
                "span_end": 10,
                "source_text_hash": "sha256:src",
            },
            "carrier": {"c": "1"},
            "observer": {"o": "1"},
            "primitive_difference": {"d": "1"},
            "zero_rel": {"z": "1"},
            "witness_or_refusal": {},
            "residual_fingerprint": "fp_01",
            "support_grade": "DiagnosticOnly",
            "authority_effect": "None",
            "ad_hoc_key": "unregistered_payload",
        }
        with self.assertRaises(ValueError) as ctx1:
            validate_diagnostic_packet(bad_unknown_field_dict)
        self.assertIn("unknown fields detected", str(ctx1.exception))

        # Verify rejection of unregistered family_id
        bad_family_dict = dict(bad_unknown_field_dict)
        del bad_family_dict["ad_hoc_key"]
        bad_family_dict["family_id"] = "SpeculativeModelPacket"
        with self.assertRaises(ValueError) as ctx2:
            validate_diagnostic_packet(bad_family_dict)
        self.assertIn("not in closed registry", str(ctx2.exception))

    def test_rabbit_model_selection_does_not_silently_choose_exponential(self):
        """2. Prove system records model ambiguity instead of pretending 'simple rabbit growth' means exponential growth."""
        pipeline = RabbitIntakePipeline()
        packets = pipeline.build_diagnostic_packet_bundle()

        model_sel_pkt = next(
            p
            for p in packets
            if p.family_id == DiagnosticFamily.ModelSelectionResidual.value
        )
        witness = model_sel_pkt.witness_or_refusal

        # Core assertions: selected_default is None unless explicitly marked assumption
        self.assertIsNone(witness.get("selected_default"))
        self.assertEqual(witness.get("refusal_route"), "MODEL_UNDERDECLARED")

        candidates = witness.get("candidate_models", [])
        self.assertIn("exponential", candidates)
        self.assertIn("logistic", candidates)
        self.assertNotIn("Lotka-Volterra", candidates)

        # Failure case: silent selection must be rejected / routed to MODEL_UNDERDECLARED
        failure_case_dict = {
            "family_id": DiagnosticFamily.ModelSelectionResidual.value,
            "selected_default": "exponential",
            "selection_basis": "silently_inferred",
            "explicit_user_assumption": False,
            "terminal": "ACCEPT_DECLARATION",
        }
        with self.assertRaises(ValueError) as ctx:
            validate_silent_model_selection(failure_case_dict)
        self.assertIn("MODEL_UNDERDECLARED", str(ctx.exception))

    def test_rabbit_unit_gauge_and_output_type_residuals_are_not_collapsed_into_semantics(
        self,
    ):
        """3. Prove unit ambiguity and output-type mismatch are separately typed residuals."""
        pipeline = RabbitIntakePipeline()
        packets = pipeline.build_diagnostic_packet_bundle()

        unit_pkt = next(
            p for p in packets if p.family_id == DiagnosticFamily.UnitGaugePacket.value
        )
        output_pkt = next(
            p
            for p in packets
            if p.family_id == DiagnosticFamily.OutputTypeResidual.value
        )

        # Both packets exist
        self.assertIsNotNone(unit_pkt)
        self.assertIsNotNone(output_pkt)

        # Distinct residual fingerprints
        self.assertNotEqual(
            unit_pkt.residual_fingerprint, output_pkt.residual_fingerprint
        )

        # UnitGaugePacket asserts
        unit_w = unit_pkt.witness_or_refusal
        self.assertEqual(unit_w.get("variable"), "t")
        self.assertEqual(unit_w.get("value"), 10)
        self.assertEqual(unit_w.get("selected"), "unresolved")
        self.assertEqual(unit_w.get("refusal_route"), "UNIT_POLICY_AMBIGUOUS")

        # OutputTypeResidual asserts
        output_w = output_pkt.witness_or_refusal
        self.assertEqual(output_w.get("requested_output"), "number of rabbits")
        self.assertEqual(
            output_w.get("model_output_type"), "real_valued_population_estimate"
        )
        self.assertEqual(output_w.get("refusal_route"), "OUTPUT_TYPE_UNRESOLVED")

    def test_rabbit_intake_trace_does_not_inflate_dda_trace(self):
        """4. Prove failed or refused pre-admission candidates stay in IntakeTrace, not DdaTrace."""
        intake = IntakeTrace()
        dda_engine = DdaTraceEngine("TEST_DDA_ISOLATION")

        bad_candidate = {
            "candidate_id": "cand_unrecognized_001",
            "family_id": "SpeculativeModelPacket",
            "source_locus": None,
            "observer": "semantic intuition",
            "zero_rel": "looks similar",
            "candidate_model": "LotkaVolterra",
        }

        entry = intake.process_candidate(bad_candidate, dda_engine)

        # Pre-admission refusal recorded in IntakeTrace
        self.assertEqual(entry.intake_adapter_status, "REFUSED_UNGROUNDED_LOCUS")
        self.assertFalse(entry.enters_dda_trace)
        self.assertIn("source_locus ungrounded", entry.refusal_reason)

        # DdaTrace MUST NOT contain any step for this rejected candidate
        tape = dda_engine.get_tape_string()
        self.assertEqual(tape, "")
        self.assertEqual(len(dda_engine.receipts), 0)

    def test_rabbit_admitted_trace_shape_and_terminal_debt(self):
        """5. Prove admitted Rabbit execution produces correct DDA tape and terminal debt."""
        pipeline = RabbitIntakePipeline()

        # Standard tape execution: C · E · E · C · R · I · T
        engine, tape = pipeline.execute_admitted_dda_trace(
            include_symbolic_carrier=False
        )
        self.assertEqual(tape, "C · E · E · C · R · I · T")
        self.assertTrue(engine.is_terminalized)

        # All receipts must have AuthorityEffect: None
        for receipt in engine.receipts:
            self.assertEqual(receipt.authority_effect, "None")

        # Terminal absorption error check: emitting step after T raises AssertionError
        with self.assertRaises(AssertionError):
            engine.emit_step(
                DdaLetter.E,
                "S_term",
                "S_after",
                "RabbitPrompt",
                "ExactClass",
                "ExactClass",
                "W_late",
            )

    # --- Next 5 Best Tests ---

    def test_rabbit_source_loci_cover_claimed_witness_strings(self):
        """6. Verify every diagnostic packet's source_locus actually contains the phrase or defect it claims to witness."""
        pipeline = RabbitIntakePipeline()
        packets = pipeline.build_diagnostic_packet_bundle()

        # GrammarRepairPacket span contains "a time" and "functino"
        grammar_pkt = next(
            p
            for p in packets
            if p.family_id == DiagnosticFamily.GrammarRepairPacket.value
        )
        grammar_text = RABBIT_PROMPT[
            grammar_pkt.source_locus.span_start : grammar_pkt.source_locus.span_end
        ]
        self.assertIn("a time", grammar_text)
        self.assertIn("functino", grammar_text)

        # ModelSelectionResidual span contains "simple rabbit growth differential equation"
        model_pkt = next(
            p
            for p in packets
            if p.family_id == DiagnosticFamily.ModelSelectionResidual.value
        )
        model_text = RABBIT_PROMPT[
            model_pkt.source_locus.span_start : model_pkt.source_locus.span_end
        ]
        self.assertIn("simple rabbit growth differential equation", model_text)

        # UnitGaugePacket span contains "10 as days" and "unit less"
        unit_pkt = next(
            p for p in packets if p.family_id == DiagnosticFamily.UnitGaugePacket.value
        )
        unit_text = RABBIT_PROMPT[
            unit_pkt.source_locus.span_start : unit_pkt.source_locus.span_end
        ]
        self.assertIn("10 as days", unit_text)
        self.assertIn("unit less", unit_text)

        # OutputTypeResidual span contains "How many rabbits"
        output_pkt = next(
            p
            for p in packets
            if p.family_id == DiagnosticFamily.OutputTypeResidual.value
        )
        output_text = RABBIT_PROMPT[
            output_pkt.source_locus.span_start : output_pkt.source_locus.span_end
        ]
        self.assertIn("How many rabbits", output_text)

        # TaskIntentPacket span contains task request
        task_pkt = next(
            p for p in packets if p.family_id == DiagnosticFamily.TaskIntentPacket.value
        )
        task_text = RABBIT_PROMPT[
            task_pkt.source_locus.span_start : task_pkt.source_locus.span_end
        ]
        self.assertIn("How many rabbits", task_text)
        self.assertIn("evaluate", task_text)

    def test_rabbit_residual_fingerprints_are_content_addressed(self):
        """7. Prevent residual fingerprints from being arbitrary labels like fp_model_selection_rabbit."""
        pipeline = RabbitIntakePipeline()
        packets = pipeline.build_diagnostic_packet_bundle()

        # 1. Verify all 6 emitted packets have valid content-addressed fingerprints
        for pkt in packets:
            dict_repr = {
                "family_id": pkt.family_id,
                "source_locus": {
                    "artifact_hash": pkt.source_locus.artifact_hash,
                    "span_start": pkt.source_locus.span_start,
                    "span_end": pkt.source_locus.span_end,
                    "source_text_hash": pkt.source_locus.source_text_hash,
                },
                "observer": pkt.observer,
                "primitive_difference": pkt.primitive_difference,
                "zero_rel": pkt.zero_rel,
                "witness_or_refusal": pkt.witness_or_refusal,
                "residual_fingerprint": pkt.residual_fingerprint,
                "support_grade": pkt.support_grade,
                "authority_effect": pkt.authority_effect,
            }
            fp = verify_content_addressed_fingerprint(dict_repr)
            self.assertEqual(fp, pkt.residual_fingerprint)

        # 2. Verify changing source span alters fingerprint
        pkt0 = packets[0]
        dict_changed_span = {
            "family_id": pkt0.family_id,
            "source_locus": {
                "artifact_hash": pkt0.source_locus.artifact_hash,
                "span_start": pkt0.source_locus.span_start + 1,  # changed span
                "span_end": pkt0.source_locus.span_end,
                "source_text_hash": pkt0.source_locus.source_text_hash,
            },
            "observer": pkt0.observer,
            "primitive_difference": pkt0.primitive_difference,
            "zero_rel": pkt0.zero_rel,
            "witness_or_refusal": pkt0.witness_or_refusal,
            "residual_fingerprint": pkt0.residual_fingerprint,
            "support_grade": pkt0.support_grade,
            "authority_effect": pkt0.authority_effect,
        }
        with self.assertRaises(ValueError) as ctx:
            verify_content_addressed_fingerprint(dict_changed_span)
        self.assertIn("Content-addressed fingerprint mismatch", str(ctx.exception))

        # 3. Verify static arbitrary fingerprint is rejected when verification is enabled
        dict_static = dict(dict_changed_span)
        dict_static["residual_fingerprint"] = "fp_static_arbitrary_string"
        with self.assertRaises(ValueError) as ctx2:
            validate_diagnostic_packet(dict_static, verify_fingerprint=True)
        self.assertIn("Content-addressed fingerprint mismatch", str(ctx2.exception))

    def test_rabbit_symbolic_descent_requires_real_loss_ledger(self):
        """8. Verify the optional symbolic ODE path does not emit D without a real LossLedger containing all unresolved losses."""
        pipeline = RabbitIntakePipeline()

        # Build valid LossLedger containing all 6 required unresolved loss entries
        valid_ledger = LossLedger()
        required_losses = [
            ("numeric_answer_uncomputed", "span[0:17]"),
            ("model_family_underdeclared", "span[58:100]"),
            ("initial_condition_r0_missing", "span[58:100]"),
            ("growth_rate_r_missing", "span[58:100]"),
            ("unit_policy_unresolved", "span[147:186]"),
            ("output_type_unresolved", "span[0:17]"),
        ]
        for lid, anchor in required_losses:
            valid_ledger.add_entry(
                LossEntry(
                    loss_id=lid,
                    source_anchor=anchor,
                    original_carrier="RabbitPrompt",
                    current_carrier_status="active",
                    discharge_status="unresolved",
                )
            )

        receipt = Prime001TransportReceipt(
            receipt_id="rcpt_001",
            source_carrier="RabbitPrompt",
            target_carrier="SymbolicOdeCarrier",
            residual_preservation_verified=True,
        )

        # Valid execution with LossLedger succeeds with D step (tape: C · E · E · C · R · Λ · D · I · T)
        engine_valid, tape_valid = pipeline.execute_admitted_dda_trace(
            include_symbolic_carrier=True,
            loss_ledger=valid_ledger,
            lce_licensed=True,
            prime001_receipt=receipt,
        )
        self.assertEqual(tape_valid, "C · E · E · C · R · Λ · D · I · T")

        # Failure 1: D without LossLedger routes to M · T (tape: C · E · E · C · R · Λ · M · T)
        engine_no_ledger, tape_no_ledger = pipeline.execute_admitted_dda_trace(
            include_symbolic_carrier=True,
            loss_ledger=None,
            lce_licensed=True,
            prime001_receipt=receipt,
        )
        self.assertEqual(tape_no_ledger, "C · E · E · C · R · Λ · M · T")

        # Failure 2: D with incomplete LossLedger routes to M · T
        incomplete_ledger = LossLedger()
        incomplete_ledger.add_entry(
            LossEntry(
                loss_id="model_family_underdeclared",
                source_anchor="span[58:100]",
                original_carrier="RabbitPrompt",
                current_carrier_status="active",
                discharge_status="unresolved",
            )
        )
        engine_inc_ledger, tape_inc_ledger = pipeline.execute_admitted_dda_trace(
            include_symbolic_carrier=True,
            loss_ledger=incomplete_ledger,
            lce_licensed=True,
            prime001_receipt=receipt,
        )
        self.assertEqual(tape_inc_ledger, "C · E · E · C · R · Λ · M · T")

    def test_rabbit_lambda_requires_lce_and_prime001_transport_receipt(self):
        """9. Verify Λ structural lift into SymbolicOdeCarrier requires LCE gates passed & Prime 001 transport receipt."""
        pipeline = RabbitIntakePipeline()

        valid_ledger = LossLedger()
        for lid in [
            "numeric_answer_uncomputed",
            "model_family_underdeclared",
            "initial_condition_r0_missing",
            "growth_rate_r_missing",
            "unit_policy_unresolved",
            "output_type_unresolved",
        ]:
            valid_ledger.add_entry(
                LossEntry(
                    loss_id=lid,
                    source_anchor="span[0:10]",
                    original_carrier="RabbitPrompt",
                    current_carrier_status="active",
                    discharge_status="unresolved",
                )
            )

        valid_receipt = Prime001TransportReceipt(
            receipt_id="rcpt_001",
            source_carrier="RabbitPrompt",
            target_carrier="SymbolicOdeCarrier",
            residual_preservation_verified=True,
        )

        # 1. Valid execution: Λ is emitted
        engine_ok, tape_ok = pipeline.execute_admitted_dda_trace(
            include_symbolic_carrier=True,
            loss_ledger=valid_ledger,
            lce_licensed=True,
            prime001_receipt=valid_receipt,
        )
        self.assertEqual(tape_ok, "C · E · E · C · R · Λ · D · I · T")

        # 2. Unlicensed LCE (lce_licensed=False) routes to M · T (tape: C · E · E · C · R · M · T)
        engine_unlicensed, tape_unlicensed = pipeline.execute_admitted_dda_trace(
            include_symbolic_carrier=True,
            loss_ledger=valid_ledger,
            lce_licensed=False,
            prime001_receipt=valid_receipt,
        )
        self.assertEqual(tape_unlicensed, "C · E · E · C · R · M · T")

        # 3. Missing Prime 001 receipt routes to M · T
        engine_no_receipt, tape_no_receipt = pipeline.execute_admitted_dda_trace(
            include_symbolic_carrier=True,
            loss_ledger=valid_ledger,
            lce_licensed=True,
            prime001_receipt=None,
        )
        self.assertEqual(tape_no_receipt, "C · E · E · C · R · M · T")

        # 4. Invalid Prime 001 receipt (residual preservation unverified) routes to M · T
        invalid_receipt = Prime001TransportReceipt(
            receipt_id="rcpt_bad",
            source_carrier="RabbitPrompt",
            target_carrier="SymbolicOdeCarrier",
            residual_preservation_verified=False,
        )
        engine_bad_receipt, tape_bad_receipt = pipeline.execute_admitted_dda_trace(
            include_symbolic_carrier=True,
            loss_ledger=valid_ledger,
            lce_licensed=True,
            prime001_receipt=invalid_receipt,
        )
        self.assertEqual(tape_bad_receipt, "C · E · E · C · R · M · T")

    def test_rabbit_cochain_lowering_refused_without_certificate(self):
        """10. Ensure Rabbit prompt's lexical/syntax/semantic lens stack is not silently treated as a cochain complex."""
        pipeline = RabbitIntakePipeline()
        packets = pipeline.build_diagnostic_packet_bundle()

        # 1. Intake pipeline produces diagnostic residual packets, NOT ObstructionDescentPacket
        for pkt in packets:
            self.assertIsInstance(pkt, DiagnosticResidualPacket)
            self.assertNotIsInstance(pkt, ObstructionDescentPacket)

        # 2. CochainLoweringCertificate without d0/d1/square-zero is not certified
        cert_uncertified = CochainLoweringCertificate(
            carrier_id="RabbitPrompt",
            has_declared_d0=False,
            has_declared_d1=False,
            cochain_square_zero_witness=False,
        )
        self.assertFalse(cert_uncertified.is_certified)

        # 3. Prime000Packet refusing unjustified cochain
        pkt_unjustified = Prime000Packet(
            domain="rabbit",
            carrier="RabbitPrompt",
            primitive_difference="delta_0",
            zero_rel="exact_eq",
            justify_cochain=False,
            cochain_square_zero=False,
            phi1=1.0,
            gamma2=0.0,
            observer="obs",
            witnesses=["w1"],
        )
        res1 = run_prime000(pkt_unjustified)
        self.assertEqual(res1["refused"], "MISSING_unjustified_cochain")

        # 4. Prime000Packet refusing non-square-zero cochain
        pkt_broken_sq = Prime000Packet(
            domain="rabbit",
            carrier="RabbitPrompt",
            primitive_difference="delta_0",
            zero_rel="exact_eq",
            justify_cochain=True,
            cochain_square_zero=False,
            phi1=1.0,
            gamma2=0.0,
            observer="obs",
            witnesses=["w1"],
        )
        res2 = run_prime000(pkt_broken_sq)
        self.assertEqual(res2["refused"], "COCHAIN_NOT_SQUARE_ZERO")


if __name__ == "__main__":
    unittest.main()
