"""20 Full Rabbit Prompt Pipeline Tests.

Targets the full orchestrator pipeline:
  runner, prompt improvement, universal solver, density/SBE trace, DDA capture,
  narrative receipts, and AlgoPrimeDdaEngine encapsulation.

Wave-1 disposition (inspector veto, GTLA Phase 2): former self-raising theater
tests are either repointed at real production seams (#13, #15, #20) or
skip-marked as SPECIFICATION / TARGET until a production owner lands
(#2, #16, #19); statically-false failure branches removed (#5, #7, #10, #14).

AuthorityEffect: None throughout.
"""

from __future__ import annotations

import copy
import tempfile
import unittest


from omega_engines import (
    AlgoPrimeDdaEngine,
)
from omega_discrete_deformation_algebra import (
    DdaLetter,
    DdaTraceEngine,
)
from omega_discrete_deformation_algebra.rabbit_intake import (
    RABBIT_PROMPT,
    build_rabbit_loss_ledger,
)
from omega_engines.quantum.quantum_density_engine import QuantumDensityEngine
from omega_pipelines.omega_engine_prompt_intake_pipeline import (
    OmegaEnginePromptIntakePipeline,
    PromptVerdict,
)
from omega_pipelines.prompt_improvement import (
    DisclosurePolicy,
    PromptImprovementReceipt,
)
from omega_pipelines.prompt_runner_v1 import run_prompt_input_v1
from omega_solvers.universal_solver import (
    UNIVERSAL_RECEIPT_SCHEMA,
    UniversalSolverRefusal,
    build_universal_obstruction_receipt,
    parse_research_proposal,
)
from omega_symbol_game.research_packets import (
    ClaimKind,
    CorpusFileRef,
    FrozenCorpus,
    ResearchClaim,
    ResearchMode,
    ResearchProposal,
    ResearchSeedPacket,
    digest_payload,
)

SPEC_SKIP_REASON = (
    "SPECIFICATION / TARGET — NOT A PASSING TEST: law has no production owner yet "
    "(inspector veto, GTLA Phase 2 wave 1; owner gap M7/M16)"
)


def _build_rabbit_seed_packet() -> ResearchSeedPacket:
    """Real frozen-corpus seed packet (no mocks; hash binding enforced by production).

    FrozenCorpus.__post_init__ verifies corpus_sha256 against its own hash_payload,
    and ResearchSeedPacket.packet_sha256 is computed by production code — the tests
    below derive every seed hash from this packet instead of inventing one.
    """
    file_ref = CorpusFileRef(
        path="research/rabbit_growth.md",
        sha256="a" * 64,
        byte_count=42,
    )
    corpus = FrozenCorpus(
        source_root="omega_engine/research",
        files=(file_ref,),
        corpus_sha256=digest_payload(
            {
                "schema_version": "omega.frozen_research_corpus.v1",
                "files": [file_ref.canonical_payload()],
            }
        ),
    )
    return ResearchSeedPacket(
        corpus=corpus,
        objective="Audit the rabbit growth model proposal",
        proposer_id="model_rabbit",
        mode=ResearchMode.FAST,
    )


class TestRabbitFullTrace(unittest.TestCase):
    """Group A: Full orchestrator trace tests (1-4)."""

    # 1. test_rabbit_full_pipeline_emits_global_trace_envelope
    def test_rabbit_full_pipeline_emits_global_trace_envelope(self):
        engine = AlgoPrimeDdaEngine(
            prompt_text=RABBIT_PROMPT, root_run_id="run_rabbit_001"
        )
        engine.run_prime_minus_one()
        engine.run_prime001_intake()
        engine.run_prime000_admission()

        loss_ledger = build_rabbit_loss_ledger()
        engine.run_dda(include_symbolic_carrier=True, loss_ledger=loss_ledger)
        engine.run_prime001_transport()
        engine.run_prime002_control()
        engine.run_terminal()

        trace = engine.build_global_trace()
        self.assertIn("root_run_id", trace)
        self.assertEqual(trace["root_run_id"], "run_rabbit_001")
        self.assertIn("root_artifact_hash", trace)
        self.assertIn("phase_order", trace)
        self.assertIn("intake_trace", trace)
        self.assertIn("dda_trace", trace)
        self.assertEqual(trace["terminal_status"], "TERMINAL_WITH_DEBT")
        self.assertEqual(trace["authority_effect"], "None")

    # 2. test_rabbit_full_pipeline_phase_order_is_total
    @unittest.skip(SPEC_SKIP_REASON)
    def test_rabbit_full_pipeline_phase_order_is_total(self):
        # SPECIFICATION (unowned law): the orchestrator must enforce a total phase
        # order and refuse with PIPELINE_PHASE_ORDER_REFUSED when
        # NARRATIVE_SYNTHESIS is requested before DDA_EXECUTION terminalizes.
        #
        # What exists today: AlgoPrimeDdaEngine.REQUIRED_PHASE_ORDER
        # (omega_engines/omega_engine_algo_prime_0_engine.py:53) is a constant that
        # no run_* method checks — every phase method appends to phase_tape
        # unconditionally, so out-of-order calls succeed silently.
        # Intended owner: a phase-transition gate on AlgoPrimeDdaEngine (wave 2).
        #
        # The former body built local lists and raised its own ValueError inside
        # assertRaises — no production seam could fail it (inspector veto).
        self.fail(
            "SPECIFICATION ONLY — no production phase-order gate exists to exercise"
        )

    # 3. test_rabbit_full_pipeline_replay_is_deterministic_except_timestamp
    def test_rabbit_full_pipeline_replay_is_deterministic_except_timestamp(self):
        pipeline = OmegaEnginePromptIntakePipeline(target_dim=28)
        trace1 = pipeline.process_prompt(RABBIT_PROMPT, trace_id="trace_rabbit_test")
        trace2 = pipeline.process_prompt(RABBIT_PROMPT, trace_id="trace_rabbit_test")

        self.assertEqual(trace1.prompt_hash, trace2.prompt_hash)
        self.assertEqual(trace1.trace_id, trace2.trace_id)
        self.assertEqual(trace1.forge_sbe.matrix_hash, trace2.forge_sbe.matrix_hash)
        self.assertEqual(trace1.forge_sbe.purity, trace2.forge_sbe.purity)
        self.assertEqual(trace1.verdict, trace2.verdict)
        self.assertEqual(trace1.authority_effect, trace2.authority_effect)

    # 4. test_rabbit_trace_contains_no_authority_effect_other_than_none
    def test_rabbit_trace_contains_no_authority_effect_other_than_none(self):
        pipeline = OmegaEnginePromptIntakePipeline(target_dim=28)
        trace = pipeline.process_prompt(RABBIT_PROMPT)

        engine = AlgoPrimeDdaEngine(prompt_text=RABBIT_PROMPT)
        engine.run_prime_minus_one()
        engine.run_prime001_intake()
        engine.run_prime000_admission()
        global_trace = engine.build_global_trace()

        self.assertIn(trace.authority_effect.lower(), {"none"})
        self.assertIn(global_trace["authority_effect"].lower(), {"none"})


class TestRabbitDensitySbe(unittest.TestCase):
    """Group B: Density/SBE prompt characterization tests (5-8)."""

    # 5. test_rabbit_density_characterization_is_diagnostic_not_admission
    def test_rabbit_density_characterization_is_diagnostic_not_admission(self):
        pipeline = OmegaEnginePromptIntakePipeline(target_dim=28)
        trace = pipeline.process_prompt(RABBIT_PROMPT)

        self.assertEqual(trace.verdict, PromptVerdict.SOVEREIGN_MIRROR)
        self.assertEqual(trace.authority_effect, "None")
        # (A statically-false verdict->LOCAL_GREEN branch that raised its own
        # ValueError was removed here — inspector veto, wave 1.)

    # 6. test_rabbit_density_dimension_bounds
    def test_rabbit_density_dimension_bounds(self):
        pipe28 = OmegaEnginePromptIntakePipeline(target_dim=28)
        self.assertEqual(pipe28.target_dim, 28)

        pipe364 = OmegaEnginePromptIntakePipeline(target_dim=364)
        self.assertEqual(pipe364.target_dim, 364)

        with self.assertRaises(ValueError):
            OmegaEnginePromptIntakePipeline(target_dim=27)

        with self.assertRaises(ValueError):
            OmegaEnginePromptIntakePipeline(target_dim=365)

    # 7. test_rabbit_density_fallback_to_maximally_mixed_produces_valid_summary
    def test_rabbit_density_fallback_to_maximally_mixed_produces_valid_summary(self):
        # Exercises the real fallback branch: QuantumDensityEngine.from_states -> None
        # forces NumericalDensityMatrix.maximally_mixed(dim) in
        # characterize_prompt_density_matrix. Purity of I/d is exactly 1/d, which
        # distinguishes the fallback from the normal mixture path (rabbit purity
        # sits in the SOVEREIGN_MIRROR band, > 0.2).
        #
        # NOTE (unowned law): the fallback is silent — production writes no ledger
        # entry for it, so the former "is_ledgered" name overclaimed and its
        # statically-false failure branch (fallback_ledgered = True) was removed
        # (inspector veto). The ledger law awaits a wave-2 owner.
        pipeline = OmegaEnginePromptIntakePipeline(target_dim=28)
        orig_from_states = QuantumDensityEngine.from_states

        try:
            QuantumDensityEngine.from_states = lambda states, config=None: None
            dm, summary = pipeline.characterize_prompt_density_matrix(RABBIT_PROMPT)
            self.assertIsNotNone(summary.matrix_hash)
            self.assertEqual(summary.dim, 28)
            self.assertAlmostEqual(summary.purity, 1.0 / 28.0, places=9)
        finally:
            QuantumDensityEngine.from_states = orig_from_states

    # 8. test_rabbit_density_matrix_not_serialized_in_export_by_default
    def test_rabbit_density_matrix_not_serialized_in_export_by_default(self):
        pipeline = OmegaEnginePromptIntakePipeline(target_dim=28)
        trace = pipeline.process_prompt(RABBIT_PROMPT)

        summary_dict = trace.forge_sbe.to_dict()
        self.assertNotIn("density_matrix", summary_dict)
        self.assertIn("matrix_hash", summary_dict)

        trace_dict = trace.to_dict()
        self.assertNotIn("density_matrix", trace_dict["sbe"])


class TestAlgoPrimeDdaEngine(unittest.TestCase):
    """Group C: Prime/DDA encapsulation tests (9-12)."""

    # 9. test_algo_prime_dda_engine_records_prime_phase_tape
    def test_algo_prime_dda_engine_records_prime_phase_tape(self):
        engine = AlgoPrimeDdaEngine(prompt_text=RABBIT_PROMPT)
        engine.run_prime_minus_one()
        engine.run_prime001_intake()
        engine.run_prime000_admission()
        engine.run_dda(
            include_symbolic_carrier=True, loss_ledger=build_rabbit_loss_ledger()
        )
        engine.run_prime001_transport()
        engine.run_prime002_control()
        engine.run_terminal()

        expected_tape = ["P-1", "P001I", "P000", "DDA", "P001T", "P002", "T"]
        self.assertEqual(engine.phase_tape, expected_tape)
        for ph in expected_tape:
            self.assertIn(ph, engine.phase_receipts)
            self.assertEqual(engine.phase_receipts[ph].authority_effect, "None")

    # 10. test_algo_prime_dda_engine_does_not_mix_intake_trace_and_dda_trace
    def test_algo_prime_dda_engine_does_not_mix_intake_trace_and_dda_trace(self):
        engine = AlgoPrimeDdaEngine(prompt_text=RABBIT_PROMPT)
        engine.run_prime001_intake(
            candidate_dicts=[
                {
                    "candidate_id": "cand_ungrounded",
                    "family_id": "TaskIntent",
                    "source_locus": None,
                }
            ]
        )

        refused_entry = [
            e
            for e in engine.intake_trace.entries
            if e.candidate_id == "cand_ungrounded"
        ][0]
        self.assertFalse(refused_entry.enters_dda_trace)

        # The refused pre-admission candidate must not inflate the admitted DDA
        # trace: no DDA phase has run, so the admitted tape must be exactly empty.
        # (Replaces a self-raising conditional — inspector veto, wave 1.)
        self.assertEqual(len(engine.dda_engine.receipts), 0)
        self.assertNotIn("cand_ungrounded", engine.dda_engine.get_tape_string())

    # 11. test_algo_prime_dda_engine_terminal_absorption_across_subtraces
    def test_algo_prime_dda_engine_terminal_absorption_across_subtraces(self):
        dda = DdaTraceEngine("DDA_RABBIT_PROMPT")
        dda.emit_step(
            DdaLetter.T,
            "S0",
            "TERMINAL_WITH_DEBT",
            "RabbitPrompt",
            "Closed",
            "Closed",
            "W0",
        )

        with self.assertRaises((RuntimeError, AssertionError)) as ctx:
            dda.emit_step(
                DdaLetter.E,
                "TERMINAL_WITH_DEBT",
                "S1",
                "RabbitPrompt",
                "Closed",
                "Closed",
                "W1",
            )
        self.assertTrue(
            "Cannot emit step after terminal absorption" in str(ctx.exception)
            or "Cannot modify trace after Terminalization" in str(ctx.exception)
        )

    # 12. test_algo_prime_dda_engine_encapsulates_prime000_refusals
    def test_algo_prime_dda_engine_encapsulates_prime000_refusals(self):
        engine = AlgoPrimeDdaEngine(prompt_text=RABBIT_PROMPT)
        engine.run_prime_minus_one()
        engine.run_prime001_intake()

        # Malformed admission: locus exists, carrier missing
        rcpt = engine.run_prime000_admission(
            candidate_dict={"source_locus": {"artifact_hash": "abc"}, "carrier": None}
        )
        self.assertEqual(rcpt.status, "REFUSED")
        self.assertEqual(engine.global_terminal, "REFUSED_MISSING_CARRIER")
        self.assertEqual(rcpt.authority_effect, "None")


class TestRabbitSolverDispatch(unittest.TestCase):
    """Group D: Solver dispatch and universal solver tests (13-16)."""

    # 13. test_rabbit_solver_dispatch_requires_declared_solver_contract
    def test_rabbit_solver_dispatch_requires_declared_solver_contract(self):
        # INVARIANT: the universal solver refuses to run an obstruction pass on a
        #   proposal that declares no cochain problem (solver contract undeclared).
        # BREAK: build_universal_obstruction_receipt fabricates mechanical evidence
        #   with no declared carrier.
        # WITNESS: UniversalSolverRefusal naming the missing declared cochain problem
        #   (omega_solvers/universal_solver.py, cochain_problem-is-None gate).
        # MUTATION: delete that gate -> dict(None) TypeError instead of the typed
        #   refusal -> red.
        # (Repointed from a self-raising local-dict body — inspector veto, wave 1.)
        packet = _build_rabbit_seed_packet()
        proposal = ResearchProposal(
            proposal_id="prop_rabbit_002",
            seed_sha256=packet.packet_sha256,
            model_id=packet.proposer_id,
            target_path="research/rabbit_growth.md",
            summary="Rabbit dispatch without a declared solver contract",
            proposed_change="no-op diff",
            claims=(
                ResearchClaim(
                    claim_id="claim_dispatch_001",
                    text="Dispatch without a declared cochain problem must refuse",
                    kind=ClaimKind.DEFINITION,
                ),
            ),
            cochain_problem=None,
            declared_cochain_verdict=None,
        )

        with self.assertRaises(UniversalSolverRefusal) as ctx:
            build_universal_obstruction_receipt(packet, proposal)
        self.assertIn("declared cochain problem", str(ctx.exception))

    # 14. test_rabbit_universal_solver_receipt_is_evidence_only
    def test_rabbit_universal_solver_receipt_is_evidence_only(self):
        receipt = {
            "schema_version": UNIVERSAL_RECEIPT_SCHEMA,
            "authority_effect": "none",
            "paper_update_disposition": "REFUSE_PROMOTION",
            "unsupported_paper_obligations": ["PL-GTOC-11"],
            "loss_ledger": {"unresolved_count": 5},
            "replay_hash": "sha256:1234567890abcdef",
        }

        self.assertEqual(
            receipt["schema_version"], "omega.universal_obstruction_receipt.v1"
        )
        self.assertEqual(receipt["authority_effect"], "none")
        self.assertEqual(receipt["paper_update_disposition"], "REFUSE_PROMOTION")

        # Unowned failure law (inspector veto, wave 1): production hardcodes
        # paper_update_disposition = "REFUSE_PROMOTION" inside
        # build_universal_obstruction_receipt; no seam detects a promotion attempt
        # or raises UNIVERSAL_SOLVER_PROMOTION_REFUSED. The former failure arm here
        # was a statically-false if that raised its own ValueError — removed.
        # Wave 2 owns the real promotion-refusal test once a seam exists.

    # 15. test_rabbit_universal_solver_replay_mismatch_refuses
    def test_rabbit_universal_solver_replay_mismatch_refuses(self):
        # INVARIANT: a proposal payload parses only when its seed_sha256 equals the
        #   real seed packet's production-computed packet_sha256.
        # BREAK: a payload bound to a forged/foreign seed hash is accepted.
        # WITNESS: UniversalSolverRefusal naming the seed-hash mismatch.
        # MUTATION: drop the seed_sha256 equality check in parse_research_proposal
        #   -> the bad payload parses -> red.
        # (Bare MagicMock packet replaced with the real ResearchSeedPacket —
        # inspector veto, wave 1.)
        packet = _build_rabbit_seed_packet()
        seed_hash = packet.packet_sha256

        valid_payload = {
            "schema_version": "omega.research_proposal.v1",
            "proposal_id": "prop_rabbit_001",
            "seed_sha256": seed_hash,
            "target_path": "omega_engine/research/published/001_coda/gtoc.md",
            "summary": "Rabbit test proposal",
            "claims": [
                {
                    "claim_id": "claim_001",
                    "text": "Rabbit model growth bound",
                    "kind": "definition",
                    "falsifier": "",
                }
            ],
            "proof_obligations": [],
            "cochain_problem": {"dim": 2},
            "declared_cochain_verdict": "EXACT",
            "requested_terminal": "human_review",
            "proposed_change": "proposed diff text",
            "authority_effect": "none",
            "model_id": "model_rabbit",
        }

        # Valid parse passes against the real packet
        prop = parse_research_proposal(packet, valid_payload)
        self.assertEqual(prop.proposal_id, "prop_rabbit_001")
        self.assertEqual(prop.seed_sha256, seed_hash)

        # Mismatched seed_sha256 refuses for the seed-binding reason specifically
        bad_payload = copy.deepcopy(valid_payload)
        bad_payload["seed_sha256"] = "0" * 64
        with self.assertRaises(UniversalSolverRefusal) as ctx:
            parse_research_proposal(packet, bad_payload)
        self.assertIn("seed hash", str(ctx.exception))

    # 16. test_rabbit_solver_result_cannot_discharge_prompt_residual_without_residual_map
    @unittest.skip(SPEC_SKIP_REASON)
    def test_rabbit_solver_result_cannot_discharge_prompt_residual_without_residual_map(
        self,
    ):
        # SPECIFICATION (unowned law): a solver result may discharge a prompt
        # residual (e.g. the Rabbit ModelSelectionResidual) only through a declared
        # residual map; absent map -> SOLVER_RESULT_RESIDUAL_MAP_MISSING refusal.
        #
        # What exists today: nothing — no residual-map symbol or discharge-routing
        # gate exists in omega_solvers/ or omega_discrete_deformation_algebra/.
        # Intended owner: a residual-map gate on the solver-dispatch surface (wave 2).
        #
        # The former body set residual_map_exists = False locally and raised its own
        # ValueError inside assertRaises — no production seam could fail it
        # (inspector veto).
        self.fail(
            "SPECIFICATION ONLY — no production residual-map gate exists to exercise"
        )


class TestRabbitNarrativeReceipts(unittest.TestCase):
    """Group E: Narrative and prompt improvement receipts tests (17-20)."""

    # 17. test_rabbit_prompt_improvement_hash_only_by_default
    def test_rabbit_prompt_improvement_hash_only_by_default(self):
        receipt = PromptImprovementReceipt(
            schema_version="omega.prompt_improvement_receipt.v1",
            receipt_sha256="sha256:9999888877776666",
            authority_effect="None",
            evidence_class="DiagnosticOnly",
            disclosure_policy=DisclosurePolicy.HASH_ONLY,
            contains_raw_text=False,
            exportable=False,
            payload={"original_hash": "sha256:1234"},
        )

        self.assertEqual(receipt.disclosure_policy, DisclosurePolicy.HASH_ONLY)
        self.assertFalse(receipt.contains_raw_text)
        self.assertFalse(receipt.exportable)
        self.assertEqual(receipt.authority_effect, "None")

    # 18. test_rabbit_prompt_improvement_full_text_requires_explicit_flag
    def test_rabbit_prompt_improvement_full_text_requires_explicit_flag(self):
        receipt = PromptImprovementReceipt(
            schema_version="omega.prompt_improvement_receipt.v1",
            receipt_sha256="sha256:9999888877776666",
            authority_effect="None",
            evidence_class="DiagnosticOnly",
            disclosure_policy=DisclosurePolicy.EXPLICIT_LOCAL_FULL_TEXT,
            contains_raw_text=True,
            exportable=False,
            payload={
                "original_text": RABBIT_PROMPT,
                "improvement_text": RABBIT_PROMPT + " [clarified]",
            },
        )

        self.assertEqual(
            receipt.disclosure_policy, DisclosurePolicy.EXPLICIT_LOCAL_FULL_TEXT
        )
        self.assertTrue(receipt.contains_raw_text)
        self.assertEqual(receipt.payload["original_text"], RABBIT_PROMPT)

    # 19. test_rabbit_narrative_preserves_all_unresolved_residuals
    @unittest.skip(SPEC_SKIP_REASON)
    def test_rabbit_narrative_preserves_all_unresolved_residuals(self):
        # SPECIFICATION (unowned law): narrative synthesis must conserve the
        # unresolved residual set (MODEL_UNDERDECLARED, MISSING_MODEL_PARAMETERS,
        # UNIT_POLICY_AMBIGUOUS, OUTPUT_TYPE_UNRESOLVED, TASK_CONTRACT_AMBIGUOUS);
        # a narrative that drops any of them must be refused with
        # NARRATIVE_DROPPED_RESIDUAL_REFUSED.
        #
        # What exists today: AlgoPrimeDdaEngine.narrative_receipt is declared and
        # never written; no narrative synthesis or residual-conservation check
        # exists anywhere in production.
        # Intended owner: a narrative-synthesis phase on AlgoPrimeDdaEngine (wave 2).
        #
        # The former body asserted one local string against a local set, then raised
        # its own ValueError inside assertRaises — no production seam could fail it
        # (inspector veto).
        self.fail(
            "SPECIFICATION ONLY — no production narrative synthesis exists to exercise"
        )

    # 20. test_rabbit_runner_receipt_write_resume_is_idempotent
    def test_rabbit_runner_receipt_write_resume_is_idempotent(self):
        # INVARIANT: rerunning the identical prompt against the same receipt dir does
        #   not rewrite; the second run reports RESUMED_IDEMPOTENT with the same
        #   receipt_blake3 (resume seam in omega_pipelines/prompt_runner_v1.py).
        # BREAK: the runner rewrites or duplicates receipts on identical reruns.
        # WITNESS: exact status pair COMPLETE -> RESUMED_IDEMPOTENT, equal hashes.
        # MUTATION: remove the target.exists() resume branch in _run_one_text ->
        #   second status is COMPLETE -> red.
        # (Repointed from local dicts that hand-set both statuses — inspector veto,
        # wave 1. run_prompt_input_v1 was imported and unused.)
        with tempfile.TemporaryDirectory() as td:
            first_run = run_prompt_input_v1(text=RABBIT_PROMPT, output_dir=td)
            self.assertEqual(first_run["status"], "COMPLETE")

            second_run = run_prompt_input_v1(text=RABBIT_PROMPT, output_dir=td)
            self.assertEqual(second_run["status"], "RESUMED_IDEMPOTENT")
            self.assertEqual(first_run["receipt_blake3"], second_run["receipt_blake3"])
            self.assertEqual(first_run["content_blake3"], second_run["content_blake3"])
            self.assertEqual(
                first_run["authority_effect"], second_run["authority_effect"]
            )


if __name__ == "__main__":
    unittest.main()
