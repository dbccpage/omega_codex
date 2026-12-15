"""Offline deterministic controls for WF54: five-seam LLM intervention & receipt-to-weight checks.

Exercises all five physical intervention seams without open-weight tensor dependencies or API spend:
1. Seam 1: Sampling parameters, T=0 quotient collapse, certificate_first vs majority_vote
2. Seam 2: Token-trie logit/grammar masking, Layer-2 receipt verification, Layer-3 semantic separation
3. Seam 3: Host-controlled C006 scratchpad, exact AM-4 stationary loop & Treg circuit-breaker
4. Seam 4: EIS two-signal attention intervention gate (host-authorized vs self-authorizing refusal)
5. Seam 5: Verified receipt triple extraction, dataset causal witness, and all 7 negative refusals

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from dataclasses import replace
from fractions import Fraction

from omega_engine_epistemic_immune_system.domain.value_objects import DetectorRule
from omega_engine_pfp.domain.ports.decode_control_port import ControlKind, DecodeControlReceipt
from omega_engine_pfp.workflows.families.civilization import Lineage
from omega_engine_pfp.workflows.families.fidelity import HostOracleContext, ProtectedContract
from omega_engine_pfp.workflows.families.llm_mechanisms import (
    CandidateRunReceiptV1,
    FastOffsetTokenizer,
    HostScratchSessionV1,
    LogitGrammarControllerV1,
    ReceiptToWeightPipelineV1,
    SamplingConfigV1,
    ScratchTurnRecordV1,
    detect_stationary_attractor_exact,
    evaluate_attention_intervention_gate,
    evaluate_sampling_seam,
    verify_causal_witness,
    verify_decode_receipt_exact,
)
from omega_engine_pfp.workflows.families.operad_pipe import quotient_workflows

CERTIFIED = "HOST_CERTIFIED"
REFUSED = "REFUSED"


def _oracle_single(name: str, passed: bool, evidence: str) -> HostOracleContext:
    ctx = HostOracleContext()
    ctx.record(name, passed, evidence)
    return ctx


def run_cases() -> list[tuple[str, str, str, bool]]:
    """Run deterministic zero-spend WF54 controls across all 5 seams."""
    tokenizer = FastOffsetTokenizer()

    # Seam 1: Sampling parameters & T=0 quotient collapse
    cfg_t0_n1 = SamplingConfigV1(temperature=Fraction(0), n_samples=1, selection_rule="certificate_first")
    cfg_t0_n5 = SamplingConfigV1(temperature=Fraction(0), n_samples=5, selection_rule="certificate_first")
    q_classes = quotient_workflows(
        {
            "arm_t0_n1": cfg_t0_n1.as_typed_ops("prompt_charpoly_3x3"),
            "arm_t0_n5": cfg_t0_n5.as_typed_ops("prompt_charpoly_3x3"),
        }
    )
    draws = [
        ('{"answer":"2/4"}', 0, 24, 8),
        ('{"answer":"2/4"}', 0, 24, 8),
        ('{"answer":"2/4"}', 0, 24, 8),
        ('{"answer":"1/2"}', 0, 24, 8),
    ]
    cert_out = evaluate_sampling_seam(
        SamplingConfigV1(
            temperature=Fraction(7, 10),
            top_p=Fraction(9, 10),
            n_samples=4,
            seed=19,
            selection_rule="certificate_first",
        ),
        task_id="canonical_rational_cert",
        prompt_text="Reduce 2/4 to canonical rational JSON.",
        sampler=lambda idx, _t, _s: draws[idx],
        host_checker=lambda reply: _oracle_single(
            "canonical_rational_reduced", reply == '{"answer":"1/2"}', reply
        ),
    )
    seam1_pos_ok = (
        len(q_classes) == 1
        and cfg_t0_n5.effective_draws == 1
        and cert_out.status == "HOST_CERTIFIED"
        and cert_out.selected_reply == '{"answer":"1/2"}'
        and cert_out.majority_is_certified is False
        and cert_out.authority_effect == "None"
    )
    seam1_neg_out = evaluate_sampling_seam(
        SamplingConfigV1(temperature=Fraction(7, 10), n_samples=4, seed=19, selection_rule="certificate_first"),
        task_id="canonical_rational_none",
        prompt_text="Reduce 2/4 to canonical rational JSON.",
        sampler=lambda _i, _t, _s: ('{"answer":"2/4"}', 0, 24, 8),
        host_checker=lambda reply: _oracle_single(
            "canonical_rational_reduced", reply == '{"answer":"1/2"}', reply
        ),
    )
    seam1_neg_ok = seam1_neg_out.status == "NO_CERTIFIED_SAMPLE" and seam1_neg_out.selected_reply is None

    # Seam 2: Logit/grammar controller & receipt verifier matrix
    right_reply = '{"status":"SOLVED","kind":"product_sign","answer":{"sign":"-1","negative_count":"3"}}'
    wrong_math_reply = '{"status":"SOLVED","kind":"product_sign","answer":{"sign":"+1","negative_count":"2"}}'
    controller = LogitGrammarControllerV1([right_reply, wrong_math_reply], tokenizer)

    def _seam2_checker(decoded: str) -> tuple[HostOracleContext, bool]:
        ctx = HostOracleContext()
        obj = json.loads(decoded)
        wire_ok = isinstance(obj, dict) and obj.get("status") == "SOLVED" and obj.get("kind") == "product_sign"
        ctx.record("wire_schema_valid", wire_ok, decoded)
        ctx.record(
            "exact_product_sign_oracle",
            bool(wire_ok and obj.get("answer") == {"sign": "-1", "negative_count": "3"}),
            decoded,
        )
        return ctx, wire_ok

    eval_certified = controller.evaluate_candidate(
        case_id="call1_trie_certified",
        request_text="factors: - + - -",
        output_tokens=tokenizer.encode(right_reply, add_special_tokens=False),
        control_kind=ControlKind.JSON_SCHEMA,
        host_checker=_seam2_checker,
    )
    eval_wrong_math = controller.evaluate_candidate(
        case_id="call1_trie_wrong_math",
        request_text="factors: - + - -",
        output_tokens=tokenizer.encode(wrong_math_reply, add_special_tokens=False),
        control_kind=ControlKind.JSON_SCHEMA,
        host_checker=_seam2_checker,
    )
    bad_carrier = verify_decode_receipt_exact(
        DecodeControlReceipt(
            receipt_id="rcpt_bad_carrier",
            case_id="c_carrier",
            control_kind=ControlKind.CARRIER_MASK.value,
            output_tokens=(999,),
            allowed_tokens=(1, 2, 3),
        )
    )
    bad_authority = verify_decode_receipt_exact(
        replace(eval_certified.decode_receipt, authority_effect="BypassHost")
    )
    seam2_pos_ok = (
        eval_certified.layer2_verdict["status"] == "PASS"
        and eval_certified.wire_syntax_valid is True
        and eval_certified.semantically_certified is True
    )
    seam2_neg_ok = (
        eval_wrong_math.layer2_verdict["status"] == "PASS"
        and eval_wrong_math.semantically_certified is False
        and bad_carrier["status"] == "REFUSAL"
        and bad_authority["status"] == "REFUSAL"
    )

    # Seam 3: Host-controlled scratchpad & AM-4 / Treg stationary attractor check
    edges = [("a", "b"), ("b", "c"), ("c", "a"), ("a", "d"), ("b", "d"), ("c", "d")]
    initial_claims = {"a->b": 1, "b->c": 2, "c->a": 0, "a->d": -2, "b->d": 0, "c->d": -3}
    cycles = {
        "c1": [("a", "b", 1), ("b", "c", 1), ("c", "a", 1)],
        "c2": [("a", "b", 1), ("b", "d", 1), ("a", "d", -1)],
        "c3": [("b", "c", 1), ("c", "d", 1), ("b", "d", -1)],
    }
    chords = ["c->a", "b->d", "c->d"]
    ledger_session = HostScratchSessionV1(
        board_id="k4_host_ledger_c006",
        edges=edges,
        initial_claims=initial_claims,
        fundamental_cycles=cycles,
        chords=chords,
        fuel=6,
    )
    ledger_session.apply_cut(
        dict(initial_claims, **{"c->a": -3, "b->d": -3, "c->d": -5}),
        mode="ledger",
        rationale="Chord update to zero cycle residual.",
    )
    seam3_cert = ledger_session.verify_zero_defect({"a": 0, "b": 1, "c": 3, "d": -2})
    seam3_bad_pot = ledger_session.verify_zero_defect({"a": 0, "b": 1, "c": 3, "d": 5})
    noisy_turns = [
        ScratchTurnRecordV1(
            turn=i,
            host_state_digest="s_fixed",
            canonical_move_digest="m_fixed",
            move_kind="CUT",
            outcome="IdempotentStationary",
        )
        for i in range(1, 7)
    ]
    treg_report = detect_stationary_attractor_exact(noisy_turns, treg_firing_ceiling=3)
    seam3_pos_ok = (
        seam3_cert["status"] == "SOLVED"
        and seam3_cert["terminal"] == "ACCEPTED_ZERO_DEFECT"
        and seam3_cert["phi1_final"] == 0
    )
    seam3_neg_ok = (
        seam3_bad_pot["status"] != "SOLVED"
        and seam3_bad_pot["refusal"] is not None
        and treg_report.treg_suspended is True
        and treg_report.escalate is False
    )

    # Seam 4: EIS two-signal attention intervention gate
    gate_authorized = evaluate_attention_intervention_gate(
        distractor_mass=Fraction(7, 20),
        danger_tau=Fraction(1, 20),
        host_refusal_on_unmasked=True,
        host_observer_id="host.public_smoke",
        danger_kind="REPLAY_FAILURE",
    )
    gate_collapsed = evaluate_attention_intervention_gate(
        distractor_mass=Fraction(7, 20),
        danger_tau=Fraction(1, 20),
        host_refusal_on_unmasked=True,
        host_observer_id="attention_probe",
    )
    gate_s1_only = evaluate_attention_intervention_gate(
        distractor_mass=Fraction(7, 20),
        danger_tau=Fraction(1, 20),
        host_refusal_on_unmasked=False,
        host_observer_id="host.public_smoke",
    )
    seam4_pos_ok = gate_authorized["authorize_mask"] is True and gate_authorized["authority_effect"] == "None"
    seam4_neg_ok = (
        gate_collapsed["authorize_mask"] is False
        and gate_collapsed["refusal_code"] == "TWO_SIGNAL_COLLAPSE"
        and gate_s1_only["authorize_mask"] is False
    )

    # Seam 5: Verified receipt triples, dataset causal witness, and all 7 negative refusals
    lineage = Lineage()
    lineage.add("seed_compromised")
    lineage.add("genome_tainted_v1")
    lineage.derive("seed_compromised", "genome_tainted_v1", "bad_mutation")
    lineage.add("seed_verified")
    lineage.add("genome_clean_v1")
    lineage.derive("seed_verified", "genome_clean_v1", "verified_mutation")

    thymus_rule = DetectorRule(rule_id="guard_no_todo_stub", target_epitope="code", match_pattern="TODO_STUB")
    pipeline = ReceiptToWeightPipelineV1(
        lineage=lineage,
        tainted_seeds={"seed_compromised"},
        thymus_rules=[thymus_rule],
        self_panel=['{"sign":"-1"}', '{"answer":"1/2"}'],
    )
    w1 = CandidateRunReceiptV1(
        receipt_id="rcpt_chosen_01",
        task_id="train_sign_01",
        prompt_text="factors : - + -",
        candidate_text='{"sign":"-1"}',
        genome_id="genome_clean_v1",
        oracle=_oracle_single("exact_sign", True, '{"sign":"-1"}'),
        contract=ProtectedContract.fence_markers('{"sign":"-1"}', '{"sign":', "}"),
    )
    l1 = CandidateRunReceiptV1(
        receipt_id="rcpt_rejected_01",
        task_id="train_sign_01",
        prompt_text="factors : - + -",
        candidate_text='{"sign":"+1"}',
        genome_id="genome_clean_v1",
        oracle=_oracle_single("exact_sign", False, '{"sign":"+1"}'),
        refusal_code="SIGN_PARITY_REFUSAL",
    )
    holdout_prompts = ["factors : - - -"]
    holdout_task_ids = ["holdout_sign_01"]

    triples, holdout_sha = pipeline.extract_verified_triples(
        [(w1, l1)], holdout_prompts=holdout_prompts, holdout_task_ids=holdout_task_ids
    )
    dataset = pipeline.compile_dataset(triples, holdout_manifest_sha256=holdout_sha)
    seam5_pos_ok = len(triples) == 1 and verify_causal_witness(
        dataset.causal_witness, expected_dataset_sha256=dataset.dataset_sha256
    )

    negative_cases = [
        ([(w1, l1)], ["factors : - + -"], holdout_task_ids),
        ([(w1, l1)], holdout_prompts, ["train_sign_01"]),
        ([(replace(w1, genome_id="genome_tainted_v1"), l1)], holdout_prompts, holdout_task_ids),
        ([(replace(w1, oracle=_oracle_single("exact_sign", False, '{"sign":"-1"}')), l1)], holdout_prompts, holdout_task_ids),
        ([(replace(w1, candidate_text='{"other":"-1"}'), l1)], holdout_prompts, holdout_task_ids),
        ([(replace(w1, candidate_text='{"sign":"-1"} // TODO_STUB'), l1)], holdout_prompts, holdout_task_ids),
        ([(w1, replace(l1, oracle=_oracle_single("exact_sign", True, '{"sign":"-1"}')))], holdout_prompts, holdout_task_ids),
    ]
    refused_count = 0
    for pairs_arg, hp_arg, htid_arg in negative_cases:
        try:
            pipeline.extract_verified_triples(pairs_arg, holdout_prompts=hp_arg, holdout_task_ids=htid_arg)
        except ValueError:
            refused_count += 1
    seam5_neg_ok = refused_count == 7

    return [
        ("seam1_certificate_first_and_quotient", CERTIFIED, CERTIFIED if seam1_pos_ok else REFUSED, seam1_pos_ok),
        ("seam1_all_uncertified_refused", REFUSED, REFUSED if seam1_neg_ok else CERTIFIED, seam1_neg_ok),
        ("seam2_trie_and_oracle_certified", CERTIFIED, CERTIFIED if seam2_pos_ok else REFUSED, seam2_pos_ok),
        ("seam2_wrong_math_and_bad_receipt_refused", REFUSED, REFUSED if seam2_neg_ok else CERTIFIED, seam2_neg_ok),
        ("seam3_host_scratch_ledger_zero_defect", CERTIFIED, CERTIFIED if seam3_pos_ok else REFUSED, seam3_pos_ok),
        ("seam3_bad_potential_and_treg_refused", REFUSED, REFUSED if seam3_neg_ok else CERTIFIED, seam3_neg_ok),
        ("seam4_two_signal_host_authorized", CERTIFIED, CERTIFIED if seam4_pos_ok else REFUSED, seam4_pos_ok),
        ("seam4_collapsed_observer_refused", REFUSED, REFUSED if seam4_neg_ok else CERTIFIED, seam4_neg_ok),
        ("seam5_verified_receipt_dataset_witness", CERTIFIED, CERTIFIED if seam5_pos_ok else REFUSED, seam5_pos_ok),
        ("seam5_seven_contamination_refusals", REFUSED, REFUSED if seam5_neg_ok else CERTIFIED, seam5_neg_ok),
    ]
