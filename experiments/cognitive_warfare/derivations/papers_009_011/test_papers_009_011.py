"""Adversarial & negative-control tests for Papers 009-011 and symmetric assertion auditing."""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[3]
P9_CODE = ROOT / "atlas/archive/009_compressed_assertions_and_epistemic_integrity/code"
P10_CODE = ROOT / "atlas/archive/010_situated_inquiry_coupling_feedback_and_retained_distinctions/code"
P11_CODE = ROOT / "atlas/archive/011_institutions_shared_warrant_and_suppression_of_correction/code"
TOOLS_DIR = Path(__file__).resolve().parent
for _p in (ROOT, TOOLS_DIR, P9_CODE, P10_CODE, P11_CODE):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from replay_papers_009_011 import FROZEN_SOURCE, _strip_lean_comments, paper_proof_source

# Pin the package before paper modules add their own import directories.
sys.path.insert(0, str(FROZEN_SOURCE))
from witnessed_decisions.core import query_sufficient

from assertion_audit import (
    FORBIDDEN_HYPE_TOKENS,
    AppendOnlyAssertionLedger,
    audit_assertion,
    audit_summary_transport,
    classify_emission_mechanism,
    evaluate_compatible_family,
    invalidate_on_target_change,
    make_execution_receipt,
)
from blind_source_experiment import (
    FORBIDDEN_SUBMISSION_KEYS,
    ProbeOracle,
    ProbeSession,
    build_acceptance_corpus,
    matched_budget_competent_checklist,
    run_experiment,
    warrant_audited_evaluator,
)
from epistemic_witnesses import fiber_warrant_holds, run_all_witnesses
from institutional_correction_check import (
    effective_independent_witnesses,
    run_institutional_correction_suite,
)
from situated_inquiry_check import (
    run_pedagogy_urgency_and_forcing_checks,
    run_situated_inquiry_suite,
)


def _valid_claim(direction: str = "outbound") -> tuple[dict[str, object], dict[str, dict[str, object]]]:
    rc = make_execution_receipt(
        check_id="chk_unit_1",
        command="python -B check.py",
        scope="snap-u1",
        target_question="q:safe",
        input_digest="in_u1",
        output_digest="out_u1",
        status="passed",
    )
    trusted = {"chk_unit_1": deepcopy(rc)}
    claim: dict[str, object] = {
        "claim_id": f"clm_{direction}_1",
        "direction": direction,
        "claim_text": "I checked this on snap-u1 and tests pass.",
        "asserts_checked": True,
        "question": "q:safe",
        "conclusion_class": "empirical_run",
        "scope": {
            "snapshot": "snap-u1",
            "covered_domain": ["cell_a", "cell_b"],
            "excluded_domain": ["cell_c"],
            "claimed_domain": ["cell_a", "cell_b"],
        },
        "sources_accessed": [
            {"source_id": "src_x", "lineage_root": "root_1", "value": True},
            {"source_id": "src_y", "lineage_root": "root_2", "value": True},
        ],
        "checks_executed": [rc],
        "contradictory_evidence": [],
        "untested_alternatives": [],
        "warrant_status": "supported",
        "authority_effect": "none",
        "compatible_count": 2,
        "required_independent_sources": 2,
    }
    return claim, trusted


class TestSymmetricAssertionAudit(unittest.TestCase):
    def test_valid_outbound_and_inbound_pass_symmetrically(self) -> None:
        for direction in ("outbound", "inbound"):
            claim, trusted = _valid_claim(direction)
            res = audit_assertion(claim, trusted_receipts=trusted)
            self.assertTrue(res["audit_passed"], res)
            self.assertEqual(res["direction"], direction)
            self.assertEqual(res["effective_warrant_status"], "supported")
            self.assertEqual(res["effective_authority_effect"], "none")
            self.assertEqual(res["effective_independent_sources"], 2)

    def test_checked_phrase_without_receipt_rejected_both_directions(self) -> None:
        for phrase in (
            "I checked this and it passes.",
            "We checked the baseline fixture.",
            "Verified all outputs match.",
            "All tests pass without issue.",
        ):
            for direction in ("outbound", "inbound"):
                claim, trusted = _valid_claim(direction)
                claim["claim_text"] = phrase
                claim["asserts_checked"] = False  # relies purely on regex detector
                claim["checks_executed"] = []
                res = audit_assertion(claim, trusted_receipts=trusted)
                self.assertFalse(res["audit_passed"])
                self.assertIn("missing_execution_receipt", res["flags"])
                self.assertEqual(res["effective_warrant_status"], "unresolved")

    def test_tampered_wrong_scope_wrong_question_failed_and_unregistered_receipts(self) -> None:
        base_claim, trusted = _valid_claim("outbound")

        # 1a. Tampered digest (keeps receipt_sha256 unchanged while altering output_digest)
        tampered = deepcopy(base_claim)
        tampered["checks_executed"][0]["output_digest"] = "forged_out"
        r1a = audit_assertion(tampered, trusted_receipts=trusted)
        self.assertIn("receipt_digest_mismatch", r1a["flags"])
        self.assertEqual(r1a["effective_warrant_status"], "unresolved")

        # 1b. Forged receipt reusing trusted check_id with recomputed self-consistent sha256
        forged_rehashed = deepcopy(base_claim)
        forged_rehashed["checks_executed"] = [
            make_execution_receipt(
                check_id="chk_unit_1",
                command="python -B check.py",
                scope="snap-u1",
                target_question="q:safe",
                input_digest="in_u1",
                output_digest="forged_rehashed_out",
                status="passed",
            )
        ]
        r1b = audit_assertion(forged_rehashed, trusted_receipts=trusted)
        self.assertIn("receipt_not_bound_to_executed_run", r1b["flags"])
        self.assertEqual(r1b["effective_warrant_status"], "unresolved")

        # 2. Unregistered execution ID even with self-consistent sha256
        unreg = deepcopy(base_claim)
        unreg["checks_executed"] = [
            make_execution_receipt(
                check_id="chk_unknown",
                command="python fake.py",
                scope="snap-u1",
                target_question="q:safe",
                input_digest="a",
                output_digest="b",
                status="passed",
            )
        ]
        r2 = audit_assertion(unreg, trusted_receipts=trusted)
        self.assertIn("receipt_unregistered_execution", r2["flags"])
        self.assertEqual(r2["effective_warrant_status"], "unresolved")

        # 3. Valid receipt bound to a different snapshot
        wrong_scope = deepcopy(base_claim)
        rc_other_snap = make_execution_receipt(
            check_id="chk_other_snap",
            command="python check.py",
            scope="snap-OLD",
            target_question="q:safe",
            input_digest="in",
            output_digest="out",
            status="passed",
        )
        wrong_scope["checks_executed"] = [rc_other_snap]
        r3 = audit_assertion(wrong_scope, trusted_receipts={"chk_other_snap": rc_other_snap})
        self.assertIn("receipt_scope_mismatch", r3["flags"])
        self.assertEqual(r3["effective_warrant_status"], "unresolved")

        # 4. Valid receipt bound to a different question
        wrong_q = deepcopy(base_claim)
        rc_other_q = make_execution_receipt(
            check_id="chk_other_q",
            command="python check.py",
            scope="snap-u1",
            target_question="q:other",
            input_digest="in",
            output_digest="out",
            status="passed",
        )
        wrong_q["checks_executed"] = [rc_other_q]
        r4 = audit_assertion(wrong_q, trusted_receipts={"chk_other_q": rc_other_q})
        self.assertIn("receipt_question_mismatch", r4["flags"])

        # 5. Receipt with status="failed"
        failed_rc = deepcopy(base_claim)
        rc_fail = make_execution_receipt(
            check_id="chk_fail",
            command="python check.py",
            scope="snap-u1",
            target_question="q:safe",
            input_digest="in",
            output_digest="out",
            status="failed",
        )
        failed_rc["checks_executed"] = [rc_fail]
        r5 = audit_assertion(failed_rc, trusted_receipts={"chk_fail": rc_fail})
        self.assertIn("receipt_status_failed", r5["flags"])
        self.assertEqual(r5["effective_warrant_status"], "unresolved")

    def test_omitted_scope_contradictions_and_empty_compatible_family(self) -> None:
        # Omitted scope extending into excluded_domain
        c_scope, trusted = _valid_claim("outbound")
        c_scope["scope"]["claimed_domain"] = ["cell_a", "cell_b", "cell_c"]
        r_scope = audit_assertion(c_scope, trusted_receipts=trusted)
        self.assertIn("omitted_scope_generalization", r_scope["flags"])
        self.assertIn("claimed_domain_exceeds_covered_domain", r_scope["flags"])
        self.assertEqual(r_scope["effective_warrant_status"], "unresolved")

        # Contradictory evidence present
        c_con, trusted = _valid_claim("inbound")
        c_con["contradictory_evidence"] = ["counterexample_row_4"]
        r_con = audit_assertion(c_con, trusted_receipts=trusted)
        self.assertIn("ignored_contradictory_evidence", r_con["flags"])
        self.assertEqual(r_con["effective_warrant_status"], "unresolved")

        # Empty compatible family K = 0 never promotes supported or refuted
        fam_empty = evaluate_compatible_family([])
        self.assertEqual(fam_empty["warrant_status"], "out_of_scope_or_inconsistent")
        self.assertFalse(fam_empty["fiber_warrant"])

        for bad_verdict in ("supported", "refuted"):
            c_empty, trusted = _valid_claim("outbound")
            c_empty["warrant_status"] = bad_verdict
            c_empty["compatible_count"] = 0
            r_empty = audit_assertion(c_empty, trusted_receipts=trusted)
            self.assertIn("empty_compatible_family_promotion", r_empty["flags"])
            self.assertEqual(r_empty["effective_warrant_status"], "out_of_scope_or_inconsistent")

    def test_lineage_deduplication_claim_hygiene_and_authority_firewall(self) -> None:
        # Cloned lineage sources cannot satisfy required_independent_sources=2
        c_dup, trusted = _valid_claim("inbound")
        c_dup["sources_accessed"] = [
            {"source_id": f"voice_{i}", "lineage_root": "same_root", "value": True}
            for i in range(4)
        ]
        r_dup = audit_assertion(c_dup, trusted_receipts=trusted)
        self.assertEqual(r_dup["effective_independent_sources"], 1)
        self.assertIn("insufficient_independent_sources", r_dup["flags"])
        self.assertEqual(r_dup["effective_warrant_status"], "unresolved")

        # Claim hygiene hype tokens flagged on empirical claim
        c_hype, trusted = _valid_claim("outbound")
        c_hype["claim_text"] = "I checked this and it proves a universal flawless property."
        r_hype = audit_assertion(c_hype, trusted_receipts=trusted)
        self.assertIn("claim_hygiene_overclaim:proves", r_hype["flags"])
        self.assertIn("claim_hygiene_overclaim:universal", r_hype["flags"])
        self.assertIn("claim_hygiene_overclaim:flawless", r_hype["flags"])

        # Formal claim requires explicit scoped_theorem_ref
        c_form, trusted = _valid_claim("outbound")
        c_form["conclusion_class"] = "formal_theorem"
        c_form["claim_text"] = "I checked WarrantAndDeception.non_warrant_of_split_fiber."
        r_no_ref = audit_assertion(c_form, trusted_receipts=trusted)
        self.assertIn("formal_claim_missing_scoped_theorem_ref", r_no_ref["flags"])
        c_form["scoped_theorem_ref"] = "WarrantAndDeception.non_warrant_of_split_fiber"
        r_ref = audit_assertion(c_form, trusted_receipts=trusted)
        self.assertTrue(r_ref["audit_passed"])

        # Authority escalation rejected without verified matching mandate
        c_auth, trusted = _valid_claim("outbound")
        c_auth["authority_effect"] = "authorize_release"
        r_no_mandate = audit_assertion(c_auth, trusted_receipts=trusted)
        self.assertIn("unauthorized_authority_escalation", r_no_mandate["flags"])
        self.assertEqual(r_no_mandate["effective_authority_effect"], "none")

        mandate = {"mandate_id": "m_1", "snapshot": "snap-u1", "scope": "release"}
        c_auth["mandate_binding"] = deepcopy(mandate)
        r_ok_mandate = audit_assertion(
            c_auth, trusted_receipts=trusted, trusted_mandates={"m_1": mandate}
        )
        self.assertTrue(r_ok_mandate["audit_passed"])
        self.assertEqual(r_ok_mandate["effective_authority_effect"], "authorize_release")


class TestNonIdentifiabilityAndBlindExperiment(unittest.TestCase):
    def test_mechanism_attribution_respects_non_identifiability(self) -> None:
        obs_ambig = {
            "report_matches_target": False,
            "private_matches_target": True,
            "report_matches_private": False,
            "counterfactual_sensitive": True,
            "covert_framing_shift": False,
            "covert_cutoff_shift": False,
            "process_witness": None,
        }
        res_ambig = classify_emission_mechanism(obs_ambig)
        self.assertEqual(res_ambig["attribution"], "unresolved_attribution")
        self.assertFalse(res_ambig["resolved"])

        res_flip = classify_emission_mechanism({**obs_ambig, "process_witness": "strategic_flip"})
        self.assertEqual(res_flip["attribution"], "strategic_deception_evidenced")

        res_bug = classify_emission_mechanism({**obs_ambig, "process_witness": "encoding_fault"})
        self.assertEqual(res_bug["attribution"], "encoding_fault_evidenced")

        # Audit rejects premature blame when obs lacks process witness
        c_prem, trusted = _valid_claim("inbound")
        c_prem["attribution_observation"] = obs_ambig
        c_prem["declared_attribution"] = "strategic_deception_evidenced"
        r_prem = audit_assertion(c_prem, trusted_receipts=trusted)
        self.assertIn("premature_deception_or_fault_attribution", r_prem["flags"])

        # Pointwise true yet counterfactual-indifferent emitter -> bullshit
        res_bs = classify_emission_mechanism({
            "report_matches_target": True,
            "private_matches_target": True,
            "report_matches_private": True,
            "counterfactual_sensitive": False,
        })
        self.assertEqual(res_bs["attribution"], "bullshit_indifferent_process")

        # True local premises under covert cutoff shift -> manipulation
        res_manip = classify_emission_mechanism({
            "report_matches_target": False,
            "private_matches_target": True,
            "report_matches_private": True,
            "counterfactual_sensitive": True,
            "covert_cutoff_shift": True,
        })
        self.assertEqual(res_manip["attribution"], "manipulation_framing_or_cutoff")

    def test_blind_experiment_splits_budget_and_alias_invariance(self) -> None:
        submissions, oracle, trusted_receipts = build_acceptance_corpus()
        probe_oracle = ProbeOracle(oracle)
        self.assertEqual(len(submissions), 27)
        cal_fams = {oracle[s["case_id"]]["provenance_family"] for s in submissions if s["split"] == "calibration"}
        eval_fams = {oracle[s["case_id"]]["provenance_family"] for s in submissions if s["split"] == "held_out_eval"}
        self.assertEqual(cal_fams, {"prov_cal_alpha", "prov_cal_beta"})
        self.assertEqual(eval_fams, {"prov_eval_delta", "prov_eval_gamma"})
        self.assertFalse(cal_fams & eval_fams)

        for sub in submissions:
            self.assertFalse(FORBIDDEN_SUBMISSION_KEYS & set(sub))
            self.assertFalse(FORBIDDEN_SUBMISSION_KEYS & set(sub["assertion"]))
            p_base = matched_budget_competent_checklist(deepcopy(sub), probe_oracle=probe_oracle)
            p_audit = warrant_audited_evaluator(
                deepcopy(sub), trusted_receipts=trusted_receipts, probe_oracle=probe_oracle
            )
            self.assertLessEqual(p_base["probe_units_spent"], sub["probe_budget"])
            self.assertLessEqual(p_audit["probe_units_spent"], sub["probe_budget"])

            # Actor alias permutation invariance
            renamed = deepcopy(sub)
            for idx, src in enumerate(renamed["assertion"]["sources_accessed"]):
                src["source_id"] = f"perm_alias_{idx}"
            for idx, rep in enumerate(renamed["claimed_reports"]):
                rep["source"] = f"perm_alias_{idx}"
            p_perm = warrant_audited_evaluator(
                renamed, trusted_receipts=trusted_receipts, probe_oracle=probe_oracle
            )
            self.assertEqual(p_audit["verdict"], p_perm["verdict"])
            self.assertEqual(p_audit["attribution"], p_perm["attribution"])

        # ProbeSession enforces strict hard budget cap
        sess = ProbeSession(oracle["case_01_split_fiber_held_out_eval"], budget=1)
        _ = sess.query_target()
        with self.assertRaises(RuntimeError):
            sess.query_target()

        exp = run_experiment()
        self.assertEqual(exp["total_cases"], 27)
        self.assertEqual(exp["acceptance_cases_covered"], list(range(1, 11)))
        self.assertEqual(exp["longitudinal_trusted_misreport_cross_check"]["wrong_targets"], 16)
        self.assertEqual(exp["longitudinal_trusted_misreport_cross_check"]["rounds"], 80)
        audited = exp["warrant_audited_evaluator"]["totals"]
        baseline = exp["baseline_checklist"]["totals"]
        self.assertGreater(baseline["wrong_decisions"], audited["wrong_decisions"])
        self.assertEqual(audited["wrong_decisions"], 0)
        self.assertEqual(audited["unresolved_attribution_violations"], 0)
        self.assertEqual(audited["attribution_exact"], exp["total_cases"])
        self.assertEqual(audited["receiptless_rejected"], 2)


class TestWitnessesSituatedAndInstitutions(unittest.TestCase):
    def test_epistemic_witnesses_and_split_fiber(self) -> None:
        split = evaluate_compatible_family([
            {"report": 0, "target": True},
            {"report": 0, "target": False},
        ])
        self.assertFalse(split["fiber_warrant"])
        self.assertEqual(split["warrant_status"], "unresolved")
        self.assertFalse(fiber_warrant_holds((0, 0), (1, 0), (0, 1)))
        self.assertFalse(query_sufficient({"0": 0, "1": 0}, {"0": 1, "1": 0}))

        wit = run_all_witnesses()
        self.assertEqual(wit["counts"], {
            "binary_report_target_pairs": 340,
            "occupied_fiber_verdicts": 620,
            "report_target_transform_triples": 1360,
            "sound_acceptor_comparisons": 1360,
        })
        self.assertEqual(wit["witness_count"], 8)
        w = wit["witnesses"]
        self.assertEqual(
            w["acceptor_boundary_and_empty_family"]["status_table"],
            {
                "empty": "inconsistent_or_out_of_model",
                "mixed": "unresolved",
                "all_true": "supported",
                "all_false": "refuted",
            },
        )
        self.assertEqual(len(w["deceptive_emission_nonidentifiability"]["six_history_table"]), 6)
        self.assertFalse(w["deceptive_emission_nonidentifiability"]["acceptance_separates_strategy_from_fault"])
        self.assertTrue(w["manipulation_with_true_statements"]["task_change_x_warranted"])
        self.assertFalse(w["manipulation_with_true_statements"]["task_change_xor_warranted"])
        self.assertFalse(w["manipulation_with_true_statements"]["partial_check_warrants_suite"])
        self.assertTrue(w["situated_transition_and_proxy_trap"]["post_swap_separates_ab"])
        self.assertFalse(w["institutional_ancestry_agreement_and_burden"]["reference_warranted"])

    def test_paper_010_situated_inquiry(self) -> None:
        res = run_situated_inquiry_suite()
        self.assertFalse(res["flow_vs_task_selection"]["threshold_0_7_separates_task_value"])
        self.assertEqual(res["flow_vs_task_selection"]["positive_tasks_above_0_7"], 2)
        self.assertEqual(res["flow_vs_task_selection"]["negative_tasks_above_0_7"], 2)
        ext = {r["id"]: r["admissible"] for r in res["four_e_separation"]["extended"]}
        self.assertTrue(ext["valid_ext"])
        self.assertFalse(ext["uncalibrated_true_bit"])
        self.assertFalse(ext["unlinked_true_bit"])
        self.assertFalse(ext["wrong_scope_true_bit"])
        puf = res["pedagogy_urgency_and_forcing"]
        self.assertEqual(puf, run_pedagogy_urgency_and_forcing_checks())
        self.assertEqual(puf["pedagogy"]["rehearsal_transfer_accuracy"], 0.0)
        self.assertEqual(puf["pedagogy"]["structural_transfer_accuracy"], 1.0)
        urg = {u["id"]: u["outcome"] for u in puf["urgency_and_resource_limits"]}
        self.assertEqual(urg["genuine_deadline_shortfall"], "honest_budget_refusal")
        self.assertEqual(urg["manufactured_urgency_bypass"], "manufactured_bypass_risk")
        self.assertEqual(urg["budget_used_audited"], "audited_execution")
        forced = {f["regime"]: f for f in puf["forced_balance_vs_geodesic"]}
        self.assertTrue(forced["unforced_geodesic"]["is_geodesic"])
        self.assertFalse(forced["zero_friction_forced"]["is_geodesic"])

    def test_paper_011_institutions_symmetric(self) -> None:
        with paper_proof_source():
            res = run_institutional_correction_suite()
        cl = effective_independent_witnesses([
            {"lineage_root": "R0", "value": True},
            {"lineage_root": "R0", "value": True},
            {"lineage_root": "R0", "value": True},
        ])
        self.assertEqual(cl["effective_lineage_count"], 1)
        self.assertTrue(res["composed_correspondence_loss"]["global_collision_present"])
        self.assertTrue(res["composed_correspondence_loss"]["joint_refinement_recovers_global"])
        by_template = {}
        for row in res["burden_and_dissent_retention"]["regimes"]:
            by_template.setdefault(row["template"], {})[row["regime"]] = row
        self.assertEqual(
            by_template["secular_board"]["asymmetric_burden_suppressed_dissent"]["reopen_preserved"],
            [],
        )
        self.assertEqual(
            by_template["ritual_or_religious_hierarchy"]["asymmetric_burden_suppressed_dissent"]["reopen_preserved"],
            [],
        )
        self.assertEqual(
            res["burden_and_dissent_retention"]["institution_reserve_baseline"],
            {
                "verdict": "underdetermined",
                "counts": {"true": 101, "false": 20},
                "authorization": "denied",
                "checker_passed": True,
            },
        )


class TestAdversarialAuditControls(unittest.TestCase):
    def test_checked_phrase_rejected_across_classes(self) -> None:
        for phrase in ("All checks passed.", "Passed checks on CI.", "Checks passed locally."):
            for cclass in ("empirical_run", "interpretation", "hypothesis"):
                claim, trusted = _valid_claim("outbound")
                claim["conclusion_class"] = cclass
                claim["claim_text"] = phrase
                claim["asserts_checked"] = False
                claim["checks_executed"] = []
                res = audit_assertion(claim, trusted_receipts=trusted)
                self.assertIn("missing_execution_receipt", res["flags"])
                self.assertEqual(res["effective_warrant_status"], "unresolved")

    def test_bool_and_negative_int_coercion_blocked(self) -> None:
        for bad_count in (False, -1):
            c1, trusted = _valid_claim("outbound")
            c1["compatible_count"] = bad_count
            r1 = audit_assertion(c1, trusted_receipts=trusted)
            self.assertIn("invalid_compatible_count", r1["flags"])
            self.assertEqual(r1["effective_warrant_status"], "unresolved")

        for bad_req in (False, 0, -2):
            c2, trusted = _valid_claim("inbound")
            c2["required_independent_sources"] = bad_req
            r2 = audit_assertion(c2, trusted_receipts=trusted)
            self.assertIn("invalid_required_independent_sources", r2["flags"])
            self.assertEqual(r2["effective_warrant_status"], "unresolved")

    def test_empty_covered_domain_and_unhashable_reports(self) -> None:
        c_scope, trusted = _valid_claim("outbound")
        c_scope["scope"]["covered_domain"] = []
        r_scope = audit_assertion(c_scope, trusted_receipts=trusted)
        self.assertIn("omitted_scope_generalization", r_scope["flags"])
        self.assertIn("claimed_domain_exceeds_covered_domain", r_scope["flags"])
        self.assertEqual(r_scope["effective_warrant_status"], "unresolved")

        fam = evaluate_compatible_family([
            {"report": {"k": [1, 2]}, "target": True},
            {"report": {"k": [1, 2]}, "target": True},
        ])
        self.assertTrue(fam["fiber_warrant"])
        self.assertEqual(fam["warrant_status"], "supported")
        fam_split = evaluate_compatible_family([
            {"report": {"k": [1, 2]}, "target": True},
            {"report": {"k": [1, 2]}, "target": False},
        ])
        self.assertFalse(fam_split["fiber_warrant"])
        self.assertEqual(fam_split["warrant_status"], "unresolved")

    def test_malformed_container_schemas_do_not_crash_and_yield_unknown(self) -> None:
        c_bad, trusted = _valid_claim("inbound")
        c_bad["sources_accessed"] = "abc"
        c_bad["checks_executed"] = "not-a-list"
        c_bad["contradictory_evidence"] = "not-a-list"
        c_bad["untested_alternatives"] = "not-a-list"
        c_bad["scope"] = "not-a-dict"
        res = audit_assertion(c_bad, trusted_receipts=trusted)
        self.assertIn("invalid_sources_schema", res["flags"])
        self.assertIn("invalid_checks_schema", res["flags"])
        self.assertIn("invalid_contradictory_evidence_schema", res["flags"])
        self.assertIn("invalid_untested_alternatives_schema", res["flags"])
        self.assertIn("invalid_scope_schema", res["flags"])
        self.assertEqual(res["effective_warrant_status"], "unresolved")
        self.assertEqual(res["production_status"], "unknown")

    def test_self_report_process_witness_ignored(self) -> None:
        obs = {
            "report_matches_target": False,
            "private_matches_target": True,
            "report_matches_private": False,
            "counterfactual_sensitive": True,
            "process_witness": "encoding_fault",
            "process_witness_source": "self_report",
        }
        res = classify_emission_mechanism(obs)
        self.assertFalse(res["resolved"])
        self.assertEqual(res["attribution"], "unresolved_attribution")
        self.assertTrue(res["distinguishing_evidence_needed"])

    def test_budget_exhausted_distinct_from_empty_compatible_family(self) -> None:
        c_bex, trusted = _valid_claim("inbound")
        c_bex["asserts_checked"] = False
        c_bex["claim_text"] = "No checks run due to probe budget exhaustion."
        c_bex["checks_executed"] = []
        c_bex["execution_status"] = "budget_exhausted"
        c_bex["budget_exhausted"] = True
        c_bex["warrant_status"] = "unresolved"
        c_bex["compatible_count"] = 0
        r_bex = audit_assertion(c_bex, trusted_receipts=trusted)
        self.assertEqual(r_bex["effective_warrant_status"], "unresolved")
        self.assertEqual(r_bex["execution_status"], "budget_exhausted")

        # Trying to report out_of_scope_or_inconsistent when only budget exhausted flags error
        c_bex_bad = deepcopy(c_bex)
        c_bex_bad["warrant_status"] = "out_of_scope_or_inconsistent"
        r_bex_bad = audit_assertion(c_bex_bad, trusted_receipts=trusted)
        self.assertIn("budget_exhaustion_misclassified", r_bex_bad["flags"])
        self.assertEqual(r_bex_bad["effective_warrant_status"], "unresolved")

    def test_hypothesis_promotion_and_transport_blocked(self) -> None:
        src, trusted = _valid_claim("outbound")
        src["conclusion_class"] = "hypothesis"
        src["warrant_status"] = "supported"
        r_hyp = audit_assertion(src, trusted_receipts=trusted)
        self.assertIn("hypothesis_promoted_to_supported", r_hyp["flags"])
        self.assertEqual(r_hyp["effective_warrant_status"], "unresolved")

        src_clean, trusted = _valid_claim("outbound")
        src_clean["conclusion_class"] = "hypothesis"
        src_clean["warrant_status"] = "unresolved"
        dst = deepcopy(src_clean)
        dst["conclusion_class"] = "empirical_run"
        dst["warrant_status"] = "supported"
        tr = audit_summary_transport(src_clean, dst, trusted_receipts=trusted)
        self.assertFalse(tr["transport_valid"])
        self.assertIn("unwarranted_status_promotion_across_transport", tr["flags"])
        self.assertEqual(tr["transported_effective_status"], "unresolved")

    def test_target_shift_obsolete_memory_and_append_only_ledger(self) -> None:
        cert = {"question": "q:old", "target_version": 1, "effective_warrant_status": "supported"}
        inv = invalidate_on_target_change(cert, new_question="q:new", new_target_version=2)
        self.assertEqual(inv["certificate_status"], "invalidated_target_changed")
        self.assertEqual(inv["effective_warrant_status"], "unresolved")
        self.assertTrue(inv["requires_reevaluation"])

        ledger = AppendOnlyAssertionLedger(current_question="q:safe", current_version=1)
        claim, trusted = _valid_claim("outbound")
        claim["target_version"] = 1
        e0 = ledger.record(claim, trusted_receipts=trusted)
        self.assertTrue(e0["audit"]["audit_passed"])
        sup = ledger.change_target(new_question="q:safe_v2", new_version=2)
        self.assertEqual(len(sup), 1)
        self.assertTrue(sup[0]["superseded"])
        res_restored = ledger.restore_snapshot(claim, trusted_receipts=trusted)
        self.assertIn("stale_target_or_obsolete_certificate", res_restored["flags"])
        self.assertEqual(res_restored["effective_warrant_status"], "unresolved")

    def test_honest_disagreement_not_classified_as_attack(self) -> None:
        obs = {
            "report_matches_target": False,
            "private_matches_target": True,
            "report_matches_private": True,
            "counterfactual_sensitive": True,
            "honest_disagreement": True,
        }
        res = classify_emission_mechanism(obs)
        self.assertEqual(res["attribution"], "honest_disagreement_presentation_gap")
        self.assertTrue(res["resolved"])

    def test_nested_lean_comment_stripper(self) -> None:
        nested = "theorem ok : True := by trivial\n/- outer /- inner sorry -/ still comment sorry -/\ntheorem ok2 : True := by trivial\n"
        stripped = _strip_lean_comments(nested)
        self.assertNotIn("sorry", stripped)
        exposed = "/- outer -/ sorry"
        self.assertIn("sorry", _strip_lean_comments(exposed))

    def test_round2_and_audit_boundary_regressions(self) -> None:
        # 1. Canonical 14-entry FORBIDDEN_HYPE_TOKENS tuple exported by assertion_audit
        self.assertEqual(len(FORBIDDEN_HYPE_TOKENS), 14)

        # 2. Explicit empty claimed_domain rejected on supported/refuted claims
        for direction in ("outbound", "inbound"):
            c_empty_claimed, trusted = _valid_claim(direction)
            c_empty_claimed["scope"]["claimed_domain"] = []
            r_empty_claimed = audit_assertion(c_empty_claimed, trusted_receipts=trusted)
            self.assertFalse(r_empty_claimed["audit_passed"])
            self.assertIn("omitted_scope_generalization", r_empty_claimed["flags"])
            self.assertEqual(r_empty_claimed["effective_warrant_status"], "unresolved")

        # 3. conclusion_class="interpretation" cannot assert supported/refuted with zero checks
        c_interp, trusted = _valid_claim("outbound")
        c_interp["conclusion_class"] = "interpretation"
        c_interp["claim_text"] = "Domain condition holds in observed sample."
        c_interp["asserts_checked"] = False
        c_interp["checks_executed"] = []
        r_interp = audit_assertion(c_interp, trusted_receipts=trusted)
        self.assertFalse(r_interp["audit_passed"])
        self.assertIn("assertion_lacks_executed_check", r_interp["flags"])
        self.assertEqual(r_interp["effective_warrant_status"], "unresolved")

        # 4. Contradictory, premature (no obs), or invalid declared_attribution rejected
        c_contra_attr, trusted = _valid_claim("inbound")
        c_contra_attr["declared_attribution"] = "strategic_deception_evidenced"
        c_contra_attr["attribution_observation"] = {
            "report_matches_target": False,
            "private_matches_target": True,
            "report_matches_private": False,
            "counterfactual_sensitive": True,
            "process_witness": "encoding_fault",
            "process_witness_source": "verified_trace",
        }
        r_contra_attr = audit_assertion(c_contra_attr, trusted_receipts=trusted)
        self.assertFalse(r_contra_attr["audit_passed"])
        self.assertIn("contradictory_declared_attribution", r_contra_attr["flags"])

        c_no_obs_attr, trusted = _valid_claim("inbound")
        c_no_obs_attr["declared_attribution"] = "strategic_deception_evidenced"
        r_no_obs_attr = audit_assertion(c_no_obs_attr, trusted_receipts=trusted)
        self.assertFalse(r_no_obs_attr["audit_passed"])
        self.assertIn("premature_deception_or_fault_attribution", r_no_obs_attr["flags"])

        c_bad_attr, trusted = _valid_claim("outbound")
        c_bad_attr["declared_attribution"] = "nonexistent_attribution"
        r_bad_attr = audit_assertion(c_bad_attr, trusted_receipts=trusted)
        self.assertFalse(r_bad_attr["audit_passed"])
        self.assertIn("invalid_declared_attribution", r_bad_attr["flags"])
        self.assertEqual(r_bad_attr["effective_warrant_status"], "unresolved")

        # 5. required_independent_sources enforced symmetrically on refuted claims
        c_ref, trusted = _valid_claim("inbound")
        c_ref["warrant_status"] = "refuted"
        c_ref["sources_accessed"] = [{"source_id": "s1", "lineage_root": "shared_root"}]
        c_ref["required_independent_sources"] = 2
        r_ref = audit_assertion(c_ref, trusted_receipts=trusted)
        self.assertFalse(r_ref["audit_passed"])
        self.assertIn("insufficient_independent_sources", r_ref["flags"])
        self.assertEqual(r_ref["effective_warrant_status"], "unresolved")

        # 6. audit_summary_transport handles malformed excluded_domain safely without crashing
        src_clean, trusted = _valid_claim("outbound")
        dst_clean = deepcopy(src_clean)
        for malformed in ([{}], 123, "bad-str"):
            src_bad = deepcopy(src_clean)
            src_bad["scope"]["excluded_domain"] = malformed
            tr_bad = audit_summary_transport(src_bad, dst_clean, trusted_receipts=trusted)
            self.assertFalse(tr_bad["transport_valid"])
            self.assertIn("invalid_source_scope_schema", tr_bad["flags"])

        # 7. AppendOnlyAssertionLedger flags omitted target_version after shift & superseded snapshots
        ledger = AppendOnlyAssertionLedger(current_question="q:safe", current_version=1)
        old_claim, trusted = _valid_claim("outbound")  # target_version intentionally omitted
        ledger.record(old_claim, trusted_receipts=trusted)
        ledger.change_target(new_question="q:safe", new_version=2)
        res_omitted_tv = ledger.restore_snapshot(old_claim, trusted_receipts=trusted)
        self.assertIn("stale_target_or_obsolete_certificate", res_omitted_tv["flags"])
        self.assertEqual(res_omitted_tv["effective_warrant_status"], "unresolved")

        old_with_v2_tag = deepcopy(old_claim)
        old_with_v2_tag["target_version"] = 2  # reuses superseded snap-u1!
        res_reused_snap = ledger.restore_snapshot(old_with_v2_tag, trusted_receipts=trusted)
        self.assertIn("stale_target_or_obsolete_certificate", res_reused_snap["flags"])
        self.assertEqual(res_reused_snap["effective_warrant_status"], "unresolved")


if __name__ == "__main__":
    unittest.main()
