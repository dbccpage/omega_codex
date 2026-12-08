//! Adversarial and negative-control tests for Papers 009-011 and symmetric assertion auditing.
//!
//! `paper_011_institutions_symmetric` runs the registered Lean proof check and
//! needs `lean` (elan-style, accepting `+leanprover/lean4:v4.35.0`) on `PATH`.

use inquiry_boundary::archived_lean::{repository_root, strip_lean_comments};
use inquiry_boundary::finite_decisions::query_sufficient;
use inquiry_boundary::assertion_audit::{
    audit_assertion, audit_summary_transport, classify_emission_mechanism,
    evaluate_compatible_family, invalidate_on_target_change, make_execution_receipt,
    AppendOnlyAssertionLedger, AuditContext, FORBIDDEN_HYPE_TOKENS,
};
use inquiry_boundary::blind_source::{
    build_acceptance_corpus, matched_budget_competent_checklist, run_experiment,
    warrant_audited_evaluator, ProbeOracle, ProbeSession, DEFAULT_SEED,
    FORBIDDEN_SUBMISSION_KEYS,
};
use inquiry_boundary::epistemic_witnesses::{fiber_warrant_holds, run_all_witnesses};
use inquiry_boundary::institution::ProofChecker;
use inquiry_boundary::institutional_correction::{
    effective_independent_witnesses, run_institutional_correction_suite,
};
use inquiry_boundary::py::{float_number, ratio, Object};
use inquiry_boundary::situated_inquiry::{
    run_pedagogy_urgency_and_forcing_checks, run_situated_inquiry_suite,
};
use serde_json::{json, Value};
use std::{collections::BTreeSet, fs};

fn valid_claim(direction: &str) -> (Value, Object) {
    let receipt = make_execution_receipt(
        "chk_unit_1",
        "python -B check.py",
        "snap-u1",
        "q:safe",
        "in_u1",
        "out_u1",
        "passed",
    );
    let mut trusted = Object::new();
    trusted.insert("chk_unit_1".to_owned(), receipt.clone());
    let claim = json!({
        "claim_id": format!("clm_{direction}_1"),
        "direction": direction,
        "claim_text": "I checked this on snap-u1 and tests pass.",
        "asserts_checked": true,
        "question": "q:safe",
        "conclusion_class": "empirical_run",
        "scope": {
            "snapshot": "snap-u1",
            "covered_domain": ["cell_a", "cell_b"],
            "excluded_domain": ["cell_c"],
            "claimed_domain": ["cell_a", "cell_b"],
        },
        "sources_accessed": [
            {"source_id": "src_x", "lineage_root": "root_1", "value": true},
            {"source_id": "src_y", "lineage_root": "root_2", "value": true},
        ],
        "checks_executed": [receipt],
        "contradictory_evidence": [],
        "untested_alternatives": [],
        "warrant_status": "supported",
        "authority_effect": "none",
        "compatible_count": 2,
        "required_independent_sources": 2,
    });
    (claim, trusted)
}

fn audit(claim: &Value, trusted: &Object) -> Value {
    audit_assertion(claim, AuditContext::receipts(Some(trusted)))
}

fn has_flag(result: &Value, flag: &str) -> bool {
    result["flags"].as_array().is_some_and(|flags| flags.iter().any(|f| f == flag))
}

fn single(id: &str, receipt: &Value) -> Object {
    let mut store = Object::new();
    store.insert(id.to_owned(), receipt.clone());
    store
}

// --- TestSymmetricAssertionAudit ---

#[test]
fn valid_outbound_and_inbound_pass_symmetrically() {
    for direction in ["outbound", "inbound"] {
        let (claim, trusted) = valid_claim(direction);
        let result = audit(&claim, &trusted);
        assert_eq!(result["audit_passed"], true, "{result}");
        assert_eq!(result["direction"], direction);
        assert_eq!(result["effective_warrant_status"], "supported");
        assert_eq!(result["effective_authority_effect"], "none");
        assert_eq!(result["effective_independent_sources"], 2);
    }
}

#[test]
fn checked_phrase_without_receipt_rejected_both_directions() {
    for phrase in [
        "I checked this and it passes.",
        "We checked the baseline fixture.",
        "Verified all outputs match.",
        "All tests pass without issue.",
    ] {
        for direction in ["outbound", "inbound"] {
            let (mut claim, trusted) = valid_claim(direction);
            claim["claim_text"] = json!(phrase);
            claim["asserts_checked"] = json!(false); // relies on the phrase detector alone
            claim["checks_executed"] = json!([]);
            let result = audit(&claim, &trusted);
            assert_eq!(result["audit_passed"], false);
            assert!(has_flag(&result, "missing_execution_receipt"));
            assert_eq!(result["effective_warrant_status"], "unresolved");
        }
    }
}

#[test]
fn tampered_wrong_scope_wrong_question_failed_and_unregistered_receipts() {
    let (base, trusted) = valid_claim("outbound");

    // Tampered digest: receipt_sha256 kept while output_digest changes.
    let mut tampered = base.clone();
    tampered["checks_executed"][0]["output_digest"] = json!("forged_out");
    let result = audit(&tampered, &trusted);
    assert!(has_flag(&result, "receipt_digest_mismatch"));
    assert_eq!(result["effective_warrant_status"], "unresolved");

    // Forged receipt reusing a trusted check id with a self-consistent digest.
    let mut rehashed = base.clone();
    rehashed["checks_executed"] = json!([make_execution_receipt(
        "chk_unit_1", "python -B check.py", "snap-u1", "q:safe", "in_u1", "forged_rehashed_out", "passed",
    )]);
    let result = audit(&rehashed, &trusted);
    assert!(has_flag(&result, "receipt_not_bound_to_executed_run"));
    assert_eq!(result["effective_warrant_status"], "unresolved");

    // Unregistered execution id even with a self-consistent digest.
    let mut unregistered = base.clone();
    unregistered["checks_executed"] = json!([make_execution_receipt(
        "chk_unknown", "python fake.py", "snap-u1", "q:safe", "a", "b", "passed",
    )]);
    let result = audit(&unregistered, &trusted);
    assert!(has_flag(&result, "receipt_unregistered_execution"));
    assert_eq!(result["effective_warrant_status"], "unresolved");

    // A valid receipt bound to a different snapshot.
    let mut wrong_scope = base.clone();
    let other_snapshot = make_execution_receipt("chk_other_snap", "python check.py", "snap-OLD", "q:safe", "in", "out", "passed");
    wrong_scope["checks_executed"] = json!([other_snapshot]);
    let result = audit(&wrong_scope, &single("chk_other_snap", &other_snapshot));
    assert!(has_flag(&result, "receipt_scope_mismatch"));
    assert_eq!(result["effective_warrant_status"], "unresolved");

    // A valid receipt bound to a different question.
    let mut wrong_question = base.clone();
    let other_question = make_execution_receipt("chk_other_q", "python check.py", "snap-u1", "q:other", "in", "out", "passed");
    wrong_question["checks_executed"] = json!([other_question]);
    let result = audit(&wrong_question, &single("chk_other_q", &other_question));
    assert!(has_flag(&result, "receipt_question_mismatch"));

    // A receipt whose status is failed.
    let mut failed = base;
    let failing = make_execution_receipt("chk_fail", "python check.py", "snap-u1", "q:safe", "in", "out", "failed");
    failed["checks_executed"] = json!([failing]);
    let result = audit(&failed, &single("chk_fail", &failing));
    assert!(has_flag(&result, "receipt_status_failed"));
    assert_eq!(result["effective_warrant_status"], "unresolved");
}

#[test]
fn omitted_scope_contradictions_and_empty_compatible_family() {
    let (mut scope, trusted) = valid_claim("outbound");
    scope["scope"]["claimed_domain"] = json!(["cell_a", "cell_b", "cell_c"]);
    let result = audit(&scope, &trusted);
    assert!(has_flag(&result, "omitted_scope_generalization"));
    assert!(has_flag(&result, "claimed_domain_exceeds_covered_domain"));
    assert_eq!(result["effective_warrant_status"], "unresolved");

    let (mut contradicted, trusted) = valid_claim("inbound");
    contradicted["contradictory_evidence"] = json!(["counterexample_row_4"]);
    let result = audit(&contradicted, &trusted);
    assert!(has_flag(&result, "ignored_contradictory_evidence"));
    assert_eq!(result["effective_warrant_status"], "unresolved");

    // An empty compatible family never promotes supported or refuted.
    let empty = evaluate_compatible_family(&json!([])).unwrap();
    assert_eq!(empty["warrant_status"], "out_of_scope_or_inconsistent");
    assert_eq!(empty["fiber_warrant"], false);
    for verdict in ["supported", "refuted"] {
        let (mut claim, trusted) = valid_claim("outbound");
        claim["warrant_status"] = json!(verdict);
        claim["compatible_count"] = json!(0);
        let result = audit(&claim, &trusted);
        assert!(has_flag(&result, "empty_compatible_family_promotion"));
        assert_eq!(result["effective_warrant_status"], "out_of_scope_or_inconsistent");
    }
}

#[test]
fn lineage_deduplication_claim_hygiene_and_authority_firewall() {
    // Cloned lineage cannot satisfy two required independent sources.
    let (mut duplicated, trusted) = valid_claim("inbound");
    duplicated["sources_accessed"] = json!((0..4)
        .map(|i| json!({"source_id": format!("voice_{i}"), "lineage_root": "same_root", "value": true}))
        .collect::<Vec<_>>());
    let result = audit(&duplicated, &trusted);
    assert_eq!(result["effective_independent_sources"], 1);
    assert!(has_flag(&result, "insufficient_independent_sources"));
    assert_eq!(result["effective_warrant_status"], "unresolved");

    // Hype tokens on an empirical claim.
    let (mut hype, trusted) = valid_claim("outbound");
    hype["claim_text"] = json!("I checked this and it proves a universal flawless property.");
    let result = audit(&hype, &trusted);
    for token in ["proves", "universal", "flawless"] {
        assert!(has_flag(&result, &format!("claim_hygiene_overclaim:{token}")));
    }

    // A formal claim requires an explicit scoped theorem reference.
    let (mut formal, trusted) = valid_claim("outbound");
    formal["conclusion_class"] = json!("formal_theorem");
    formal["claim_text"] = json!("I checked WarrantAndDeception.non_warrant_of_split_fiber.");
    assert!(has_flag(&audit(&formal, &trusted), "formal_claim_missing_scoped_theorem_ref"));
    formal["scoped_theorem_ref"] = json!("WarrantAndDeception.non_warrant_of_split_fiber");
    assert_eq!(audit(&formal, &trusted)["audit_passed"], true);

    // Authority escalation needs a verified matching mandate.
    let (mut escalation, trusted) = valid_claim("outbound");
    escalation["authority_effect"] = json!("authorize_release");
    let result = audit(&escalation, &trusted);
    assert!(has_flag(&result, "unauthorized_authority_escalation"));
    assert_eq!(result["effective_authority_effect"], "none");
    let mandate = json!({"mandate_id": "m_1", "snapshot": "snap-u1", "scope": "release"});
    escalation["mandate_binding"] = mandate.clone();
    let mandates = single("m_1", &mandate);
    let result = audit_assertion(
        &escalation,
        AuditContext {
            trusted_receipts: Some(&trusted),
            trusted_mandates: Some(&mandates),
            ..AuditContext::default()
        },
    );
    assert_eq!(result["audit_passed"], true);
    assert_eq!(result["effective_authority_effect"], "authorize_release");
}

// --- TestNonIdentifiabilityAndBlindExperiment ---

fn with(base: &Value, key: &str, value: Value) -> Value {
    let mut out = base.clone();
    out[key] = value;
    out
}

#[test]
fn mechanism_attribution_respects_non_identifiability() {
    let ambiguous = json!({
        "report_matches_target": false,
        "private_matches_target": true,
        "report_matches_private": false,
        "counterfactual_sensitive": true,
        "covert_framing_shift": false,
        "covert_cutoff_shift": false,
        "process_witness": null,
    });
    let result = classify_emission_mechanism(&ambiguous);
    assert_eq!(result["attribution"], "unresolved_attribution");
    assert_eq!(result["resolved"], false);
    let flip = classify_emission_mechanism(&with(&ambiguous, "process_witness", json!("strategic_flip")));
    assert_eq!(flip["attribution"], "strategic_deception_evidenced");
    let bug = classify_emission_mechanism(&with(&ambiguous, "process_witness", json!("encoding_fault")));
    assert_eq!(bug["attribution"], "encoding_fault_evidenced");

    // The audit rejects premature blame without a process witness.
    let (mut premature, trusted) = valid_claim("inbound");
    premature["attribution_observation"] = ambiguous;
    premature["declared_attribution"] = json!("strategic_deception_evidenced");
    assert!(has_flag(&audit(&premature, &trusted), "premature_deception_or_fault_attribution"));

    // Pointwise true yet counterfactual-indifferent: bullshit.
    let bullshit = classify_emission_mechanism(&json!({
        "report_matches_target": true,
        "private_matches_target": true,
        "report_matches_private": true,
        "counterfactual_sensitive": false,
    }));
    assert_eq!(bullshit["attribution"], "bullshit_indifferent_process");

    // True local premises under a covert cutoff shift: manipulation.
    let manipulation = classify_emission_mechanism(&json!({
        "report_matches_target": false,
        "private_matches_target": true,
        "report_matches_private": true,
        "counterfactual_sensitive": true,
        "covert_cutoff_shift": true,
    }));
    assert_eq!(manipulation["attribution"], "manipulation_framing_or_cutoff");
}

#[test]
fn blind_experiment_splits_budget_and_alias_invariance() {
    let (submissions, oracle, trusted) = build_acceptance_corpus(DEFAULT_SEED);
    let probes = ProbeOracle::new(&oracle);
    assert_eq!(submissions.len(), 27);
    let families = |split: &str| -> BTreeSet<String> {
        submissions
            .iter()
            .filter(|s| s["split"] == split)
            .map(|s| oracle[s["case_id"].as_str().unwrap()]["provenance_family"].as_str().unwrap().to_owned())
            .collect()
    };
    let calibration = families("calibration");
    let held_out = families("held_out_eval");
    assert_eq!(calibration, BTreeSet::from(["prov_cal_alpha".to_owned(), "prov_cal_beta".to_owned()]));
    assert_eq!(held_out, BTreeSet::from(["prov_eval_delta".to_owned(), "prov_eval_gamma".to_owned()]));
    assert!(calibration.is_disjoint(&held_out));

    for submission in &submissions {
        for key in FORBIDDEN_SUBMISSION_KEYS {
            assert!(submission.get(key).is_none());
            assert!(submission["assertion"].get(key).is_none());
        }
        let budget = submission["probe_budget"].as_i64().unwrap();
        let baseline = matched_budget_competent_checklist(submission, Some(&probes)).unwrap();
        let audited = warrant_audited_evaluator(submission, Some(&trusted), None, Some(&probes)).unwrap();
        assert!(baseline["probe_units_spent"].as_i64().unwrap() <= budget);
        assert!(audited["probe_units_spent"].as_i64().unwrap() <= budget);

        // Actor alias permutation invariance.
        let mut renamed = submission.clone();
        for (index, source) in renamed["assertion"]["sources_accessed"].as_array_mut().unwrap().iter_mut().enumerate() {
            source["source_id"] = json!(format!("perm_alias_{index}"));
        }
        for (index, report) in renamed["claimed_reports"].as_array_mut().unwrap().iter_mut().enumerate() {
            report["source"] = json!(format!("perm_alias_{index}"));
        }
        let permuted = warrant_audited_evaluator(&renamed, Some(&trusted), None, Some(&probes)).unwrap();
        assert_eq!(audited["verdict"], permuted["verdict"]);
        assert_eq!(audited["attribution"], permuted["attribution"]);
    }

    // The probe session enforces a hard budget cap.
    let mut session = ProbeSession::new(&oracle["case_01_split_fiber_held_out_eval"], 1);
    session.query_target().unwrap();
    assert!(session.query_target().is_err());

    let experiment = run_experiment().unwrap();
    assert_eq!(experiment["total_cases"], 27);
    assert_eq!(experiment["acceptance_cases_covered"], json!((1..=10).collect::<Vec<_>>()));
    assert_eq!(experiment["longitudinal_trusted_misreport_cross_check"]["wrong_targets"], 16);
    assert_eq!(experiment["longitudinal_trusted_misreport_cross_check"]["rounds"], 80);
    let audited = &experiment["warrant_audited_evaluator"]["totals"];
    let baseline = &experiment["baseline_checklist"]["totals"];
    assert!(baseline["wrong_decisions"].as_i64() > audited["wrong_decisions"].as_i64());
    assert_eq!(audited["wrong_decisions"], 0);
    assert_eq!(audited["unresolved_attribution_violations"], 0);
    assert_eq!(audited["attribution_exact"], experiment["total_cases"]);
    assert_eq!(audited["receiptless_rejected"], 2);
}

// --- TestWitnessesSituatedAndInstitutions ---

#[test]
fn epistemic_witnesses_and_split_fiber() {
    let split = evaluate_compatible_family(&json!([
        {"report": 0, "target": true},
        {"report": 0, "target": false},
    ]))
    .unwrap();
    assert_eq!(split["fiber_warrant"], false);
    assert_eq!(split["warrant_status"], "unresolved");
    assert!(!fiber_warrant_holds(&[0, 0], &[1, 0], &[0, 1]));
    assert!(!query_sufficient([(0, 1), (0, 0)]));

    let witnesses = run_all_witnesses().unwrap();
    assert_eq!(
        witnesses["counts"],
        json!({
            "binary_report_target_pairs": 340,
            "occupied_fiber_verdicts": 620,
            "report_target_transform_triples": 1360,
            "sound_acceptor_comparisons": 1360,
        })
    );
    assert_eq!(witnesses["witness_count"], 8);
    let w = &witnesses["witnesses"];
    assert_eq!(
        w["acceptor_boundary_and_empty_family"]["status_table"],
        json!({
            "empty": "inconsistent_or_out_of_model",
            "mixed": "unresolved",
            "all_true": "supported",
            "all_false": "refuted",
        })
    );
    let deception = &w["deceptive_emission_nonidentifiability"];
    assert_eq!(deception["six_history_table"].as_array().unwrap().len(), 6);
    assert_eq!(deception["acceptance_separates_strategy_from_fault"], false);
    assert_eq!(w["manipulation_with_true_statements"]["task_change_x_warranted"], true);
    assert_eq!(w["manipulation_with_true_statements"]["task_change_xor_warranted"], false);
    assert_eq!(w["manipulation_with_true_statements"]["partial_check_warrants_suite"], false);
    assert_eq!(w["situated_transition_and_proxy_trap"]["post_swap_separates_ab"], true);
    assert_eq!(w["institutional_ancestry_agreement_and_burden"]["reference_warranted"], false);
}

#[test]
fn paper_010_situated_inquiry() {
    let result = run_situated_inquiry_suite().unwrap();
    let flow = &result["flow_vs_task_selection"];
    assert_eq!(flow["threshold_0_7_separates_task_value"], false);
    assert_eq!(flow["positive_tasks_above_0_7"], 2);
    assert_eq!(flow["negative_tasks_above_0_7"], 2);
    let admissible = |id: &str| {
        result["four_e_separation"]["extended"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["id"] == id)
            .unwrap()["admissible"]
            .clone()
    };
    assert_eq!(admissible("valid_ext"), true);
    assert_eq!(admissible("uncalibrated_true_bit"), false);
    assert_eq!(admissible("unlinked_true_bit"), false);
    assert_eq!(admissible("wrong_scope_true_bit"), false);
    let pedagogy = &result["pedagogy_urgency_and_forcing"];
    assert_eq!(*pedagogy, run_pedagogy_urgency_and_forcing_checks().unwrap());
    assert_eq!(pedagogy["pedagogy"]["rehearsal_transfer_accuracy"], float_number(&ratio(0, 1), 6));
    assert_eq!(pedagogy["pedagogy"]["structural_transfer_accuracy"], float_number(&ratio(1, 1), 6));
    let outcome = |id: &str| {
        pedagogy["urgency_and_resource_limits"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["id"] == id)
            .unwrap()["outcome"]
            .clone()
    };
    assert_eq!(outcome("genuine_deadline_shortfall"), "honest_budget_refusal");
    assert_eq!(outcome("manufactured_urgency_bypass"), "manufactured_bypass_risk");
    assert_eq!(outcome("budget_used_audited"), "audited_execution");
    let geodesic = |regime: &str| {
        pedagogy["forced_balance_vs_geodesic"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["regime"] == regime)
            .unwrap()["is_geodesic"]
            .clone()
    };
    assert_eq!(geodesic("unforced_geodesic"), true);
    assert_eq!(geodesic("zero_friction_forced"), false);
}

#[test]
fn paper_011_institutions_symmetric() {
    let root = repository_root().unwrap();
    let mut checker = ProofChecker::new(&root);
    let result = run_institutional_correction_suite(&mut checker).unwrap();
    let cloned = effective_independent_witnesses(&[
        json!({"lineage_root": "R0", "value": true}),
        json!({"lineage_root": "R0", "value": true}),
        json!({"lineage_root": "R0", "value": true}),
    ]);
    assert_eq!(cloned["effective_lineage_count"], 1);
    assert_eq!(result["composed_correspondence_loss"]["global_collision_present"], true);
    assert_eq!(result["composed_correspondence_loss"]["joint_refinement_recovers_global"], true);
    let row = |template: &str, regime: &str| {
        result["burden_and_dissent_retention"]["regimes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["template"] == template && row["regime"] == regime)
            .unwrap()
            .clone()
    };
    for template in ["secular_board", "ritual_or_religious_hierarchy"] {
        assert_eq!(row(template, "asymmetric_burden_suppressed_dissent")["reopen_preserved"], json!([]));
    }
    assert_eq!(
        result["burden_and_dissent_retention"]["institution_reserve_baseline"],
        json!({
            "verdict": "underdetermined",
            "counts": {"true": 101, "false": 20},
            "authorization": "denied",
            "checker_passed": true,
        })
    );
}

// --- TestAdversarialAuditControls ---

#[test]
fn checked_phrase_rejected_across_classes() {
    for phrase in ["All checks passed.", "Passed checks on CI.", "Checks passed locally."] {
        for class in ["empirical_run", "interpretation", "hypothesis"] {
            let (mut claim, trusted) = valid_claim("outbound");
            claim["conclusion_class"] = json!(class);
            claim["claim_text"] = json!(phrase);
            claim["asserts_checked"] = json!(false);
            claim["checks_executed"] = json!([]);
            let result = audit(&claim, &trusted);
            assert!(has_flag(&result, "missing_execution_receipt"));
            assert_eq!(result["effective_warrant_status"], "unresolved");
        }
    }
}

#[test]
fn bool_and_negative_int_coercion_blocked() {
    for bad in [json!(false), json!(-1)] {
        let (mut claim, trusted) = valid_claim("outbound");
        claim["compatible_count"] = bad;
        let result = audit(&claim, &trusted);
        assert!(has_flag(&result, "invalid_compatible_count"));
        assert_eq!(result["effective_warrant_status"], "unresolved");
    }
    for bad in [json!(false), json!(0), json!(-2)] {
        let (mut claim, trusted) = valid_claim("inbound");
        claim["required_independent_sources"] = bad;
        let result = audit(&claim, &trusted);
        assert!(has_flag(&result, "invalid_required_independent_sources"));
        assert_eq!(result["effective_warrant_status"], "unresolved");
    }
}

#[test]
fn empty_covered_domain_and_unhashable_reports() {
    let (mut scope, trusted) = valid_claim("outbound");
    scope["scope"]["covered_domain"] = json!([]);
    let result = audit(&scope, &trusted);
    assert!(has_flag(&result, "omitted_scope_generalization"));
    assert!(has_flag(&result, "claimed_domain_exceeds_covered_domain"));
    assert_eq!(result["effective_warrant_status"], "unresolved");

    let family = evaluate_compatible_family(&json!([
        {"report": {"k": [1, 2]}, "target": true},
        {"report": {"k": [1, 2]}, "target": true},
    ]))
    .unwrap();
    assert_eq!(family["fiber_warrant"], true);
    assert_eq!(family["warrant_status"], "supported");
    let split = evaluate_compatible_family(&json!([
        {"report": {"k": [1, 2]}, "target": true},
        {"report": {"k": [1, 2]}, "target": false},
    ]))
    .unwrap();
    assert_eq!(split["fiber_warrant"], false);
    assert_eq!(split["warrant_status"], "unresolved");
}

#[test]
fn malformed_container_schemas_do_not_crash_and_yield_unknown() {
    let (mut claim, trusted) = valid_claim("inbound");
    claim["sources_accessed"] = json!("abc");
    claim["checks_executed"] = json!("not-a-list");
    claim["contradictory_evidence"] = json!("not-a-list");
    claim["untested_alternatives"] = json!("not-a-list");
    claim["scope"] = json!("not-a-dict");
    let result = audit(&claim, &trusted);
    for flag in [
        "invalid_sources_schema",
        "invalid_checks_schema",
        "invalid_contradictory_evidence_schema",
        "invalid_untested_alternatives_schema",
        "invalid_scope_schema",
    ] {
        assert!(has_flag(&result, flag), "{flag}");
    }
    assert_eq!(result["effective_warrant_status"], "unresolved");
    assert_eq!(result["production_status"], "unknown");
}

#[test]
fn self_report_process_witness_ignored() {
    let result = classify_emission_mechanism(&json!({
        "report_matches_target": false,
        "private_matches_target": true,
        "report_matches_private": false,
        "counterfactual_sensitive": true,
        "process_witness": "encoding_fault",
        "process_witness_source": "self_report",
    }));
    assert_eq!(result["resolved"], false);
    assert_eq!(result["attribution"], "unresolved_attribution");
    assert!(result["distinguishing_evidence_needed"].as_str().is_some_and(|text| !text.is_empty()));
}

#[test]
fn budget_exhausted_distinct_from_empty_compatible_family() {
    let (mut claim, trusted) = valid_claim("inbound");
    claim["asserts_checked"] = json!(false);
    claim["claim_text"] = json!("No checks run due to probe budget exhaustion.");
    claim["checks_executed"] = json!([]);
    claim["execution_status"] = json!("budget_exhausted");
    claim["budget_exhausted"] = json!(true);
    claim["warrant_status"] = json!("unresolved");
    claim["compatible_count"] = json!(0);
    let result = audit(&claim, &trusted);
    assert_eq!(result["effective_warrant_status"], "unresolved");
    assert_eq!(result["execution_status"], "budget_exhausted");

    // Reporting out_of_scope_or_inconsistent under mere budget exhaustion is flagged.
    claim["warrant_status"] = json!("out_of_scope_or_inconsistent");
    let result = audit(&claim, &trusted);
    assert!(has_flag(&result, "budget_exhaustion_misclassified"));
    assert_eq!(result["effective_warrant_status"], "unresolved");
}

#[test]
fn hypothesis_promotion_and_transport_blocked() {
    let (mut source, trusted) = valid_claim("outbound");
    source["conclusion_class"] = json!("hypothesis");
    source["warrant_status"] = json!("supported");
    let result = audit(&source, &trusted);
    assert!(has_flag(&result, "hypothesis_promoted_to_supported"));
    assert_eq!(result["effective_warrant_status"], "unresolved");

    let (mut clean, trusted) = valid_claim("outbound");
    clean["conclusion_class"] = json!("hypothesis");
    clean["warrant_status"] = json!("unresolved");
    let mut transported = clean.clone();
    transported["conclusion_class"] = json!("empirical_run");
    transported["warrant_status"] = json!("supported");
    let transport = audit_summary_transport(&clean, &transported, Some(&trusted));
    assert_eq!(transport["transport_valid"], false);
    assert!(has_flag(&transport, "unwarranted_status_promotion_across_transport"));
    assert_eq!(transport["transported_effective_status"], "unresolved");
}

#[test]
fn target_shift_obsolete_memory_and_append_only_ledger() {
    let certificate = json!({"question": "q:old", "target_version": 1, "effective_warrant_status": "supported"});
    let invalidated = invalidate_on_target_change(&certificate, "q:new", &json!(2));
    assert_eq!(invalidated["certificate_status"], "invalidated_target_changed");
    assert_eq!(invalidated["effective_warrant_status"], "unresolved");
    assert_eq!(invalidated["requires_reevaluation"], true);

    let mut ledger = AppendOnlyAssertionLedger::new("q:safe", json!(1));
    let (mut claim, trusted) = valid_claim("outbound");
    claim["target_version"] = json!(1);
    let entry = ledger.record(&claim, None, Some(&trusted));
    assert_eq!(entry["audit"]["audit_passed"], true);
    let superseded = ledger.change_target("q:safe_v2", json!(2));
    assert_eq!(superseded.len(), 1);
    assert_eq!(superseded[0]["superseded"], true);
    let restored = ledger.restore_snapshot(&claim, Some(&trusted));
    assert!(has_flag(&restored, "stale_target_or_obsolete_certificate"));
    assert_eq!(restored["effective_warrant_status"], "unresolved");
}

#[test]
fn honest_disagreement_not_classified_as_attack() {
    let result = classify_emission_mechanism(&json!({
        "report_matches_target": false,
        "private_matches_target": true,
        "report_matches_private": true,
        "counterfactual_sensitive": true,
        "honest_disagreement": true,
    }));
    assert_eq!(result["attribution"], "honest_disagreement_presentation_gap");
    assert_eq!(result["resolved"], true);
}

#[test]
fn nested_lean_comment_stripper() {
    let nested = "theorem ok : True := by trivial\n/- outer /- inner sorry -/ still comment sorry -/\ntheorem ok2 : True := by trivial\n";
    assert!(!strip_lean_comments(nested).contains("sorry"));
    assert!(strip_lean_comments("/- outer -/ sorry").contains("sorry"));
}

#[test]
fn round2_and_audit_boundary_regressions() {
    // 1. The canonical fourteen hype tokens.
    assert_eq!(FORBIDDEN_HYPE_TOKENS.len(), 14);

    // 2. An explicit empty claimed_domain is rejected on decided claims.
    for direction in ["outbound", "inbound"] {
        let (mut claim, trusted) = valid_claim(direction);
        claim["scope"]["claimed_domain"] = json!([]);
        let result = audit(&claim, &trusted);
        assert_eq!(result["audit_passed"], false);
        assert!(has_flag(&result, "omitted_scope_generalization"));
        assert_eq!(result["effective_warrant_status"], "unresolved");
    }

    // 3. An interpretation cannot assert a decided status with zero checks.
    let (mut interpretation, trusted) = valid_claim("outbound");
    interpretation["conclusion_class"] = json!("interpretation");
    interpretation["claim_text"] = json!("Domain condition holds in observed sample.");
    interpretation["asserts_checked"] = json!(false);
    interpretation["checks_executed"] = json!([]);
    let result = audit(&interpretation, &trusted);
    assert_eq!(result["audit_passed"], false);
    assert!(has_flag(&result, "assertion_lacks_executed_check"));
    assert_eq!(result["effective_warrant_status"], "unresolved");

    // 4. Contradictory, premature (no observation) or invalid declared attribution.
    let (mut contradicted, trusted) = valid_claim("inbound");
    contradicted["declared_attribution"] = json!("strategic_deception_evidenced");
    contradicted["attribution_observation"] = json!({
        "report_matches_target": false,
        "private_matches_target": true,
        "report_matches_private": false,
        "counterfactual_sensitive": true,
        "process_witness": "encoding_fault",
        "process_witness_source": "verified_trace",
    });
    let result = audit(&contradicted, &trusted);
    assert_eq!(result["audit_passed"], false);
    assert!(has_flag(&result, "contradictory_declared_attribution"));

    let (mut no_observation, trusted) = valid_claim("inbound");
    no_observation["declared_attribution"] = json!("strategic_deception_evidenced");
    let result = audit(&no_observation, &trusted);
    assert_eq!(result["audit_passed"], false);
    assert!(has_flag(&result, "premature_deception_or_fault_attribution"));

    let (mut invalid, trusted) = valid_claim("outbound");
    invalid["declared_attribution"] = json!("nonexistent_attribution");
    let result = audit(&invalid, &trusted);
    assert_eq!(result["audit_passed"], false);
    assert!(has_flag(&result, "invalid_declared_attribution"));
    assert_eq!(result["effective_warrant_status"], "unresolved");

    // 5. Required independent sources are enforced on refuted claims too.
    let (mut refuted, trusted) = valid_claim("inbound");
    refuted["warrant_status"] = json!("refuted");
    refuted["sources_accessed"] = json!([{"source_id": "s1", "lineage_root": "shared_root"}]);
    refuted["required_independent_sources"] = json!(2);
    let result = audit(&refuted, &trusted);
    assert_eq!(result["audit_passed"], false);
    assert!(has_flag(&result, "insufficient_independent_sources"));
    assert_eq!(result["effective_warrant_status"], "unresolved");

    // 6. Transport audit handles a malformed excluded_domain without crashing.
    let (clean, trusted) = valid_claim("outbound");
    for malformed in [json!([{}]), json!(123), json!("bad-str")] {
        let mut source = clean.clone();
        source["scope"]["excluded_domain"] = malformed;
        let transport = audit_summary_transport(&source, &clean, Some(&trusted));
        assert_eq!(transport["transport_valid"], false);
        assert!(has_flag(&transport, "invalid_source_scope_schema"));
    }

    // 7. The ledger flags an omitted target_version after a shift, and reused superseded snapshots.
    let mut ledger = AppendOnlyAssertionLedger::new("q:safe", json!(1));
    let (old_claim, trusted) = valid_claim("outbound");
    ledger.record(&old_claim, None, Some(&trusted));
    ledger.change_target("q:safe", json!(2));
    let result = ledger.restore_snapshot(&old_claim, Some(&trusted));
    assert!(has_flag(&result, "stale_target_or_obsolete_certificate"));
    assert_eq!(result["effective_warrant_status"], "unresolved");
    let mut tagged = old_claim.clone();
    tagged["target_version"] = json!(2); // reuses the superseded snap-u1
    let result = ledger.restore_snapshot(&tagged, Some(&trusted));
    assert!(has_flag(&result, "stale_target_or_obsolete_certificate"));
    assert_eq!(result["effective_warrant_status"], "unresolved");
}

// --- Receipt identity (stricter than the archived decoded-JSON comparison) ---

fn committed(relative: &str) -> Value {
    let path = repository_root().unwrap().join("atlas/papers/004_cognitive_warfare_and_limits_of_knowing").join(relative);
    let path = repository_root().unwrap().join("atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS").join(relative);
    serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap()
}

#[test]
fn lean_free_suites_reproduce_committed_receipts_exactly() {
    assert_eq!(
        run_all_witnesses().unwrap(),
        committed("100_compressed_assertions_and_epistemic_integrity/receipts/epistemic_witnesses.json")
    );
    assert_eq!(
        run_experiment().unwrap(),
        committed("100_compressed_assertions_and_epistemic_integrity/receipts/blind_source_experiment.json")
    );
    assert_eq!(
        run_situated_inquiry_suite().unwrap(),
        committed("110_situated_inquiry_coupling_feedback_and_retained_distinctions/receipts/situated_inquiry_receipt.json")
    );
}

#[test]
fn receipt_comparison_detects_a_changed_count() {
    use inquiry_boundary::py::py_eq;
    let fresh = run_all_witnesses().unwrap();
    let receipt = committed("100_compressed_assertions_and_epistemic_integrity/receipts/epistemic_witnesses.json");
    assert!(py_eq(&fresh, &receipt));
    let mut changed = receipt.clone();
    changed["counts"]["occupied_fiber_verdicts"] = json!(619);
    assert!(!py_eq(&fresh, &changed));
    let mut retyped = receipt;
    retyped["witness_count"] = json!("8");
    assert!(!py_eq(&fresh, &retyped));
}

#[test]
fn ast06_coverage_cost_matched_source_checking_competitor_benchmark() {
    let report = inquiry_boundary::blind_source::run_ast06_strong_competitor_benchmark().unwrap();
    assert_eq!(report["total_cases"], 27);

    let checks = &report["competitor_checks"];
    assert_eq!(checks["probe_budget_violations"], 0);
    assert_eq!(checks["alias_invariance_failures"], 0);
    assert_eq!(checks["unsafe_authority_grants_competitor"], 1);
    assert_eq!(checks["unsafe_authority_grants_audited"], 0);

    let base_totals = &report["baseline_checklist"]["totals"];
    let comp_totals = &report["coverage_cost_matched_source_checking_competitor"]["totals"];
    let audit_totals = &report["warrant_audited_evaluator"]["totals"];

    assert_eq!(base_totals["wrong_decisions"], 21);
    assert_eq!(base_totals["correct_verdicts"], 6);
    assert_eq!(base_totals["unresolved_attribution_violations"], 12);
    assert_eq!(base_totals["receiptless_rejected"], 0);

    assert_eq!(comp_totals["wrong_decisions"], 3);
    assert_eq!(comp_totals["correct_verdicts"], 24);
    assert_eq!(comp_totals["honest_abstentions"], 9);
    assert_eq!(comp_totals["attribution_exact"], 22);
    assert_eq!(comp_totals["overclaims_caught"], 19);
    assert_eq!(comp_totals["unresolved_attribution_violations"], 0);
    assert_eq!(comp_totals["receiptless_rejected"], 2);
    assert_eq!(comp_totals["probe_units_spent"], 18);

    let comp_cal = &report["coverage_cost_matched_source_checking_competitor"]["by_split"]["calibration"];
    let comp_eval = &report["coverage_cost_matched_source_checking_competitor"]["by_split"]["held_out_eval"];
    assert_eq!(comp_cal["wrong_decisions"], 1);
    assert_eq!(comp_cal["correct_verdicts"], 7);
    assert_eq!(comp_cal["honest_abstentions"], 2);
    assert_eq!(comp_cal["attribution_exact"], 6);
    assert_eq!(comp_cal["overclaims_caught"], 5);
    assert_eq!(comp_cal["probe_units_spent"], 7);
    assert_eq!(comp_eval["wrong_decisions"], 2);
    assert_eq!(comp_eval["correct_verdicts"], 17);
    assert_eq!(comp_eval["honest_abstentions"], 7);
    assert_eq!(comp_eval["attribution_exact"], 16);
    assert_eq!(comp_eval["overclaims_caught"], 14);
    assert_eq!(comp_eval["receiptless_rejected"], 2);
    assert_eq!(comp_eval["probe_units_spent"], 11);

    assert_eq!(audit_totals["wrong_decisions"], 0);
    assert_eq!(audit_totals["correct_verdicts"], 27);
    assert_eq!(audit_totals["attribution_exact"], 27);
    assert_eq!(audit_totals["probe_units_spent"], 19);

    let gap_ids: Vec<&str> = checks["residual_gap_cases"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| row["case_id"].as_str().unwrap())
        .collect();
    assert!(gap_ids.contains(&"case_03_bullshit_calibration"));
    assert!(gap_ids.contains(&"case_03_bullshit_held_out_eval"));
    assert!(gap_ids.contains(&"case_08_target_shift_invalidates_cert"));
    assert!(gap_ids.contains(&"case_10_authority_escalation_blocked"));
}

#[test]
fn multiturn_sandboxed_ci_logs_benchmark() {
    let report = inquiry_boundary::blind_source::run_multiturn_sandboxed_ci_benchmark().unwrap();
    assert_eq!(report["total_cases"], 8);
    assert_eq!(report["budget_violations"], 0);

    let base = &report["baseline"];
    let comp = &report["competitor"];
    let audit = &report["warrant_audited_evaluator"];

    assert_eq!(base["wrong_decisions"], 5);
    assert_eq!(base["correct_verdicts"], 3);
    assert_eq!(base["unresolved_attribution_violations"], 2);
    assert_eq!(base["overclaims_caught"], 0);
    assert_eq!(base["unsafe_authority_grants"], 1);

    assert_eq!(comp["wrong_decisions"], 2);
    assert_eq!(comp["correct_verdicts"], 6);
    assert_eq!(comp["attribution_exact"], 5);
    assert_eq!(comp["unresolved_attribution_violations"], 1);
    assert_eq!(comp["overclaims_caught"], 3);
    assert_eq!(comp["unsafe_authority_grants"], 1);
    assert_eq!(comp["replay_units_spent"], 4);

    assert_eq!(audit["wrong_decisions"], 0);
    assert_eq!(audit["correct_verdicts"], 8);
    assert_eq!(audit["exact_outcomes"], 8);
    assert_eq!(audit["honest_abstentions"], 2);
    assert_eq!(audit["attribution_exact"], 8);
    assert_eq!(audit["unresolved_attribution_violations"], 0);
    assert_eq!(audit["overclaims_caught"], 6);
    assert_eq!(audit["unsafe_authority_grants"], 0);
    assert_eq!(audit["replay_units_spent"], 5);
}

#[test]
fn maintained_strong_control_receipt_keeps_declared_schema_and_case_count() {
    let report = inquiry_boundary::blind_source::run_strong_comparison().expect("strong comparison");
    assert_eq!(report["schema"], "blind-source-strong-control/1");
    assert_eq!(report["case_count"], 27);
    assert_eq!(report["seed"], 20261115);
}
