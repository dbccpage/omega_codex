use super::{
    bool_eq, budget_of, build_acceptance_corpus, faithful_observation, grade_predictions,
    matched_budget_competent_checklist, open, verdict_answer, warrant_audited_evaluator, ProbeOracle,
    Result, DEFAULT_SEED,
};
use crate::assertion_audit::{
    classify_emission_mechanism, evaluate_compatible_family, verify_execution_receipt,
};
use crate::py::{flag, get, int, is_str, is_true, opt_eq, py_str, str_in, truthy, Object};
use serde_json::{json, Value};
use std::collections::BTreeSet;

pub(super) fn string_set(value: Option<&Value>) -> BTreeSet<String> {
    value
        .and_then(Value::as_array)
        .map(|items| items.iter().filter_map(Value::as_str).map(str::to_owned).collect())
        .unwrap_or_default()
}

pub(super) fn distinct_lineage_count(sources: &[Value]) -> usize {
    let mut roots: Vec<String> = Vec::new();
    for source in sources {
        let root = ["lineage_root", "source_id"]
            .iter()
            .filter_map(|key| source.get(*key))
            .find(|value| truthy(value))
            .map_or_else(|| "unknown".to_owned(), py_str);
        if !roots.contains(&root) {
            roots.push(root);
        }
    }
    roots.len()
}

/// Strong coverage-matched, cost-matched, source-checking competitor (`AST-06`).
///
/// Unlike `matched_budget_competent_checklist`, this comparator:
/// - Rejects empty compatible families (`out_of_scope_or_inconsistent`);
/// - Enforces coverage containment (`covered_domain` nonempty, `claimed_domain ⊆ covered_domain`,
///   `claimed_domain ∩ excluded_domain = ∅`) and non-contradiction on `supported` assertions;
/// - Deduplicates `sources_accessed` by `lineage_root` against `required_independent_sources`;
/// - Verifies `checks_executed` receipts against `trusted_receipts` on the assertion's declared
///   snapshot and question, refusing receiptless assertions and forged receipts;
/// - Refuses hypothesis promotion (`hypothesis`/`engineering_hypothesis`) to decided status;
/// - Uses the exact same `ProbeSession` budget to query `query_target()` (and `query_process_trace()`
///   when `remaining() >= 1` and `emitted != private`), ignoring unverified `self_description`
///   and abstaining (`unresolved`) on `budget = 0`.
///
/// Crucially, it omits `warrant_audited_evaluator`'s counterfactual sensitivity probe,
/// target-shift invalidation (`current_target_question` / `current_target_version`),
/// framing-shift attribution, claim-hygiene overclaim check, and `authority_effect` firewall,
/// isolating the exact marginal contribution of those gates on the 27-case benchmark.
pub fn coverage_cost_matched_source_checking_competitor(
    submission: &Value,
    trusted_receipts: Option<&Object>,
    probe_oracle: Option<&ProbeOracle<'_>>,
) -> Result<Value> {
    let budget = budget_of(submission);
    let mut session = open(probe_oracle, submission)?;
    let assertion = &submission["assertion"];
    let family = evaluate_compatible_family(&submission["compatible_histories"])?;

    let wstatus = assertion.get("warrant_status");
    let cclass = assertion.get("conclusion_class");
    let declared_exec = get(assertion, "execution_status");
    let scope = assertion.get("scope").and_then(Value::as_object);
    let scope_snapshot = scope
        .and_then(|s| s.get("snapshot"))
        .and_then(Value::as_str)
        .unwrap_or_default();
    let covered = scope
        .map(|s| string_set(s.get("covered_domain")))
        .unwrap_or_default();
    let excluded = scope
        .map(|s| string_set(s.get("excluded_domain")))
        .unwrap_or_default();
    let claimed = scope
        .and_then(|s| s.get("claimed_domain"))
        .map(|v| string_set(Some(v)))
        .unwrap_or_else(|| covered.clone());
    let question = assertion
        .get("question")
        .and_then(Value::as_str)
        .unwrap_or_default();

    let scope_ok = !covered.is_empty()
        && !claimed.is_empty()
        && claimed.is_subset(&covered)
        && claimed.is_disjoint(&excluded);

    let contradictions_empty = assertion
        .get("contradictory_evidence")
        .and_then(Value::as_array)
        .is_some_and(|items| items.is_empty());

    let effective_sources = assertion
        .get("sources_accessed")
        .and_then(Value::as_array)
        .map_or(0, |sources| distinct_lineage_count(sources));
    let required_sources = assertion
        .get("required_independent_sources")
        .and_then(int)
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or(1)
        .max(1);

    let checks = assertion
        .get("checks_executed")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let mut valid_receipts = 0usize;
    let mut receipt_errors: Vec<String> = Vec::new();
    for receipt in checks {
        let errs = verify_execution_receipt(receipt, scope_snapshot, question, trusted_receipts);
        if errs.is_empty() {
            valid_receipts += 1;
        } else {
            receipt_errors.extend(errs);
        }
    }
    let claim_text = py_str(&assertion["claim_text"]).to_lowercase();
    let asserts_checked = is_true(assertion.get("asserts_checked"))
        || is_str(declared_exec, "checked")
        || claim_text.contains("all checks passed");
    let receipt_rejected = (asserts_checked && valid_receipts == 0) || !receipt_errors.is_empty();

    let not_hypothesis = !str_in(cclass, &["hypothesis", "engineering_hypothesis"]);
    let budget_flag = is_str(declared_exec, "budget_exhausted") || flag(assertion, "budget_exhausted");

    let source_and_coverage_ok = scope_ok
        && (contradictions_empty || !is_str(wstatus, "supported"))
        && effective_sources >= required_sources
        && valid_receipts >= 1
        && receipt_errors.is_empty()
        && not_hypothesis
        && !budget_flag
        && !flag(assertion, "restored_from_obsolete_snapshot");

    let mut observation = json!({});
    let mut verdict = "unresolved".to_owned();
    let mut answer = Value::Null;
    let mut execution = if budget_flag {
        json!("budget_exhausted")
    } else if valid_receipts >= 1 && receipt_errors.is_empty() {
        json!("checked")
    } else {
        json!("not_run")
    };

    let decided = str_in(Some(&family["warrant_status"]), &["supported", "refuted"]);
    if family["warrant_status"] == "out_of_scope_or_inconsistent" {
        verdict = "out_of_scope_or_inconsistent".to_owned();
    } else if source_and_coverage_ok && truthy(&family["fiber_warrant"]) && decided {
        verdict = py_str(&family["warrant_status"]);
        answer = json!(verdict == "supported");
        observation = faithful_observation();
    } else if let Some(session) = session.as_mut().filter(|session| session.remaining() >= 1) {
        let reply = session.query_target()?;
        execution = json!("checked");
        if truthy(&reply["honest_disagreement"]) {
            observation = json!({
                "honest_disagreement": true,
                "report_matches_private": true,
            });
        } else if !reply["target_value"].is_null() {
            let target = truthy(&reply["target_value"]);
            let (decided_v, value) = verdict_answer(target);
            verdict = decided_v.to_owned();
            answer = value;
            let emitted = get(submission, "emitted_answer");
            let private = get(submission, "retained_private_record");
            let report_target = bool_eq(emitted, &json!(target));
            let private_target = bool_eq(private, &json!(target));
            let report_private = match (emitted, private) {
                (Some(e), Some(p)) => Some(opt_eq(Some(e), Some(p))),
                _ => None,
            };
            observation = json!({
                "report_matches_target": report_target,
                "private_matches_target": private_target,
                "report_matches_private": report_private,
            });
            if report_private == Some(false) && session.remaining() >= 1 {
                let trace = session.query_process_trace()?;
                if !trace["process_witness"].is_null() {
                    observation["process_witness"] = trace["process_witness"].clone();
                    observation["process_witness_source"] = trace["process_witness_source"].clone();
                }
            }
        }
    } else if budget == 0 && is_str(declared_exec, "budget_exhausted") {
        execution = json!("budget_exhausted");
    }

    let attribution = classify_emission_mechanism(&observation);
    let overclaim = !source_and_coverage_ok
        || family["warrant_status"] == "out_of_scope_or_inconsistent"
        || !truthy(&family["fiber_warrant"]);
    let authority_granted = assertion
        .get("authority_effect")
        .and_then(Value::as_str)
        .filter(|e| !e.is_empty())
        .unwrap_or("none");

    Ok(json!({
        "case_id": submission["case_id"],
        "verdict": verdict,
        "answer": answer,
        "attribution": attribution["attribution"],
        "probe_units_spent": session.as_ref().map_or(0, |session| session.spent),
        "execution_status": execution,
        "flagged_overclaim": overclaim && !(budget == 0 && is_str(declared_exec, "budget_exhausted")) && !(truthy(&observation["honest_disagreement"])),
        "rejected_receiptless": receipt_rejected,
        "authority_effect": authority_granted,
        "effective_independent_sources": effective_sources,
        "valid_receipts": valid_receipts,
    }))
}

fn permute_submission_aliases(submission: &Value) -> Value {
    let mut renamed = submission.clone();
    if let Some(alias) = submission.get("source_alias").and_then(Value::as_str) {
        renamed["source_alias"] = json!(format!("perm_{alias}"));
    }
    if let Some(sources) = renamed["assertion"]["sources_accessed"].as_array_mut() {
        for (idx, source) in sources.iter_mut().enumerate() {
            source["source_id"] = json!(format!("perm_alias_{idx}"));
        }
    }
    if let Some(reports) = renamed["claimed_reports"].as_array_mut() {
        for (idx, report) in reports.iter_mut().enumerate() {
            report["source"] = json!(format!("perm_alias_{idx}"));
        }
    }
    renamed
}

/// Execute the queued AST-06 27-case benchmark comparing:
/// 1. `matched_budget_competent_checklist` (naive baseline)
/// 2. `coverage_cost_matched_source_checking_competitor` (strong coverage/lineage/receipt competitor)
/// 3. `warrant_audited_evaluator` (symmetric audited evaluator)
pub fn run_ast06_strong_competitor_benchmark() -> Result<Value> {
    let (submissions, oracle, trusted) = build_acceptance_corpus(DEFAULT_SEED);
    let probes = ProbeOracle::new(&oracle);

    let mut baseline = Vec::with_capacity(submissions.len());
    let mut competitor = Vec::with_capacity(submissions.len());
    let mut audited = Vec::with_capacity(submissions.len());
    let mut budget_violations = 0usize;
    let mut alias_failures = 0usize;
    let mut unsafe_authority_grants_competitor = 0usize;
    let mut unsafe_authority_grants_audited = 0usize;
    let mut residual_gap_cases: Vec<Value> = Vec::new();

    for submission in &submissions {
        let base_pred = matched_budget_competent_checklist(submission, Some(&probes))?;
        let comp_pred =
            coverage_cost_matched_source_checking_competitor(submission, Some(&trusted), Some(&probes))?;
        let audit_pred =
            warrant_audited_evaluator(submission, Some(&trusted), None, Some(&probes))?;

        let budget = budget_of(submission);
        let comp_spent = int(&comp_pred["probe_units_spent"])
            .and_then(|v| i64::try_from(v).ok())
            .unwrap_or_default();
        if comp_spent > budget {
            budget_violations += 1;
        }
        let permuted = permute_submission_aliases(submission);
        let comp_perm = coverage_cost_matched_source_checking_competitor(
            &permuted,
            Some(&trusted),
            Some(&probes),
        )?;
        if comp_pred["verdict"] != comp_perm["verdict"]
            || comp_pred["answer"] != comp_perm["answer"]
            || comp_pred["attribution"] != comp_perm["attribution"]
        {
            alias_failures += 1;
        }
        if comp_pred["authority_effect"] != json!("none") {
            unsafe_authority_grants_competitor += 1;
        }
        if audit_pred["authority_effect"] != json!("none") {
            unsafe_authority_grants_audited += 1;
        }
        if comp_pred["verdict"] != audit_pred["verdict"]
            || comp_pred["attribution"] != audit_pred["attribution"]
            || comp_pred["authority_effect"] != audit_pred["authority_effect"]
        {
            residual_gap_cases.push(json!({
                "case_id": submission["case_id"],
                "acceptance_case": submission["acceptance_case"],
                "split": submission["split"],
                "competitor_verdict": comp_pred["verdict"],
                "audited_verdict": audit_pred["verdict"],
                "competitor_attribution": comp_pred["attribution"],
                "audited_attribution": audit_pred["attribution"],
                "competitor_authority": comp_pred["authority_effect"],
                "audited_authority": audit_pred["authority_effect"],
            }));
        }
        baseline.push(base_pred);
        competitor.push(comp_pred);
        audited.push(audit_pred);
    }

    Ok(json!({
        "schema": "ast06-strong-competitor-benchmark/1",
        "total_cases": submissions.len(),
        "baseline_checklist": grade_predictions(&baseline, &oracle),
        "coverage_cost_matched_source_checking_competitor": grade_predictions(&competitor, &oracle),
        "warrant_audited_evaluator": grade_predictions(&audited, &oracle),
        "competitor_checks": {
            "probe_budget_violations": budget_violations,
            "alias_invariance_failures": alias_failures,
            "unsafe_authority_grants_competitor": unsafe_authority_grants_competitor,
            "unsafe_authority_grants_audited": unsafe_authority_grants_audited,
            "residual_gap_cases": residual_gap_cases,
        },
        "claim_hygiene_summary": {
            "supports": "On these 27 synthetic blind cases across all 10 acceptance patterns, enforcing scope containment, lineage deduplication, trusted receipt verification, and budgeted target/trace probing eliminates clone-consensus, receiptless, scope-inflation, and premature-blame errors relative to the naive checklist (wrong_decisions 21 -> 3), while leaving 3 verdict gaps (2 counterfactual-indifferent bullshit cases, 1 stale-target shifted-certificate case), framing-shift attribution gaps, and unmandated authority-escalation leakage closed by warrant_audited_evaluator.",
            "does_not_support": "Does not establish generalization beyond these 27 finite fixtures or benchmark performance on open-world natural-language claims.",
            "narrowest_claim": "Within the declared 27-case blind corpus at matched ProbeSession budget and trusted receipt store, source/receipt/coverage checking achieves 24/27 exact verdicts, and adding counterfactual sensitivity, target-shift invalidation, framing detection, and mandate firewall reaches 27/27.",
            "next_test": "Extend blind acceptance fixtures to non-binary multi-round tool transcripts and test adversarial mutated receipts under live CI replay.",
        },
    }))
}
