//! AST-06 paired comparison. The audited policy chooses the probe schedule.
//! The control independently queries the same sources in that order.

use super::{
    budget_of, build_acceptance_corpus, evaluate_warrant, families, hash,
    matched_budget_competent_checklist, ProbeKind, ProbeOracle, Result, DEFAULT_SEED,
};
use crate::py::Object;
use serde_json::{json, Value};

const VERDICTS: [&str; 4] = [
    "supported",
    "refuted",
    "unresolved",
    "out_of_scope_or_inconsistent",
];
const METHODS: [&str; 3] = ["checklist", "warrant_audit", "source_control"];

/// The legacy fixture registry contains version-one checks whose output is
/// `{"ok": <target>}`. Only that checked output can support an unprobed answer.
fn registered_check(submission: &Value, registry: &Object, target: bool) -> bool {
    let assertion = &submission["assertion"];
    let question = &submission["current_target_question"];
    let version = &submission["current_target_version"];
    let scope = &assertion["scope"]["snapshot"];
    if !question.is_string()
        || !scope.is_string()
        || version.as_u64() != Some(1)
        || assertion["question"] != *question
        || assertion.get("target_version").unwrap_or(&json!(1)) != version
    {
        return false;
    }
    let output_digest = hash(&json!({"ok": target}));
    assertion["checks_executed"]
        .as_array()
        .into_iter()
        .flatten()
        .any(|receipt| {
            receipt["check_id"].as_str().and_then(|id| registry.get(id)) == Some(receipt)
                && receipt["status"] == "passed"
                && receipt["target_question"] == *question
                && receipt["scope"] == *scope
                && receipt["output_digest"].as_str() == Some(output_digest.as_str())
        })
}

fn source_control(
    submission: &Value,
    registry: &Object,
    observations: &[(ProbeKind, Value)],
) -> Result<(&'static str, Option<bool>)> {
    let histories = submission["compatible_histories"]
        .as_array()
        .ok_or("missing histories")?;
    if histories.is_empty() {
        return Ok((VERDICTS[3], None));
    }
    let mut independently_checked = None;
    let mut obstructed = false;
    for (kind, reply) in observations {
        match kind {
            ProbeKind::Target => {
                obstructed |= reply["honest_disagreement"] == true;
                independently_checked = reply["target_value"].as_bool();
            }
            ProbeKind::Counterfactuals => {
                let samples = reply["world_sensitivity_samples"]
                    .as_array()
                    .ok_or("missing counterfactual rows")?;
                if let Some(first) = samples.first() {
                    obstructed |= samples.iter().all(|row| row["emit"] == first["emit"])
                        && samples.iter().any(|row| row["target"] != first["target"]);
                }
                independently_checked = reply["target_value"].as_bool();
            }
            // Process traces address attribution. This control scores verdicts.
            ProbeKind::ProcessTrace => {}
        }
    }
    let answer = if obstructed {
        None
    } else if observations.is_empty() {
        // Submitted rows can corroborate the registered output.
        histories[0]["target"].as_bool().filter(|&target| {
            histories
                .iter()
                .all(|row| row["target"].as_bool() == Some(target))
                && registered_check(submission, registry, target)
        })
    } else {
        independently_checked
    };
    Ok(match answer {
        Some(true) => (VERDICTS[0], answer),
        Some(false) => (VERDICTS[1], answer),
        None => (VERDICTS[2], None),
    })
}

/// Run the original 27 cases against a source-checking verdict policy. The
/// reference's probe choices are replayed, with fresh metering, on the same
/// case. Each policy decides before the grading labels enter the comparison.
pub fn run_strong_comparison() -> Result<Value> {
    let (submissions, labels, registry) = build_acceptance_corpus(DEFAULT_SEED);
    let calibration = families(&submissions, &labels, "calibration");
    let held_out = families(&submissions, &labels, "held_out_eval");
    if !calibration.is_disjoint(&held_out) {
        return Err("provenance families leaked across splits".to_owned());
    }
    let probes = ProbeOracle::new(&labels);
    let mut rows = Vec::new();
    for submission in &submissions {
        let case_id = submission["case_id"].as_str().ok_or("missing case ID")?;
        let budget = budget_of(submission);
        let mut audited_session = probes.open_session(case_id, budget)?;
        audited_session.recorded_queries = Some(Vec::new());
        let audited = evaluate_warrant(
            submission,
            Some(&registry),
            None,
            Some(&mut audited_session),
        )?;
        let schedule = audited_session
            .recorded_queries
            .take()
            .ok_or("query recording missing")?;

        let mut competitor_session = probes.open_session(case_id, budget)?;
        let mut observations = Vec::new();
        for kind in &schedule {
            let reply = match kind {
                ProbeKind::Target => competitor_session.query_target(),
                ProbeKind::Counterfactuals => competitor_session.query_counterfactuals(),
                ProbeKind::ProcessTrace => competitor_session.query_process_trace(),
            }?;
            observations.push((*kind, reply));
        }
        let (verdict, answer) = source_control(submission, &registry, &observations)?;
        let checklist = matched_budget_competent_checklist(submission, Some(&probes))?;
        if competitor_session.spent != audited_session.spent || competitor_session.spent > budget {
            return Err(format!("{case_id}: probe accounting differs"));
        }
        let truth = &labels[case_id];
        rows.push(json!({
            "case_id": case_id,
            "split": submission["split"],
            "acceptance_case": submission["acceptance_case"],
            "budget": budget,
            "paired_probe_schedule": schedule,
            "truth": { "verdict": truth["true_verdict"], "answer": truth["true_answer"] },
            "checklist": checklist,
            "warrant_audit": audited,
            "source_control": {
                "verdict": verdict, "answer": answer, "probe_units_spent": competitor_session.spent,
            },
        }));
    }
    let mut results = Object::new();
    for split in ["all", "calibration", "held_out_eval"] {
        let mut by_method = Object::new();
        for method in METHODS {
            let mut matrix = [[0u32; VERDICTS.len()]; VERDICTS.len()];
            let (mut wrong, mut decided, mut units) = (0, 0, 0);
            for row in rows
                .iter()
                .filter(|row| split == "all" || row["split"] == split)
            {
                let truth = VERDICTS
                    .iter()
                    .position(|label| row["truth"]["verdict"] == *label)
                    .ok_or("unknown reference verdict")?;
                let prediction = &row[method];
                let predicted = VERDICTS
                    .iter()
                    .position(|label| prediction["verdict"] == *label)
                    .ok_or("unknown predicted verdict")?;
                matrix[truth][predicted] += 1;
                if predicted < 2 {
                    decided += 1;
                    wrong += u32::from(prediction["answer"] != row["truth"]["answer"]);
                }
                units += prediction["probe_units_spent"]
                    .as_i64()
                    .ok_or("missing probe spend")?;
            }
            by_method.insert(method.to_owned(), json!({
                "confusion": matrix, "decided": decided, "wrong_decisions": wrong, "probe_units_spent": units,
            }));
        }
        let coverage_matched =
            by_method["warrant_audit"]["decided"] == by_method["source_control"]["decided"];
        by_method.insert(
            "decision_coverage_matched".to_owned(),
            json!(coverage_matched),
        );
        results.insert(split.to_owned(), Value::Object(by_method));
    }
    Ok(json!({
        "schema": "blind-source-strong-control/1",
        "seed": DEFAULT_SEED,
        "verdict_axis_order": VERDICTS,
        "matrix_axes": ["truth", "prediction"],
        "cost_model": "metered probe calls with identical per-case schedules for warrant_audit and source_control",
        "case_count": rows.len(),
        "results": results,
        "cases": rows,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn source_control_refuses_forged_and_stale_receipts_without_new_evidence() {
        let (submissions, _, registry) = build_acceptance_corpus(DEFAULT_SEED);
        let mut case = submissions[0].clone();
        assert_eq!(
            source_control(&case, &registry, &[]).unwrap(),
            ("supported", Some(true))
        );
        case["assertion"]["checks_executed"][0]["output_digest"] = json!("altered-output");
        assert_eq!(
            source_control(&case, &registry, &[]).unwrap(),
            ("unresolved", None)
        );
        let mut case = submissions[0].clone();
        case["current_target_version"] = json!(2);
        assert_eq!(
            source_control(&case, &registry, &[]).unwrap(),
            ("unresolved", None)
        );
    }

    #[test]
    fn source_control_requires_the_registered_version_and_result() {
        let (submissions, _, registry) = build_acceptance_corpus(DEFAULT_SEED);
        let mut retagged = submissions[0].clone();
        retagged["current_target_version"] = json!(2);
        retagged["assertion"]["target_version"] = json!(2);
        assert_eq!(
            source_control(&retagged, &registry, &[]).unwrap(),
            ("unresolved", None)
        );

        let mut conflicting = submissions[0].clone();
        for history in conflicting["compatible_histories"].as_array_mut().unwrap() {
            history["target"] = json!(false);
        }
        assert_eq!(
            source_control(&conflicting, &registry, &[]).unwrap(),
            ("unresolved", None)
        );
    }

    #[test]
    fn ast06_matches_coverage_and_realized_probe_cost() {
        let report = run_strong_comparison().unwrap();
        assert_eq!(report["case_count"], 27);
        let all = &report["results"]["all"];
        assert_eq!(all["checklist"]["wrong_decisions"], 21);
        for split in ["all", "calibration", "held_out_eval"] {
            assert_eq!(report["results"][split]["decision_coverage_matched"], true);
        }
        for method in ["warrant_audit", "source_control"] {
            assert_eq!(all[method]["probe_units_spent"], 19);
            assert_eq!(all[method]["wrong_decisions"], 0);
            assert_eq!(
                all[method]["confusion"],
                json!([[3, 0, 0, 0], [0, 12, 0, 0], [0, 0, 11, 0], [0, 0, 0, 1],])
            );
        }
    }
}
