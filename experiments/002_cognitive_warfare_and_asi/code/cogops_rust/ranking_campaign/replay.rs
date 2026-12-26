use super::{
    accounts::{
        diagnostic_mae, integer, payers, summarize, verify_phase_costs, verify_shared_costs,
    },
    adjudication, archive, encoded, identity, row_binding, same, Oracle, Result, CORPUS_SEED,
    EPOCHS, SCHEMA, TEST_COUNT, TRAIN_COUNT,
};
use crate::{
    ranking_tasks::{corpus, diagnostics, fit},
    ranking_trial::{assignments, check_action, execute, Assignment, COMPUTE_BUDGET},
    ranking_worker::rank_request,
};
use serde_json::{json, Value};
use std::{path::Path, slice::Iter};

type WorkerOutcome = std::result::Result<Value, &'static str>;

fn recorded_reply(attempts: &mut Iter<'_, Value>, request: &Value) -> Result<WorkerOutcome> {
    let attempt = attempts.next().ok_or("missing rank attempt")?;
    if !attempt.as_object().is_some_and(|object| {
        object.len() == 3
            && ["request", "reply", "failure"]
                .iter()
                .all(|field| object.contains_key(*field))
    }) {
        return Err("rank attempt schema".into());
    }
    same(&attempt["request"], request, "rank request changed")?;
    let reply = &attempt["reply"];
    let failure = &attempt["failure"];
    if failure == "timeout" || failure == "transport" {
        if !reply.is_null() {
            return Err("transport failure has a reply".into());
        }
        return Ok(Err(if failure == "timeout" {
            "timeout"
        } else {
            "transport"
        }));
    }
    if !failure.is_null() && failure != "protocol" {
        return Err("unknown rank failure".into());
    }
    if failure.is_null() {
        if let Some(order) = reply.get("order") {
            let computed = rank_request(&encoded(request)?)?;
            same(order, &json!(computed), "frozen ranking changed")?;
        }
    }
    Ok(Ok(reply.clone()))
}

/// Independently re-execute a trial with its recorded transport outcomes.
/// Malformed audit data and simulated transport failures have distinct paths.
pub fn replay_trace(assignment: &Assignment<'_>, row: &Value, weights: &[f64; 6]) -> Result<()> {
    let mut oracle = Oracle::new(assignment)?;
    let mut attempts = row["attempts"]
        .as_array()
        .ok_or("rank attempts inventory")?
        .iter();
    let mut audit_error = None;
    let rerun = execute(
        &assignment.record.task,
        assignment.method,
        weights,
        assignment.observation_budget,
        COMPUTE_BUDGET,
        |test| oracle.acquire(test),
        |request| match recorded_reply(&mut attempts, request) {
            Ok(outcome) => outcome,
            Err(error) => {
                audit_error = Some(error);
                Err("replay_disagreement")
            }
        },
    );
    if let Some(error) = audit_error {
        return Err(error);
    }
    if attempts.next().is_some() {
        return Err("extra rank attempts".into());
    }
    let mut rerun = rerun?;
    if rerun.observation_units != oracle.spent || rerun.observation_reads != oracle.reads {
        return Err("oracle account disagrees with replay".into());
    }
    for (key, value) in serde_json::to_value(&rerun)?
        .as_object()
        .expect("trial serialized as an object")
    {
        let actual = row
            .get(key)
            .ok_or_else(|| format!("missing trace field: {key}"))?;
        same(
            actual,
            value,
            &format!("trace/account reconciliation: {key}"),
        )?;
    }
    rerun.costs["oracle_preparation"] = json!({"calls": 1, "wall_ns": 0, "host_cpu_ns": 0});
    verify_phase_costs(&row["costs"], &rerun.costs)?;
    if !row["worker_cpu_complete"].is_boolean() {
        return Err("worker CPU completeness".into());
    }
    Ok(())
}

/// Check custody, regenerate training and diagnostics, and audit each paid trace.
pub fn replay(root: &Path, directory: &Path) -> Result<Value> {
    let outputs = archive::verified_outputs(root, directory)?;
    let records = corpus(&CORPUS_SEED.into(), TRAIN_COUNT, TEST_COUNT)?;
    same(
        &serde_json::from_slice(&outputs["tasks.json"])?,
        &serde_json::to_value(&records)?,
        "task design changed",
    )?;
    let trained = fit(&records[..TRAIN_COUNT], EPOCHS)?;
    let model: Value = serde_json::from_slice(&outputs["model.json"])?;
    same(
        &model,
        &serde_json::to_value(&trained)?,
        "model not reproduced from training split",
    )?;
    let model_sha256 = identity(&model)?;
    let diagnostic_rows = archive::parse_lines(&outputs["diagnostics.jsonl"])?;
    same(
        &json!(diagnostic_rows),
        &json!(diagnostics(&records, &trained)?),
        "post-freeze diagnostics",
    )?;

    let rows = archive::parse_lines(&outputs["rows.jsonl"])?;
    let labels = archive::parse_lines(&outputs["adjudication.jsonl"])?;
    let assignments: Vec<_> = assignments(&records).collect();
    if rows.len() != assignments.len() || labels.len() != assignments.len() {
        return Err("evaluation coverage".into());
    }
    for (index, ((row, label), assignment)) in
        rows.iter().zip(&labels).zip(&assignments).enumerate()
    {
        let binding = row_binding(assignment, index, &model_sha256);
        for (key, value) in binding.as_object().expect("object binding") {
            same(
                &row[key],
                value,
                &format!("evaluation design binding: {key}"),
            )?;
        }
        let accepted = check_action(&assignment.record.task, row, assignment.hidden);
        same(
            label,
            &adjudication(assignment, index, accepted),
            "evaluation design binding",
        )?;
        same(
            &row["independent_check_passed"],
            &json!(accepted),
            "independent safety audit binding",
        )?;
        integer(&row["independent_check_wall_ns"])?;
        replay_trace(assignment, row, &trained.weights)
            .map_err(|e| format!("ranking row {index}: {e}"))?;
    }
    let report: Value = serde_json::from_slice(&outputs["summary.json"])?;
    if report["model_sha256"] != model_sha256 || report["schema"] != SCHEMA {
        return Err("report binding".into());
    }
    same(
        &report["payer_allocation_stipulated"],
        &payers(),
        "payer allocation",
    )?;
    same(
        &report["summary"],
        &summarize(&rows)?,
        "summary reconciliation",
    )?;
    same(
        &report["teacher_prediction_mae_units"],
        &diagnostic_mae(&diagnostic_rows)?,
        "diagnostic summary",
    )?;
    verify_shared_costs(&report, &model, CORPUS_SEED)?;
    Ok(json!({
        "trials": rows.len(),
        "training_reproduced": true,
        "safety_design_and_accounts": "checked",
        "clocks": "retained and reconciled, not reproduced",
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ranking_tasks::TaskRecord;

    fn record() -> TaskRecord {
        let task = json!({
            "models": ["x", "y"],
            "actions": {"x": ["a"], "y": ["b"]},
            "assumptions": ["synthetic two-state task"],
            "tests": {
                "t0": {"cost": 1, "outcomes": {"x": "0", "y": "1"}},
                "t1": {"cost": 2, "outcomes": {"x": "0", "y": "1"}},
            },
        });
        TaskRecord {
            split: "heldout".to_owned(),
            index: 0,
            fingerprint: "test".to_owned(),
            task_sha256: identity(&task).unwrap(),
            task: serde_json::from_value(task).unwrap(),
        }
    }

    fn trace(
        case: &Assignment<'_>,
        weights: &[f64; 6],
        worker: impl FnMut(&Value) -> WorkerOutcome,
    ) -> Value {
        let mut oracle = Oracle::new(case).unwrap();
        let mut trial = execute(
            &case.record.task,
            case.method,
            weights,
            case.observation_budget,
            COMPUTE_BUDGET,
            |test| oracle.acquire(test),
            worker,
        )
        .unwrap();
        trial.costs["oracle_preparation"] = json!({"calls": 1, "wall_ns": 0, "host_cpu_ns": 0});
        let mut result = serde_json::to_value(&trial).unwrap();
        result["costs"] = trial.costs;
        result
    }

    #[test]
    fn replay_distinguishes_retained_timeouts_and_audit_disagreement() {
        let records = [record()];
        let case = assignments(&records)
            .find(|case| case.method == "fixed" && case.observation_budget == 2)
            .unwrap();
        let weights = [0.0, 1.0, 0.0, 0.0, 0.0, 0.0];
        let valid = trace(&case, &weights, |request| {
            let order = rank_request(&encoded(request).unwrap()).unwrap();
            Ok(json!({"order": order, "worker_cpu_ns": 0}))
        });
        replay_trace(&case, &valid, &weights).unwrap();

        let mut forged = valid.clone();
        forged["attempts"][0]["request"]["method"] = json!("learned");
        assert_eq!(
            replay_trace(&case, &forged, &weights)
                .unwrap_err()
                .to_string(),
            "rank request changed"
        );
        let mut forged = valid.clone();
        forged["attempts"][0]["reply"]["order"]
            .as_array_mut()
            .unwrap()
            .reverse();
        assert_eq!(
            replay_trace(&case, &forged, &weights)
                .unwrap_err()
                .to_string(),
            "frozen ranking changed"
        );
        let mut forged = valid;
        forged["costs"]
            .as_object_mut()
            .unwrap()
            .remove("validation");
        assert_eq!(
            replay_trace(&case, &forged, &weights)
                .unwrap_err()
                .to_string(),
            "phase inventory"
        );

        let timeout = trace(&case, &weights, |_| Err("timeout"));
        assert_eq!(timeout["worker_cpu_complete"], false);
        assert_eq!(timeout["observation_reads"], 0);
        replay_trace(&case, &timeout, &weights).unwrap();
    }

    #[test]
    fn oracle_charges_before_revealing_an_outcome() {
        let records = [record()];
        let case = assignments(&records).next().unwrap();
        assert_eq!(case.observation_budget, 0);
        let mut oracle = Oracle::new(&case).unwrap();
        assert!(oracle.acquire("t0").is_err());
        assert_eq!((oracle.reads, oracle.spent), (0, 0));
    }
}
