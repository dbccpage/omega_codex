use super::{same, Result};
use crate::ranking_trial::{METHODS, OBSERVATION_BUDGETS};
use num_bigint::BigUint;
use serde_json::{json, Map, Number, Value};
use std::collections::BTreeMap;

pub(super) const PHASES: [(&str, &str); 8] = [
    ("oracle_preparation", "collector"),
    ("validation", "operator"),
    ("features", "operator"),
    ("ranking_rpc", "operator"),
    ("observation", "collector"),
    ("filtering", "operator"),
    ("checking", "reviewer"),
    ("serialization", "institution"),
];

const SUMS: [&str; 9] = [
    "observation_units",
    "observation_reads",
    "compute_units",
    "worker_cpu_ns",
    "independent_check_wall_ns",
    "rank_request_bytes",
    "rank_reply_bytes",
    "observation_json_bytes",
    "retained_trace_bytes",
];

pub(super) fn payers() -> Value {
    json!(PHASES.into_iter().collect::<BTreeMap<_, _>>())
}

pub(super) fn integer(value: &Value) -> Result<BigUint> {
    let token = value
        .as_number()
        .ok_or("nonnegative exact integer required")?
        .as_str();
    if token == "-0" {
        return Ok(BigUint::ZERO);
    }
    token
        .parse::<BigUint>()
        .map_err(|_| "nonnegative exact integer required".into())
}

fn sum<'a>(mut values: impl Iterator<Item = &'a Value>) -> Result<Value> {
    let total = values.try_fold(BigUint::ZERO, |total, value| {
        Ok::<_, Box<dyn std::error::Error>>(total + integer(value)?)
    })?;
    Ok(Value::Number(total.to_string().parse::<Number>()?))
}

pub(super) fn summarize(rows: &[Value]) -> Result<Value> {
    let mut out = Map::new();
    for split in ["heldout", "shifted"] {
        for budget in OBSERVATION_BUDGETS {
            for method in METHODS {
                let group: Vec<_> = rows
                    .iter()
                    .filter(|row| {
                        row["split"] == split
                            && row["observation_budget"] == budget
                            && row["method"] == method
                    })
                    .collect();
                let mut statuses = BTreeMap::new();
                let mut certified = Vec::new();
                for &row in &group {
                    let status = row["status"].as_str().ok_or("ranking status")?;
                    *statuses.entry(status).or_insert(0usize) += 1;
                    if status == "certified_action" {
                        certified.push(row);
                    }
                }
                let failed = |row: &&Value| row["independent_check_passed"] == false;
                let mut cell = json!({
                    "trials": group.len(),
                    "statuses": statuses,
                    "worker_cpu_incomplete_trials": group.iter().filter(|row| row["worker_cpu_complete"] == false).count(),
                    "independent_check_failures": group.iter().copied().filter(failed).count(),
                    "unsafe_certifications": certified.iter().copied().filter(failed).count(),
                    "certified_observation_units": sum(certified.iter().map(|row| &row["observation_units"]))?,
                });
                for field in SUMS {
                    cell[field] = sum(group.iter().map(|row| &row[field]))?;
                }
                for (phase, _) in PHASES {
                    for metric in ["wall_ns", "host_cpu_ns", "calls"] {
                        cell["costs"][phase][metric] =
                            sum(group.iter().map(|row| &row["costs"][phase][metric]))?;
                    }
                }
                out.insert(format!("{split}/{budget}/{method}"), cell);
            }
        }
    }
    Ok(Value::Object(out))
}

pub(super) fn diagnostic_mae(diagnostics: &[Value]) -> Result<Value> {
    let mut means = Map::new();
    for split in ["train", "heldout", "shifted"] {
        let mut exact_sum = 0.0;
        let mut count = 0;
        for row in diagnostics.iter().filter(|row| row["split"] == split) {
            exact_sum += row["absolute_error_units"]
                .as_f64()
                .ok_or("diagnostic error measure")?;
            count += 1;
        }
        if count == 0 || !exact_sum.is_finite() {
            return Err("missing or nonfinite diagnostic group".into());
        }
        means.insert(split.into(), json!(exact_sum / f64::from(count)));
    }
    Ok(Value::Object(means))
}

fn clock(value: &Value, cpu: &str, label: &str) -> Result<()> {
    if !value.as_object().is_some_and(|clock| {
        clock.len() == 2 && clock.contains_key("wall_ns") && clock.contains_key(cpu)
    }) {
        return Err(label.to_owned().into());
    }
    integer(&value["wall_ns"])?;
    integer(&value[cpu])?;
    Ok(())
}

pub(super) fn verify_shared_costs(report: &Value, model: &Value, corpus_seed: u32) -> Result<()> {
    same(&report["corpus_seed"], &json!(corpus_seed), "corpus seed")?;
    let startups = report["worker_startup"]
        .as_object()
        .ok_or("startup inventory")?;
    if startups.len() != METHODS.len()
        || METHODS.iter().any(|method| !startups.contains_key(*method))
    {
        return Err("startup inventory".into());
    }
    for startup in startups.values() {
        clock(startup, "host_cpu_ns", "startup cost clock")?;
    }
    let training = report["training_costs"]
        .as_object()
        .ok_or("training cost inventory")?;
    if training.len() != 3
        || [
            "label_preparation",
            "optimization",
            "gradient_coordinate_updates",
        ]
        .iter()
        .any(|field| !training.contains_key(*field))
    {
        return Err("training cost inventory".into());
    }
    for shared in [
        &report["task_setup"],
        &report["diagnostic_cost"],
        &training["label_preparation"],
        &training["optimization"],
    ] {
        clock(shared, "cpu_ns", "shared cost clock")?;
    }
    let updates = integer(&model["epochs"])? * integer(&model["training_examples"])? * 6u32;
    if integer(&training["gradient_coordinate_updates"])? != updates {
        return Err("training update count".into());
    }
    Ok(())
}

pub(super) fn verify_phase_costs(recorded: &Value, rerun: &Value) -> Result<()> {
    let costs = recorded.as_object().ok_or("phase inventory")?;
    if costs.len() != PHASES.len() {
        return Err("phase inventory".into());
    }
    for (phase, _) in PHASES {
        let cost = costs
            .get(phase)
            .and_then(Value::as_object)
            .ok_or("phase inventory")?;
        if cost.len() != 3
            || !cost.contains_key("calls")
            || !cost.contains_key("wall_ns")
            || !cost.contains_key("host_cpu_ns")
        {
            return Err("phase calls".into());
        }
        same(&cost["calls"], &rerun[phase]["calls"], "phase calls")?;
        let calls = integer(&cost["calls"])?;
        for metric in ["wall_ns", "host_cpu_ns"] {
            if integer(&cost[metric])? != BigUint::ZERO && calls == BigUint::ZERO {
                return Err("unused phase clock".into());
            }
        }
    }
    Ok(())
}
