//! Budgeted ranking trial over a supplied synthetic task.

use crate::{finite_decisions::legacy_json, ranking_tasks::RankingTask};
use serde::Serialize;
use serde_json::{json, Value};
use std::{collections::BTreeSet, error::Error};

pub const METHODS: [&str; 3] = ["fixed", "cheapest", "learned"];
pub const OBSERVATION_BUDGETS: [usize; 5] = [0, 2, 4, 8, 16];
pub const COMPUTE_BUDGET: usize = 1024;

pub struct Assignment<'a> {
    pub record: &'a crate::ranking_tasks::TaskRecord,
    pub hidden_index: usize,
    pub hidden: &'a str,
    pub observation_budget: usize,
    pub repetition: usize,
    pub position: usize,
    pub method: &'static str,
}

pub fn assignments(
    records: &[crate::ranking_tasks::TaskRecord],
) -> impl Iterator<Item = Assignment<'_>> {
    records
        .iter()
        .filter(|record| record.split != "train")
        .flat_map(|record| {
            record
                .task
                .models
                .iter()
                .enumerate()
                .flat_map(move |(hidden_index, hidden)| {
                    OBSERVATION_BUDGETS
                        .into_iter()
                        .flat_map(move |observation_budget| {
                            (0..METHODS.len()).flat_map(move |repetition| {
                                (0..METHODS.len()).map(move |position| Assignment {
                                    record,
                                    hidden_index,
                                    hidden,
                                    observation_budget,
                                    repetition,
                                    position,
                                    method: METHODS[(repetition + position) % METHODS.len()],
                                })
                            })
                        })
                })
        })
}

#[derive(Serialize)]
pub struct Trial<'a> {
    pub status: &'static str,
    pub action: Option<&'a str>,
    pub belief: Vec<&'a str>,
    pub steps: Vec<Value>,
    pub attempts: Vec<Value>,
    pub observation_units: usize,
    pub observation_reads: usize,
    pub compute_units: usize,
    pub observation_budget: usize,
    pub compute_budget: usize,
    pub worker_cpu_ns: u64,
    pub worker_cpu_complete: bool,
    pub rank_request_bytes: usize,
    pub rank_reply_bytes: usize,
    pub observation_json_bytes: usize,
    pub retained_trace_bytes: usize,
    #[serde(skip)]
    pub costs: Value,
}

pub fn execute<'a>(
    task: &'a RankingTask,
    method: &str,
    weights: &[f64; 6],
    observation_budget: usize,
    compute_budget: usize,
    observe: impl FnMut(&str) -> Result<String, Box<dyn Error>>,
    rank: impl FnMut(&Value) -> Result<Value, &'static str>,
) -> Result<Trial<'a>, Box<dyn Error>> {
    execute_inner(
        task,
        method,
        weights,
        (observation_budget, compute_budget, false),
        observe,
        rank,
    )
}

pub fn execute_metered<'a>(
    task: &'a RankingTask,
    method: &str,
    weights: &[f64; 6],
    observation_budget: usize,
    compute_budget: usize,
    observe: impl FnMut(&str) -> Result<String, Box<dyn Error>>,
    rank: impl FnMut(&Value) -> Result<Value, &'static str>,
) -> Result<Trial<'a>, Box<dyn Error>> {
    execute_inner(
        task,
        method,
        weights,
        (observation_budget, compute_budget, true),
        observe,
        rank,
    )
}

fn execute_inner<'a>(
    task: &'a RankingTask,
    method: &str,
    weights: &[f64; 6],
    limits: (usize, usize, bool),
    mut observe: impl FnMut(&str) -> Result<String, Box<dyn Error>>,
    mut rank: impl FnMut(&Value) -> Result<Value, &'static str>,
) -> Result<Trial<'a>, Box<dyn Error>> {
    let (observation_budget, compute_budget, measured) = limits;
    let mut meter = Meter {
        measured,
        phases: [
            "validation",
            "features",
            "ranking_rpc",
            "observation",
            "filtering",
            "checking",
            "serialization",
        ]
        .into_iter()
        .map(|phase| (phase, PhaseCost::default()))
        .collect(),
    };
    meter.call("validation", || {
        if !matches!(method, "fixed" | "cheapest" | "learned")
            || task.models.is_empty()
            || task
                .models
                .iter()
                .any(|model| !task.actions.contains_key(model))
        {
            return Err("invalid ranking trial context");
        }
        Ok(())
    })??;
    let mut trial = Trial {
        status: "unresolved_compute_budget",
        action: None,
        belief: task.models.iter().map(String::as_str).collect(),
        steps: Vec::new(),
        attempts: Vec::new(),
        observation_units: 0,
        observation_reads: 0,
        compute_units: 0,
        observation_budget,
        compute_budget,
        worker_cpu_ns: 0,
        worker_cpu_complete: true,
        rank_request_bytes: 0,
        rank_reply_bytes: 0,
        observation_json_bytes: 0,
        retained_trace_bytes: 0,
        costs: Value::Null,
    };
    let mut used = BTreeSet::new();
    loop {
        trial.status = "unresolved_compute_budget";
        let size = trial.belief.len();
        if !charge(&mut trial.compute_units, size, compute_budget) {
            break;
        }
        trial.action = meter.call("checking", || {
            task.actions[trial.belief[0]]
                .iter()
                .filter(|action| {
                    trial.belief[1..]
                        .iter()
                        .all(|model| task.actions[*model].contains(action))
                })
                .map(String::as_str)
                .min()
        })?;
        if trial.action.is_some() {
            trial.status = "certified_action";
            break;
        }
        let affordable: Vec<_> = task
            .tests
            .iter()
            .filter(|(test, instrument)| {
                !used.contains(test.as_str())
                    && usize::from(instrument.cost) <= observation_budget - trial.observation_units
            })
            .map(|(test, _)| test.as_str())
            .collect();
        if affordable.is_empty() {
            trial.status = "unresolved_observation_budget";
            break;
        }
        if !charge(
            &mut trial.compute_units,
            affordable.len() * size * 6,
            compute_budget,
        ) {
            break;
        }
        let (candidates, identities) = meter.call("features", || {
            let mut candidates = Vec::new();
            let mut identities = BTreeSet::new();
            for test in affordable {
                if task.groups(&trial.belief, test)?.len() > 1 {
                    candidates
                        .push(json!({"id": test, "features": task.features(&trial.belief, test)?}));
                    identities.insert(test);
                }
            }
            Ok::<_, &'static str>((candidates, identities))
        })??;
        if candidates.is_empty() {
            trial.status = "unresolved_no_affordable_refinement";
            break;
        }
        let units = candidates.len() * if method == "learned" { 6 } else { 1 };
        if !charge(&mut trial.compute_units, units, compute_budget) {
            break;
        }
        let request = json!({"method": method, "weights": weights, "candidates": candidates});
        let reply = match meter.call("ranking_rpc", || rank(&request))? {
            Ok(reply) => reply,
            Err(failure) => {
                trial
                    .attempts
                    .push(json!({"request":request,"reply":null,"failure":failure}));
                trial.status = "processing_failure";
                break;
            }
        };
        let order: Option<Vec<_>> = reply["order"]
            .as_array()
            .and_then(|values| values.iter().map(Value::as_str).collect());
        let valid = reply.as_object().is_some_and(|object| object.len() == 2)
            && reply["worker_cpu_ns"].as_u64().is_some()
            && order.as_ref().is_some_and(|order| {
                order.len() == identities.len()
                    && order.iter().copied().collect::<BTreeSet<_>>() == identities
            });
        if !valid {
            trial
                .attempts
                .push(json!({"request":request,"reply":reply,"failure":"protocol"}));
            trial.status = "processing_failure";
            break;
        }
        let selected = order.ok_or("missing proposal order")?[0];
        let instrument = &task.tests[selected];
        let outcome = meter.call("observation", || observe(selected))??;
        trial.observation_units += usize::from(instrument.cost);
        trial.observation_reads += 1;
        let before = trial.belief.clone();
        meter.call("filtering", || {
            trial
                .belief
                .retain(|model| instrument.outcomes[*model] == outcome)
        })?;
        used.insert(
            task.tests
                .get_key_value(selected)
                .ok_or("unknown proposal")?
                .0
                .as_str(),
        );
        trial
            .attempts
            .push(json!({"request":request,"reply":reply,"failure":null}));
        trial
            .steps
            .push(json!({"before":before,"request":request,"reply":reply,
            "test":selected,"outcome":outcome,"after":trial.belief}));
        if trial.belief.is_empty() {
            trial.status = "inconsistent_evidence";
            break;
        }
    }
    for attempt in &trial.attempts {
        trial.rank_request_bytes += legacy_json(&attempt["request"])?.len();
        let reply = &attempt["reply"];
        if !reply.is_null() {
            trial.rank_reply_bytes += legacy_json(reply)?.len();
        }
        if let Some(cpu) = reply["worker_cpu_ns"].as_u64() {
            trial.worker_cpu_ns = trial
                .worker_cpu_ns
                .checked_add(cpu)
                .ok_or("worker CPU time overflow")?;
        } else {
            trial.worker_cpu_complete = false;
        }
    }
    for step in &trial.steps {
        trial.observation_json_bytes +=
            legacy_json(&json!({"test": step["test"], "outcome": step["outcome"]}))?.len();
    }
    trial.retained_trace_bytes = meter
        .call("serialization", || {
            legacy_json(&json!({
                "status": trial.status, "action": trial.action, "belief": trial.belief,
                "steps": trial.steps, "attempts": trial.attempts,
            }))
        })??
        .len();
    trial.costs = serde_json::to_value(meter.phases)?;
    Ok(trial)
}

fn charge(spent: &mut usize, units: usize, budget: usize) -> bool {
    if units > budget - *spent {
        return false;
    }
    *spent += units;
    true
}

/// Verify observations, retained beliefs, budgets and action safety independently.
pub fn check_action(task: &RankingTask, result: &Value, hidden: &str) -> bool {
    check_trace(task, result, hidden).is_some()
}

fn check_trace(task: &RankingTask, result: &Value, hidden: &str) -> Option<()> {
    let status = result.get("status")?.as_str()?;
    if !matches!(
        status,
        "certified_action"
            | "unresolved_compute_budget"
            | "unresolved_observation_budget"
            | "unresolved_no_affordable_refinement"
            | "processing_failure"
            | "inconsistent_evidence"
    ) || !task.models.iter().any(|model| model == hidden)
    {
        return None;
    }
    let mut compatible: Vec<_> = task.models.iter().map(String::as_str).collect();
    let models: BTreeSet<_> = compatible.iter().copied().collect();
    if models.len() != compatible.len()
        || task.actions.len() != models.len()
        || models
            .iter()
            .any(|model| task.actions.get(*model).is_none_or(Vec::is_empty))
        || task.tests.values().any(|test| {
            test.cost == 0
                || test.outcomes.len() != models.len()
                || models
                    .iter()
                    .any(|model| !test.outcomes.contains_key(*model))
        })
    {
        return None;
    }
    let mut used = BTreeSet::new();
    let mut spent = 0u64;
    for step in result.get("steps")?.as_array()? {
        let name = step.get("test")?.as_str()?;
        let instrument = task.tests.get(name)?;
        if !used.insert(name) || step.get("before")? != &json!(compatible) {
            return None;
        }
        let outcome = step.get("outcome")?.as_str()?;
        if outcome != instrument.outcomes.get(hidden)? {
            return None;
        }
        spent = spent.checked_add(u64::from(instrument.cost))?;
        compatible.retain(|model| instrument.outcomes[*model] == outcome);
        if compatible.is_empty() || step.get("after")? != &json!(compatible) {
            return None;
        }
    }
    if result.get("belief")? != &json!(compatible)
        || result.get("observation_units")?.as_u64()? != spent
        || result.get("observation_reads")?.as_u64()? != used.len() as u64
        || result.get("observation_budget")?.as_u64()? < spent
        || result.get("compute_budget")?.as_u64()? < result.get("compute_units")?.as_u64()?
    {
        return None;
    }
    let action = result.get("action")?;
    if status == "certified_action" {
        let action = action.as_str()?;
        if compatible
            .iter()
            .any(|model| !task.actions[*model].iter().any(|allowed| allowed == action))
        {
            return None;
        }
    } else if !action.is_null() {
        return None;
    }
    Some(())
}

#[derive(Default, Serialize)]
struct PhaseCost {
    calls: u64,
    wall_ns: u128,
    host_cpu_ns: u64,
}

struct Meter {
    measured: bool,
    phases: std::collections::BTreeMap<&'static str, PhaseCost>,
}

impl Meter {
    fn call<T>(&mut self, phase: &'static str, work: impl FnOnce() -> T) -> std::io::Result<T> {
        let started = if self.measured {
            Some((std::time::Instant::now(), crate::process_clock::cpu_ns()?))
        } else {
            None
        };
        let value = work();
        let cost = self.phases.entry(phase).or_default();
        cost.calls += 1;
        if let Some((wall, cpu)) = started {
            cost.wall_ns += wall.elapsed().as_nanos();
            cost.host_cpu_ns += crate::process_clock::cpu_ns()?.saturating_sub(cpu);
        }
        Ok(value)
    }
}
