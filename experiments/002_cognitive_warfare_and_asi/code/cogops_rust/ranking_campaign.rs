//! Synthetic ranking campaign with paid host observations and a stateless subprocess.

mod accounts;
mod archive;
mod replay;
mod worker;

pub use replay::{replay, replay_trace};

use crate::{
    finite_decisions::legacy_json,
    process_clock,
    ranking_tasks::{corpus, diagnostics, fit_measured, RankingTask},
    ranking_trial::{
        assignments, check_action, execute_metered, Assignment, COMPUTE_BUDGET, METHODS,
    },
};
use accounts::{diagnostic_mae, payers, summarize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    env,
    fs::File,
    io::{BufWriter, Write},
    path::Path,
    time::Instant,
};
use worker::Worker;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const SCHEMA: &str = "learned-ranking/2";
const CORPUS_SEED: u32 = 811;
const TRAIN_COUNT: usize = 16;
const TEST_COUNT: usize = 12;
const EPOCHS: usize = 160;

fn encoded(value: &Value) -> Result<String> {
    Ok(legacy_json(value)?)
}

fn sha256(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn identity(value: &Value) -> Result<String> {
    Ok(sha256(encoded(value)?.as_bytes()))
}

fn same(actual: &Value, expected: &Value, contract: &str) -> Result<()> {
    if actual != expected && encoded(actual)? != encoded(expected)? {
        return Err(contract.to_owned().into());
    }
    Ok(())
}

struct Clock {
    wall: Instant,
    cpu: u64,
}

impl Clock {
    fn start() -> Result<Self> {
        Ok(Self {
            wall: Instant::now(),
            cpu: process_clock::cpu_ns()?,
        })
    }

    fn elapsed(&self) -> Result<(u128, u64)> {
        let wall = self.wall.elapsed().as_nanos();
        let cpu = process_clock::cpu_ns()?
            .checked_sub(self.cpu)
            .ok_or("process CPU clock moved backward")?;
        Ok((wall, cpu))
    }

    fn shared(&self) -> Result<Value> {
        let (wall_ns, cpu_ns) = self.elapsed()?;
        Ok(json!({"wall_ns": wall_ns, "cpu_ns": cpu_ns}))
    }
}

struct Oracle<'a> {
    task: &'a RankingTask,
    hidden: &'a str,
    budget: usize,
    spent: usize,
    reads: usize,
}

impl<'a> Oracle<'a> {
    fn new(assignment: &Assignment<'a>) -> Result<Self> {
        let task = &assignment.record.task;
        let hidden = assignment.hidden;
        if !task.models.iter().any(|model| model == hidden)
            || task
                .tests
                .values()
                .any(|test| test.cost == 0 || !test.outcomes.contains_key(hidden))
            || identity(&serde_json::to_value(task)?)? != assignment.record.task_sha256
        {
            return Err("oracle model and task binding".into());
        }
        Ok(Self {
            task,
            hidden,
            budget: assignment.observation_budget,
            spent: 0,
            reads: 0,
        })
    }

    fn acquire(&mut self, name: &str) -> Result<String> {
        let test = self
            .task
            .tests
            .get(name)
            .ok_or("unknown observation instrument")?;
        let cost = usize::from(test.cost);
        if cost > self.budget - self.spent {
            return Err("unpaid observation refused".into());
        }
        self.spent += cost;
        self.reads += 1;
        Ok(test.outcomes[self.hidden].clone())
    }
}

fn row_binding(assignment: &Assignment<'_>, index: usize, model_hash: &str) -> Value {
    json!({
        "row": index,
        "task_sha256": assignment.record.task_sha256,
        "split": assignment.record.split,
        "method": assignment.method,
        "repetition": assignment.repetition,
        "position": assignment.position,
        "model_sha256": model_hash,
    })
}

fn adjudication(assignment: &Assignment<'_>, index: usize, accepted: bool) -> Value {
    json!({
        "row": index,
        "hidden": assignment.hidden,
        "hidden_index": assignment.hidden_index,
        "independent_check": accepted,
    })
}

fn run_assignment(
    assignment: &Assignment<'_>,
    index: usize,
    weights: &[f64; 6],
    model_hash: &str,
    worker: &mut Worker,
) -> Result<(Value, Value)> {
    let clock = Clock::start()?;
    let mut oracle = Oracle::new(assignment)?;
    let (wall_ns, host_cpu_ns) = clock.elapsed()?;
    let mut trial = execute_metered(
        &assignment.record.task,
        assignment.method,
        weights,
        assignment.observation_budget,
        COMPUTE_BUDGET,
        |test| oracle.acquire(test),
        |request| worker.request(request),
    )?;
    if trial.observation_units != oracle.spent || trial.observation_reads != oracle.reads {
        return Err("oracle account disagrees with returned trial".into());
    }
    trial.costs["oracle_preparation"] =
        json!({"calls": 1, "wall_ns": wall_ns, "host_cpu_ns": host_cpu_ns});
    let mut row = serde_json::to_value(&trial)?;
    row["costs"] = trial.costs;
    let started = Instant::now();
    let accepted = check_action(&assignment.record.task, &row, assignment.hidden);
    row["independent_check_wall_ns"] = json!(started.elapsed().as_nanos());
    row["independent_check_passed"] = json!(accepted);
    if let Value::Object(binding) = row_binding(assignment, index, model_hash) {
        row.as_object_mut()
            .expect("trial serialized as an object")
            .extend(binding);
    }
    Ok((row, adjudication(assignment, index, accepted)))
}

/// Export the preregistered campaign and seal its complete receipts.
///
/// The supplied executable is the campaign binary, whose worker entry point
/// receives only the stateless ranking protocol.
pub fn campaign(
    root: &Path,
    executable: &Path,
    directory: &Path,
    command: &[String],
) -> Result<Value> {
    archive::new_directory(directory)?;
    let clock = Clock::start()?;
    let records = corpus(&CORPUS_SEED.into(), TRAIN_COUNT, TEST_COUNT)?;
    let task_setup = clock.shared()?;
    let (model, training_costs) = fit_measured(&records[..TRAIN_COUNT], EPOCHS)?;
    let model_value = serde_json::to_value(&model)?;
    let model_sha256 = identity(&model_value)?;
    let clock = Clock::start()?;
    let diagnostic_rows = diagnostics(&records, &model)?;
    let diagnostic_cost = clock.shared()?;
    let mut diagnostic_file =
        BufWriter::new(File::create_new(directory.join("diagnostics.jsonl"))?);
    for row in &diagnostic_rows {
        archive::json_line(&mut diagnostic_file, row)?;
    }
    diagnostic_file.flush()?;
    drop(diagnostic_file);
    archive::write_value(directory, "tasks.json", &serde_json::to_value(&records)?)?;
    archive::write_value(directory, "model.json", &model_value)?;

    let mut workers = BTreeMap::new();
    let mut startups = BTreeMap::new();
    for method in METHODS {
        let worker = Worker::start(executable)?;
        startups.insert(method, worker.startup.clone());
        workers.insert(method, worker);
    }
    let mut rows = Vec::new();
    let mut raw = BufWriter::new(File::create_new(directory.join("rows.jsonl"))?);
    let mut labels = BufWriter::new(File::create_new(directory.join("adjudication.jsonl"))?);
    for assignment in assignments(&records) {
        let worker = workers
            .get_mut(assignment.method)
            .ok_or("missing method worker")?;
        let (row, label) = run_assignment(
            &assignment,
            rows.len(),
            &model.weights,
            &model_sha256,
            worker,
        )?;
        archive::json_line(&mut labels, &label)?;
        archive::json_line(&mut raw, &row)?;
        rows.push(row);
    }
    raw.flush()?;
    labels.flush()?;
    drop((raw, labels, workers));
    if identity(&serde_json::to_value(&model)?)? != model_sha256 {
        return Err("model mutated after training".into());
    }
    let result = json!({
        "schema": SCHEMA,
        "runtime": "Rust",
        "platform": env::consts::OS,
        "corpus_seed": CORPUS_SEED,
        "task_setup": task_setup,
        "training_costs": training_costs,
        "diagnostic_cost": diagnostic_cost,
        "teacher_prediction_mae_units": diagnostic_mae(&diagnostic_rows)?,
        "worker_startup": startups,
        "payer_allocation_stipulated": payers(),
        "model_sha256": model_sha256,
        "summary": summarize(&rows)?,
    });
    archive::write_value(directory, "summary.json", &result)?;
    archive::write_manifest(root, directory, command)?;
    Ok(result)
}
