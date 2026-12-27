use super::{Result, METHODS};
use crate::process_clock;
use num_bigint::BigUint;
use serde::Serialize;
use serde_json::{json, Map, Number, Value};
use std::{collections::BTreeMap, time::Instant};

#[derive(Clone, Copy)]
pub(super) enum Phase {
    Acquisition,
    Representation,
    InitialDecision,
    Repair,
    FinalDecision,
    VerificationCommon,
    VerificationReceipt,
    Serialization,
}

pub(super) const PHASES: [Phase; 8] = [
    Phase::Acquisition,
    Phase::Representation,
    Phase::InitialDecision,
    Phase::Repair,
    Phase::FinalDecision,
    Phase::VerificationCommon,
    Phase::VerificationReceipt,
    Phase::Serialization,
];

impl Phase {
    pub const fn labels(self) -> (&'static str, &'static str) {
        match self {
            Self::Acquisition => ("acquisition", "collector"),
            Self::Representation => ("representation", "collector"),
            Self::InitialDecision => ("initial_decision", "operator"),
            Self::Repair => ("repair", "operator"),
            Self::FinalDecision => ("final_decision", "operator"),
            Self::VerificationCommon => ("verification_common", "reviewer"),
            Self::VerificationReceipt => ("verification_receipt", "reviewer"),
            Self::Serialization => ("serialization", "institution"),
        }
    }
}

pub(super) const COUNTS: [&str; 7] = [
    "acquisition_reads",
    "acquired_json_bytes",
    "repair_requests",
    "message_count",
    "transmitted_json_bytes",
    "review_material_json_bytes",
    "retained_jsonl_bytes",
];

pub(super) fn payers() -> Value {
    json!(PHASES
        .map(Phase::labels)
        .into_iter()
        .collect::<BTreeMap<_, _>>())
}

pub(super) struct Clock {
    wall: Instant,
    cpu: u64,
}

impl Clock {
    pub fn start() -> Result<Self> {
        Ok(Self {
            wall: Instant::now(),
            cpu: process_clock::cpu_ns()?,
        })
    }

    pub fn elapsed(&self) -> Result<(u128, u64)> {
        let wall = self.wall.elapsed().as_nanos();
        let cpu = process_clock::cpu_ns()?
            .checked_sub(self.cpu)
            .ok_or("process CPU clock moved backward")?;
        Ok((wall, cpu))
    }
}

#[derive(Clone, Copy, Default, Serialize)]
struct Cost {
    wall_ns: u128,
    cpu_ns: u64,
    calls: u64,
}

#[derive(Default)]
pub(super) struct Meter {
    costs: [Cost; PHASES.len()],
}

impl Meter {
    pub fn call<T>(&mut self, phase: Phase, work: impl FnOnce() -> Result<T>) -> Result<T> {
        let clock = Clock::start()?;
        let result = work()?;
        let (wall, cpu) = clock.elapsed()?;
        let cost = &mut self.costs[phase as usize];
        cost.wall_ns += wall;
        cost.cpu_ns += cpu;
        cost.calls += 1;
        Ok(result)
    }

    pub fn costs(&self) -> Value {
        json!(PHASES
            .into_iter()
            .map(|phase| { (phase.labels().0, self.costs[phase as usize]) })
            .collect::<BTreeMap<_, _>>())
    }
}

pub(super) fn nonnegative_int(value: &Value) -> Result<BigUint> {
    let token = value
        .as_number()
        .ok_or("nonnegative exact integer required")?
        .as_str();
    if token == "-0" {
        return Ok(BigUint::ZERO);
    }
    BigUint::parse_bytes(token.as_bytes(), 10)
        .ok_or_else(|| "nonnegative exact integer required".into())
}

fn json_int(value: BigUint) -> Result<Value> {
    Ok(Value::Number(value.to_string().parse::<Number>()?))
}

fn sum_ints<'a>(mut values: impl Iterator<Item = &'a Value>) -> Result<Value> {
    let sum = values.try_fold(BigUint::ZERO, |sum, value| {
        Ok::<_, Box<dyn std::error::Error>>(sum + nonnegative_int(value)?)
    })?;
    json_int(sum)
}

fn median(mut times: Vec<BigUint>) -> Result<Value> {
    if times.is_empty() {
        return Err("missing timing group".into());
    }
    times.sort_unstable();
    let middle = times.len() / 2;
    if times.len() % 2 == 1 {
        return json_int(times.swap_remove(middle));
    }
    // Python's median retains a float for even groups and an integer for odd groups.
    // Divide exactly in decimal before rounding to binary64.
    let sum = &times[middle - 1] + &times[middle];
    let whole = &sum >> 1usize;
    let fractional = if sum.bit(0) { "5" } else { "0" };
    let value = format!("{whole}.{fractional}").parse::<f64>()?;
    Ok(Value::Number(
        Number::from_f64(value).ok_or("median timing out of range")?,
    ))
}

pub(super) fn summarize(rows: &[Value]) -> Result<Value> {
    let mut summary = Map::new();
    for method in METHODS {
        let group: Vec<_> = rows
            .iter()
            .filter(|row| row["method"] == method.as_str())
            .collect();
        let mut totals = Map::new();
        totals.insert("cases".into(), json!(group.len()));
        totals.insert(
            "correct".into(),
            json!(group.iter().filter(|row| row["correct"] == true).count()),
        );
        for count in COUNTS {
            totals.insert(count.into(), sum_ints(group.iter().map(|row| &row[count]))?);
        }
        let mut costs = Map::new();
        for phase in PHASES {
            let name = phase.labels().0;
            let phase_cost = |metric| sum_ints(group.iter().map(|row| &row["costs"][name][metric]));
            costs.insert(name.into(), json!({
                "wall_ns": phase_cost("wall_ns")?,
                "cpu_ns": phase_cost("cpu_ns")?,
                "calls": phase_cost("calls")?,
                "median_wall_ns": median(group.iter().map(|row| nonnegative_int(&row["costs"][name]["wall_ns"])).collect::<Result<Vec<_>>>()?)?,
            }));
        }
        totals.insert("costs".into(), Value::Object(costs));
        summary.insert(method.as_str().into(), Value::Object(totals));
    }
    Ok(Value::Object(summary))
}
