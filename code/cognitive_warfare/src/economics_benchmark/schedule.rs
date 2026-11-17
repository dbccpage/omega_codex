use super::Result;
use crate::recorded_random::RecordedRandom;
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};
use serde_json::Number;
use std::collections::HashSet;

#[derive(Clone, Copy, Debug, Deserialize, Eq, Hash, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Method {
    FullInformation,
    CompressedWithRepair,
    ExecutableObligations,
}

impl Method {
    pub const fn as_str(self) -> &'static str {
        match self {
            Method::FullInformation => "full_information",
            Method::CompressedWithRepair => "compressed_with_repair",
            Method::ExecutableObligations => "executable_obligations",
        }
    }

    pub(super) const fn is_full(self) -> bool {
        matches!(self, Method::FullInformation)
    }
}

pub const METHODS: [Method; 3] = [
    Method::FullInformation,
    Method::CompressedWithRepair,
    Method::ExecutableObligations,
];

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Source {
    pub snapshot: String,
    pub total: i64,
    pub b: i64,
}

impl Source {
    pub(super) fn validate(&self) -> Result<()> {
        if self.snapshot.is_empty() || self.total != 100 || !(-20..=100).contains(&self.b) {
            return Err("source outside reserve experiment".into());
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Cell {
    pub state_index: i64,
    pub repetition: usize,
    pub position: usize,
    pub method: Method,
    pub source: Source,
}

/// Reproduce the ordered cells and opaque snapshot labels of the v3 protocol.
pub fn design(repetitions: usize, seed: &Number, states: &[i64]) -> Result<Vec<Cell>> {
    if !(1..=60).contains(&repetitions) {
        return Err("repetitions must be 1..60".into());
    }
    if states.is_empty()
        || states.iter().any(|state| !(0..=120).contains(state))
        || states.iter().copied().collect::<HashSet<_>>().len() != states.len()
    {
        return Err("distinct state indices must lie in 0..120".into());
    }
    let seed: BigInt = seed
        .as_str()
        .parse()
        .map_err(|_| "seed must be an integer")?;
    let mut rng = RecordedRandom::from_integer(&seed);
    let [a, b, c] = METHODS;
    let mut orders = [
        [a, b, c],
        [a, c, b],
        [b, a, c],
        [b, c, a],
        [c, a, b],
        [c, b, a],
    ];
    let mut schedule = Vec::with_capacity(states.len() * repetitions * METHODS.len());
    for &state in states {
        for index in (1..orders.len()).rev() {
            orders.swap(index, rng.below((index + 1) as u32) as usize);
        }
        let source = Source {
            snapshot: format!("synthetic-economics-{:032x}", rng.bits128()),
            total: 100,
            b: 100 - state,
        };
        for repetition in 0..repetitions {
            for (position, method) in orders[repetition % orders.len()].into_iter().enumerate() {
                schedule.push(Cell {
                    state_index: state,
                    repetition,
                    position,
                    method,
                    source: source.clone(),
                });
            }
        }
    }
    Ok(schedule)
}
