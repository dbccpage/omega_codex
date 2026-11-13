//! Chapter 22: replays chapters 1 to 21 and stops at the first refusal.
//!
//! Port of `ch22_synthesis_calculus.py` (reconstructed from the Python). Python's
//! report key `tripartite_closure_verified` was a literal and is not reproduced; the
//! report records only how many chapters replayed.
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use super::*;
use crate::wdp::core_types::{Outcome, Refused, Value};

/// Evaluators of chapters 1 to 21, in order.
pub const CHAPTERS_1_TO_21: [(u32, fn() -> Outcome<ChapterReport>); 21] = [
    (1, evaluate_ch01),
    (2, evaluate_ch02),
    (3, evaluate_ch03),
    (4, evaluate_ch04),
    (5, evaluate_ch05),
    (6, evaluate_ch06),
    (7, evaluate_ch07),
    (8, evaluate_ch08),
    (9, evaluate_ch09),
    (10, evaluate_ch10),
    (11, evaluate_ch11),
    (12, evaluate_ch12),
    (13, evaluate_ch13),
    (14, evaluate_ch14),
    (15, evaluate_ch15),
    (16, evaluate_ch16),
    (17, evaluate_ch17),
    (18, evaluate_ch18),
    (19, evaluate_ch19),
    (20, evaluate_ch20),
    (21, evaluate_ch21),
];

pub fn replay_all_canonical_chapters() -> Outcome<BTreeMap<u32, ChapterReport>> {
    let mut out = BTreeMap::new();
    for (n, f) in CHAPTERS_1_TO_21 {
        let r = f().map_err(|e| Refused::new(e.code, format!("Chapter {n} replay failed: {}", e.message)))?;
        out.insert(n, r);
    }
    Ok(out)
}

pub fn evaluate_ch22() -> Outcome<ChapterReport> {
    let replay = replay_all_canonical_chapters()?;
    Ok(report([
        ("chapter", Value::from(22i64)),
        ("master_synthesis_replayed_chapters", Value::from(replay.len())),
    ]))
}
