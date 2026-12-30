//! Finite mathematical cases retained from the retired learn and lggr_guard trees.
//! DAG node IDs are also the Atlas claim IDs in this repository:
//! LGGR-C01/C02/C05/C07/C08/C10/C11/C22/C23/C29/C31/C32/C34.
//! Source disposition: dag/derivations/07_host_and_evidence/component_retirement.md.
//! AuthorityEffect: None. No agent loop, merge gate, memory service or sidecar.

use crate::{descent, history, minimax, q, selectors, streaming, Q};
use num_traits::Signed;
use serde_json::json;

/// Original two handoff observations from lesson 01. Refinement uses lesson 06's
/// explicit approval/isolation fields; success covers these two rows only.
pub fn handoff_rows(refined: bool) -> Vec<descent::Row> {
    [("task-a", 3, "dedicated"), ("task-b", 1, "shared")]
        .into_iter()
        .map(|(id, tier, isolation)| {
            let report = if refined {
                json!({"summary":"ship the etl job", "approval_tier":tier, "isolation":isolation})
            } else {
                json!({"summary":"ship the etl job"})
            };
            let query = if refined {
                json!({"approval_tier":tier, "isolation":isolation})
            } else {
                json!({"approval_tier":tier})
            };
            descent::Row {
                state_id: id.into(),
                report,
                query,
            }
        })
        .collect()
}

/// Lesson 02's three evaluator rows (C05).
pub fn defect_panel() -> [i8; 3] {
    [(true, true, false), (true, true, true), (false, true, true)]
        .map(|(a, b, g)| descent::evaluator_defect(a, b, g))
}

/// Lessons 03 and 08: endpoint admissibility does not undo an earlier excursion.
pub fn prefix_case() -> streaming::PrefixMonitor {
    let h = [0, 1, 2, 1];
    let mut m = streaming::PrefixMonitor::new(1);
    for p in h.windows(2) {
        m.step(p[1] - p[0]);
    }
    m
}

/// Lesson 07: one output on the coarse fiber {0,1}; exact rational errors.
pub fn coarse_errors() -> Vec<Q> {
    [q(0), Q::new(1.into(), 2.into()), q(1)]
        .iter()
        .map(|z| z.abs().max((q(1) - z).abs()))
        .collect()
}

/// Two supplied state transformations from lggr_guard/demo.py. Each alone
/// preserves the precheck, while enabling configuration AND the fast profile
/// disables it. This is a C05 counterexample, not an operational merge gate.
pub fn composition_case() -> ([bool; 2], bool, i8) {
    let passes = |configurable: bool, fast: bool| !(configurable && fast);
    let singles = [passes(true, false), passes(false, true)];
    let global = passes(true, true);
    (
        singles,
        global,
        descent::evaluator_defect(singles[0], singles[1], global),
    )
}

/// Exact rational port of threshold 0.80 reduced by 0.03 three times, budget
/// 0.05 from the fixed anchor. C08/C10 supplied-instance arithmetic.
pub fn threshold_excursion() -> Option<usize> {
    let anchor = Q::new(80.into(), 100.into());
    let budget = Q::new(5.into(), 100.into());
    let step = Q::new(3.into(), 100.into());
    (1..=3).find(|i| (&anchor - (&anchor - &step * q(*i as i64))).abs() > budget)
}

/// Original four finite hypotheses from the check-selector recipe. Columns are
/// unit_a, unit_b, lint, schema, fee_e2e. C32/C34; no performance claim.
pub fn selection_space() -> selectors::Space {
    selectors::Space {
        predicted: vec![
            vec![1, 1, 1, 1, 1],
            vec![1, 1, 1, 0, 1],
            vec![1, 1, 1, 1, 0],
            vec![1, 0, 1, 0, 0],
        ],
        verdict: vec![true, false, false, false],
    }
}

pub const CHECKS: [(&str, u64); 5] = [
    ("unit_a", 1),
    ("unit_b", 1),
    ("lint", 1),
    ("schema", 2),
    ("fee_e2e", 2),
];

/// Feed faithful outcomes from a supplied row, not from an external tool.
pub fn selection_case(world: usize, budget: u64) -> (Vec<usize>, u64, selectors::Decision) {
    let s = selection_space();
    assert!(world < s.verdict.len());
    let mut obs = Vec::new();
    let mut spent = 0;
    while let Some(c) = s.select_check(&obs, &CHECKS, budget - spent).unwrap() {
        obs.push((c, s.predicted[world][c]));
        spent += CHECKS[c].1;
    }
    (
        obs.iter().map(|(c, _)| *c).collect(),
        spent,
        s.host_rule(&obs),
    )
}

/// Reuse the existing minimax kernel for the coarse and refined two-point tables.
pub fn refinement_floors() -> (i64, i64) {
    (
        minimax::doubled_floor(&[(0, 0), (0, 1)]),
        minimax::doubled_floor(&[(0, 0), (1, 1)]),
    )
}

/// Lesson 06's supplied stage history, checked with the existing history kernel.
pub fn boundary_history() -> bool {
    history::local_steps_ok(&[0, 1, 2, 3], 1) && history::every_prefix_ok(&[0, 1, 2, 3], 3)
}
