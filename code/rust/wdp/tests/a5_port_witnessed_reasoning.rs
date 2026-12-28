//! EPIC000 A5 — the EPIC port test's inputs, migrated to the canonical checker.
//!
//! The EPIC's named port test, `executable_reasoning_proof_and_countermodel`
//! in `code/rust/tests/port/standalone_calculi.rs` (line 940), was never
//! Cargo-discovered: the port file has no imports for the calculi API it
//! uses, no `[[test]]` target names it, and the standalone checker it called
//! hangs off an explicitly uncompiled orphan module tree
//! (`code/rust/wdp/mod.rs`). This target is the discovered home for that
//! test's inputs. Before the migration (previous commit on this branch) the
//! same inputs ran here against the standalone signed-i64 checker
//! (`code/rust/wdp/standalone_calculi/witnessed_reasoning.rs`); the verdict
//! table was 20/20 as the port test asserts. This file now runs the SAME
//! inputs against the canonical checker, `engine_wdp::witnessed_reasoning`
//! (usize indices), and the per-input verdicts must agree with the baseline
//! on every input.
//!
//! Signed indices vs naturals. The standalone checker indexes atoms, facts,
//! rules and goals with signed `i64` and rejects out-of-range values inside
//! the checker (`FiniteTheory::in_range`: `i >= 0 && (i as u64) < atoms.len()`).
//! The canonical checker — like the Lean `ExecutableReasoning` it mirrors —
//! indexes with `usize`, the Rust image of Lean's `Nat`: negative values are
//! unrepresentable. The conversion therefore lives HERE, in the caller:
//! every signed index is converted with `usize::try_from` before the checker
//! is called. A negative index fails the conversion and the input is
//! REJECTED at this boundary — never wrapped (`as usize`), never absoluted,
//! never saturated to 0. An index at or above the atom count converts fine
//! and is rejected by the checker's own range guards
//! (`goal >= theory.atoms.len()`, `Theory::valid`). Either way the verdict
//! is rejection, matching the standalone checker's `false` on every
//! out-of-range input in the battery below.

use engine_wdp::witnessed_reasoning::{
    check_countermodel, check_proof, Countermodel, Proof, ProofStep, Rule, Theory,
};

/// One signed index -> the corresponding natural, or rejection (`None`).
/// This is the entire signed-to-natural boundary: `try_from` fails exactly
/// on negative values (and, on narrower targets, on values above
/// `usize::MAX`); both are rejections, never wraps.
fn nat(i: i64) -> Option<usize> {
    usize::try_from(i).ok()
}

/// The port test's signed graph theory, converted. `build_graph_theory`
/// in the standalone checker builds: fact `start`, one rule `u -> v` per
/// edge. Any negative index anywhere rejects the whole theory (`None`).
fn graph_theory(atoms: &[&str], edges: &[(i64, i64)], start: i64) -> Option<Theory> {
    Some(Theory {
        atoms: atoms.iter().map(|s| s.to_string()).collect(),
        facts: vec![nat(start)?],
        rules: edges
            .iter()
            .map(|&(u, v)| {
                Some(Rule {
                    premises: vec![nat(u)?],
                    conclusion: nat(v)?,
                })
            })
            .collect::<Option<Vec<_>>>()?,
    })
}

fn graph_ft() -> Option<Theory> {
    graph_theory(&["v0", "v1", "v2", "v3"], &[(0, 1), (1, 2)], 0)
}

/// A signed proof step, converted. `rule: None` (a fact step) stays `None`;
/// `Some(r)` must convert. Any negative index rejects the step (`None`).
fn conv_step(c: i64, r: Option<i64>, p: &[i64]) -> Option<ProofStep> {
    Some(ProofStep {
        conclusion: nat(c)?,
        rule: match r {
            None => None,
            Some(r) => Some(nat(r)?),
        },
        premises: p.iter().map(|&x| nat(x)).collect::<Option<Vec<_>>>()?,
    })
}

/// Proof verdict for signed inputs: conversion failure is rejection
/// (false) at the caller boundary; converted inputs go to the canonical
/// checker, whose own guards reject the remaining out-of-range cases.
fn proof_verdict(theory: &Theory, goal: i64, steps: &[(i64, Option<i64>, &[i64])]) -> bool {
    let Some(goal) = nat(goal) else {
        return false;
    };
    let Some(steps) = steps
        .iter()
        .map(|&(c, r, p)| conv_step(c, r, p))
        .collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    let proof = Proof {
        theory: theory.clone(),
        goal,
        steps,
    };
    check_proof(theory, goal, &proof)
}

fn countermodel_verdict(theory: &Theory, goal: i64, values: &[bool]) -> bool {
    let Some(goal) = nat(goal) else {
        return false;
    };
    let model = Countermodel {
        theory: theory.clone(),
        goal,
        values: values.to_vec(),
    };
    check_countermodel(theory, goal, &model)
}

fn validity_verdict(theory: &Option<Theory>) -> bool {
    theory.as_ref().is_some_and(|t| t.valid())
}

#[test]
fn a5_migrated_port_inputs_canonical_usize() {
    let ft = graph_ft().expect("the port theory's indices are all in range");
    let good_steps: [(i64, Option<i64>, &[i64]); 3] = [
        (0, None, &[]),
        (1, Some(0), &[0]),
        (2, Some(1), &[1]),
    ];

    // --- The port test's own inputs. IDs and expected verdicts are the
    // baseline's (standalone i64 checker, previous commit): agreement is
    // required on EVERY row.
    let mut results: Vec<(&str, bool, bool)> = Vec::new(); // (id, actual, baseline)
    results.push(("P1 ft.is_valid()", validity_verdict(&graph_ft()), true));
    results.push((
        "P2 check_proof(ft, 2, good proof)",
        proof_verdict(&ft, 2, &good_steps),
        true,
    ));
    results.push((
        "P3 check_countermodel(ft, 2, [T,T,F,F])",
        countermodel_verdict(&ft, 2, &[true, true, false, false]),
        false,
    ));
    results.push((
        "P4 check_countermodel(ft, 3, [T,T,T,F])",
        countermodel_verdict(&ft, 3, &[true, true, true, false]),
        true,
    ));
    results.push((
        "P5 check_proof(ft, 3, bad proof)",
        proof_verdict(&ft, 3, &[(0, None, &[]), (3, Some(0), &[0])]),
        false,
    ));
    // P6 was `replay_steps(...) == Some([0,1,2])` in the standalone checker.
    // The canonical checker has no replay helper; the content of that check
    // — these steps derive exactly 0, 1, 2 in order and end at the goal —
    // is what P2's check_proof verifies. Recorded here as its own row so
    // the agreement table stays one-to-one with the baseline.
    results.push((
        "P6 replay content, via check_proof(ft, 2, good proof)",
        proof_verdict(&ft, 2, &good_steps),
        true,
    ));
    // P7 was `check_step(ft, [], step(1, Some(0), [0])) == false`: a rule
    // step whose premise has not been derived yet. Canonical counterpart:
    // that step as the FIRST step of a proof of 1 — its premise names step
    // position 0, which is not an earlier step, so the proof is rejected.
    results.push((
        "P7 premature rule step as first proof step",
        proof_verdict(&ft, 1, &[(1, Some(0), &[0])]),
        false,
    ));
    let disconnected = graph_theory(&["v0", "v1", "v2"], &[(0, 1)], 0)
        .expect("the disconnected theory's indices are all in range");
    results.push((
        "P8 disconnected countermodel goal 2 [T,T,F]",
        countermodel_verdict(&disconnected, 2, &[true, true, false]),
        true,
    ));
    let dup = graph_theory(&["v0", "v0"], &[], 0);
    results.push(("P9 dup atoms is_valid()", validity_verdict(&dup), false));

    // --- Index battery (same inputs as the baseline). Negative indices are
    // rejected by `nat` at this caller boundary; boundary and large indices
    // are rejected by the canonical checker's own guards. No input may
    // panic, wrap, or saturate.
    results.push((
        "B1 negative goal -1 (proof)",
        proof_verdict(&ft, -1, &good_steps),
        false,
    ));
    results.push((
        "B2 negative step conclusion -1",
        proof_verdict(
            &ft,
            2,
            &[(-1, None, &[]), (1, Some(0), &[0]), (2, Some(1), &[1])],
        ),
        false,
    ));
    results.push((
        "B3 negative rule index -1",
        proof_verdict(
            &ft,
            2,
            &[(0, None, &[]), (1, Some(-1), &[0]), (2, Some(1), &[1])],
        ),
        false,
    ));
    results.push((
        "B4 negative premise index -1",
        proof_verdict(
            &ft,
            2,
            &[(0, None, &[]), (1, Some(0), &[-1]), (2, Some(1), &[1])],
        ),
        false,
    ));
    results.push((
        "B5 boundary goal 4 == atom count (proof)",
        proof_verdict(&ft, 4, &good_steps),
        false,
    ));
    results.push((
        "B6 boundary goal 4 == atom count (countermodel)",
        countermodel_verdict(&ft, 4, &[true, true, true, false]),
        false,
    ));
    results.push((
        "B7 large goal i64::MAX (proof)",
        proof_verdict(&ft, i64::MAX, &good_steps),
        false,
    ));
    results.push((
        "B8 large goal i64::MAX (countermodel)",
        countermodel_verdict(&ft, i64::MAX, &[true, true, true, false]),
        false,
    ));
    // Largest valid index (atom count - 1 = 3) accepted: that is P4.
    let neg_fact = graph_theory(&["v0", "v1", "v2", "v3"], &[(0, 1), (1, 2)], -1);
    results.push(("B9 theory with fact -1 is_valid()", validity_verdict(&neg_fact), false));
    let boundary_fact = {
        let mut t = graph_ft().unwrap();
        t.facts = vec![4];
        Some(t)
    };
    results.push((
        "B10 theory with fact 4 == atom count is_valid()",
        validity_verdict(&boundary_fact),
        false,
    ));
    let large_fact = {
        let mut t = graph_ft().unwrap();
        t.facts = vec![usize::try_from(i64::MAX).unwrap()];
        Some(t)
    };
    results.push((
        "B11 theory with fact i64::MAX is_valid()",
        validity_verdict(&large_fact),
        false,
    ));

    for (id, actual, baseline) in &results {
        println!("A5-MIGRATED {id} => {actual} (baseline {baseline})");
        assert_eq!(*actual, *baseline, "{id}");
    }
    println!("A5-MIGRATED total {} inputs", results.len());
}
