//! EPIC000 A5 — the EPIC port test's inputs, migrated to the canonical checker.
//!
//! The EPIC's named port test, `executable_reasoning_proof_and_countermodel`
//! in `code/rust/tests/port/standalone_calculi.rs` (line 940), was never
//! Cargo-discovered: the port file has no imports for the calculi API it
//! uses, no `[[test]]` target names it, and the standalone checker it called
//! hangs off an explicitly uncompiled orphan module tree
//! (`code/rust/wdp/mod.rs`). This target is the discovered home for that
//! test's inputs.
//!
//! Differential accounting (revised after independent review of PR #1768).
//! Every comparison row below is executed LIVE against both checkers on
//! the same signed input: the standalone signed-i64 checker
//! (`code/rust/wdp/standalone_calculi/witnessed_reasoning.rs`, included by
//! path below, unmodified — the same harness pattern as this branch's
//! baseline commit) and the canonical checker
//! `engine_wdp::witnessed_reasoning` (usize indices), which is the checker
//! the migrated caller actually uses. A comparison row counts only when
//! both verdicts were produced and agree with the expected verdict.
//! Rows only one checker can express are recorded separately and are NOT
//! counted as comparisons: P6's standalone `replay_steps` observation and
//! P7's standalone `check_step` observation are standalone-only; their
//! canonical counterparts are canonical-only, and the canonical P6 row is
//! a DUPLICATED observation (it executes exactly P2's `check_proof`
//! expression), recorded so the table stays one-to-one with the baseline
//! — it is not independent equivalence evidence.
//!
//! Signed indices vs naturals. The standalone checker indexes atoms, facts,
//! rules and goals with signed `i64` and rejects out-of-range values inside
//! the checker (`FiniteTheory::in_range`: `i >= 0 && (i as u64) < atoms.len()`).
//! The canonical checker — like the Lean `ExecutableReasoning` it mirrors —
//! indexes with `usize`, the Rust image of Lean's `Nat`: negative values are
//! unrepresentable. The conversion therefore lives HERE, in the caller:
//! every signed index is converted with `usize::try_from` (see `nat`)
//! before the checker is called. A negative index fails the conversion and
//! the input is REJECTED at this boundary — never wrapped (`as usize`),
//! never absoluted, never saturated to 0. An index at or above the atom
//! count converts fine and is rejected by the checker's own range guards
//! (`goal >= theory.atoms.len()`, `Theory::valid`). Either way the verdict
//! is rejection, matching the standalone checker's `false` on every
//! out-of-range input in the battery below. No conversion result is ever
//! `unwrap`ed in this file: on a narrower target `i64::MAX` fails
//! `usize::try_from`, and that failure must surface as rejection
//! (`None` -> invalid input), never as a panic.

use engine_wdp::witnessed_reasoning::{
    check_countermodel, check_proof, Countermodel, Proof, ProofStep, Rule, Theory,
};

// ---------------------------------------------------------------------------
// Baseline oracle: the standalone i64 checker, included by path, unmodified.
// Its only external hook is `super::outcome::{refuse, Outcome, RefusalCode}`,
// which in the orphan tree is a re-export shim over `core_types`; the minimal
// local mirror below supplies exactly the three variants and shapes the file
// uses, so the included file compiles whole. No checker logic lives here.
// (Same harness pattern as this branch's baseline commit.)
// ---------------------------------------------------------------------------

pub mod outcome {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum RefusalCode {
        InvalidInput,
        CertificateMismatch,
        BudgetExhausted,
    }
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Refused {
        pub code: RefusalCode,
        pub message: String,
    }
    pub type Outcome<T> = Result<T, Refused>;
    pub fn refuse<T>(code: RefusalCode, message: impl Into<String>) -> Outcome<T> {
        Err(Refused {
            code,
            message: message.into(),
        })
    }
}

#[path = "../standalone_calculi/witnessed_reasoning.rs"]
pub mod standalone_witnessed_reasoning;

use standalone_witnessed_reasoning::{
    build_graph_theory, check_countermodel_certificate, check_proof_certificate, check_step,
    replay_steps, FiniteTheory, IndexStep, ModelCertificate, ProofCertificate,
};

// ---------------------------------------------------------------------------
// Canonical side: signed inputs converted at this caller boundary.
// ---------------------------------------------------------------------------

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

// ---------------------------------------------------------------------------
// Standalone side: the same signed inputs, fed to the i64 checker directly.
// ---------------------------------------------------------------------------

fn s_graph_ft() -> FiniteTheory {
    build_graph_theory(&["v0", "v1", "v2", "v3"], &[(0, 1), (1, 2)], 0)
}

fn s_steps(steps: &[(i64, Option<i64>, &[i64])]) -> Vec<IndexStep> {
    steps
        .iter()
        .map(|&(c, r, p)| IndexStep {
            conclusion: c,
            rule: r,
            premises: p.to_vec(),
        })
        .collect()
}

fn s_proof_verdict(theory: &FiniteTheory, goal: i64, steps: &[(i64, Option<i64>, &[i64])]) -> bool {
    let cert = ProofCertificate {
        theory: theory.clone(),
        goal,
        steps: s_steps(steps),
    };
    check_proof_certificate(theory, goal, &cert)
}

fn s_countermodel_verdict(theory: &FiniteTheory, goal: i64, values: &[bool]) -> bool {
    let cert = ModelCertificate {
        theory: theory.clone(),
        goal,
        values: values.to_vec(),
    };
    check_countermodel_certificate(theory, goal, &cert)
}

#[test]
fn a5_migrated_port_inputs_canonical_usize() {
    let ft = graph_ft().expect("the port theory's indices are all in range");
    let sft = s_graph_ft();
    let good_steps: [(i64, Option<i64>, &[i64]); 3] =
        [(0, None, &[]), (1, Some(0), &[0]), (2, Some(1), &[1])];

    // --- Comparison rows: (id, canonical verdict, standalone verdict,
    // expected verdict). Both checkers execute on the same signed input;
    // agreement of all three is asserted per row.
    let mut compare: Vec<(&str, bool, bool, bool)> = Vec::new();

    // --- The port test's own inputs (P1-P5, P8, P9; P6/P7 are split into
    // one-sided rows below because the two checkers expose different
    // operations for them).
    compare.push((
        "P1 ft.is_valid()",
        validity_verdict(&graph_ft()),
        sft.is_valid(),
        true,
    ));
    compare.push((
        "P2 check_proof(ft, 2, good proof)",
        proof_verdict(&ft, 2, &good_steps),
        s_proof_verdict(&sft, 2, &good_steps),
        true,
    ));
    compare.push((
        "P3 check_countermodel(ft, 2, [T,T,F,F])",
        countermodel_verdict(&ft, 2, &[true, true, false, false]),
        s_countermodel_verdict(&sft, 2, &[true, true, false, false]),
        false,
    ));
    compare.push((
        "P4 check_countermodel(ft, 3, [T,T,T,F])",
        countermodel_verdict(&ft, 3, &[true, true, true, false]),
        s_countermodel_verdict(&sft, 3, &[true, true, true, false]),
        true,
    ));
    compare.push((
        "P5 check_proof(ft, 3, bad proof)",
        proof_verdict(&ft, 3, &[(0, None, &[]), (3, Some(0), &[0])]),
        s_proof_verdict(&sft, 3, &[(0, None, &[]), (3, Some(0), &[0])]),
        false,
    ));
    let disconnected = graph_theory(&["v0", "v1", "v2"], &[(0, 1)], 0)
        .expect("the disconnected theory's indices are all in range");
    let s_disconnected = build_graph_theory(&["v0", "v1", "v2"], &[(0, 1)], 0);
    compare.push((
        "P8 disconnected countermodel goal 2 [T,T,F]",
        countermodel_verdict(&disconnected, 2, &[true, true, false]),
        s_countermodel_verdict(&s_disconnected, 2, &[true, true, false]),
        true,
    ));
    compare.push((
        "P9 dup atoms is_valid()",
        validity_verdict(&graph_theory(&["v0", "v0"], &[], 0)),
        build_graph_theory(&["v0", "v0"], &[], 0).is_valid(),
        false,
    ));

    // --- Index battery. Every index-bearing field is exercised with a
    // negative index, the boundary value (== atom count for atom indices,
    // == rule count for rule references, == derived count for premise
    // positions), and a large index (i64::MAX). Negative indices are
    // rejected by `nat` at this caller boundary; boundary and large
    // indices are rejected by each checker's own guards. No input may
    // panic, wrap, or saturate.
    compare.push((
        "B1 negative goal -1 (proof)",
        proof_verdict(&ft, -1, &good_steps),
        s_proof_verdict(&sft, -1, &good_steps),
        false,
    ));
    compare.push((
        "B2 negative step conclusion -1",
        proof_verdict(
            &ft,
            2,
            &[(-1, None, &[]), (1, Some(0), &[0]), (2, Some(1), &[1])],
        ),
        s_proof_verdict(
            &sft,
            2,
            &[(-1, None, &[]), (1, Some(0), &[0]), (2, Some(1), &[1])],
        ),
        false,
    ));
    compare.push((
        "B3 negative rule index -1",
        proof_verdict(
            &ft,
            2,
            &[(0, None, &[]), (1, Some(-1), &[0]), (2, Some(1), &[1])],
        ),
        s_proof_verdict(
            &sft,
            2,
            &[(0, None, &[]), (1, Some(-1), &[0]), (2, Some(1), &[1])],
        ),
        false,
    ));
    compare.push((
        "B4 negative premise index -1",
        proof_verdict(
            &ft,
            2,
            &[(0, None, &[]), (1, Some(0), &[-1]), (2, Some(1), &[1])],
        ),
        s_proof_verdict(
            &sft,
            2,
            &[(0, None, &[]), (1, Some(0), &[-1]), (2, Some(1), &[1])],
        ),
        false,
    ));
    compare.push((
        "B5 boundary goal 4 == atom count (proof)",
        proof_verdict(&ft, 4, &good_steps),
        s_proof_verdict(&sft, 4, &good_steps),
        false,
    ));
    compare.push((
        "B6 boundary goal 4 == atom count (countermodel)",
        countermodel_verdict(&ft, 4, &[true, true, true, false]),
        s_countermodel_verdict(&sft, 4, &[true, true, true, false]),
        false,
    ));
    compare.push((
        "B7 large goal i64::MAX (proof)",
        proof_verdict(&ft, i64::MAX, &good_steps),
        s_proof_verdict(&sft, i64::MAX, &good_steps),
        false,
    ));
    compare.push((
        "B8 large goal i64::MAX (countermodel)",
        countermodel_verdict(&ft, i64::MAX, &[true, true, true, false]),
        s_countermodel_verdict(&sft, i64::MAX, &[true, true, true, false]),
        false,
    ));
    // Largest valid index (atom count - 1 = 3) accepted: that is P4.
    compare.push((
        "B9 theory with fact -1 is_valid()",
        validity_verdict(&graph_theory(
            &["v0", "v1", "v2", "v3"],
            &[(0, 1), (1, 2)],
            -1,
        )),
        build_graph_theory(&["v0", "v1", "v2", "v3"], &[(0, 1), (1, 2)], -1).is_valid(),
        false,
    ));
    // B10/B11 build the theory through the same fallible `graph_theory`
    // conversion path as every other theory input: a boundary fact
    // converts and is rejected by `Theory::valid`; a large fact is
    // rejected by `valid` on 64-bit and by the conversion itself on
    // narrower targets. Neither construction can panic.
    compare.push((
        "B10 theory with fact 4 == atom count is_valid()",
        validity_verdict(&graph_theory(
            &["v0", "v1", "v2", "v3"],
            &[(0, 1), (1, 2)],
            4,
        )),
        build_graph_theory(&["v0", "v1", "v2", "v3"], &[(0, 1), (1, 2)], 4).is_valid(),
        false,
    ));
    compare.push((
        "B11 theory with fact i64::MAX is_valid()",
        validity_verdict(&graph_theory(
            &["v0", "v1", "v2", "v3"],
            &[(0, 1), (1, 2)],
            i64::MAX,
        )),
        build_graph_theory(&["v0", "v1", "v2", "v3"], &[(0, 1), (1, 2)], i64::MAX).is_valid(),
        false,
    ));
    compare.push((
        "B12 negative goal -1 (countermodel)",
        countermodel_verdict(&ft, -1, &[true, true, false, false]),
        s_countermodel_verdict(&sft, -1, &[true, true, false, false]),
        false,
    ));
    // Rule premise / rule conclusion fields, via theory validity: the
    // malformed index sits inside a rule of the theory itself.
    for (id, edges) in [
        ("B13 theory with rule premise -1 is_valid()", [(-1, 1)]),
        (
            "B14 theory with rule premise 4 == atom count is_valid()",
            [(4, 1)],
        ),
        (
            "B15 theory with rule premise i64::MAX is_valid()",
            [(i64::MAX, 1)],
        ),
        ("B16 theory with rule conclusion -1 is_valid()", [(0, -1)]),
        (
            "B17 theory with rule conclusion 4 == atom count is_valid()",
            [(0, 4)],
        ),
        (
            "B18 theory with rule conclusion i64::MAX is_valid()",
            [(0, i64::MAX)],
        ),
    ] {
        compare.push((
            id,
            validity_verdict(&graph_theory(&["v0", "v1", "v2", "v3"], &edges, 0)),
            build_graph_theory(&["v0", "v1", "v2", "v3"], &edges, 0).is_valid(),
            false,
        ));
    }
    compare.push((
        "B19 boundary step conclusion 4 == atom count",
        proof_verdict(
            &ft,
            2,
            &[(4, None, &[]), (1, Some(0), &[0]), (2, Some(1), &[1])],
        ),
        s_proof_verdict(
            &sft,
            2,
            &[(4, None, &[]), (1, Some(0), &[0]), (2, Some(1), &[1])],
        ),
        false,
    ));
    compare.push((
        "B20 large step conclusion i64::MAX",
        proof_verdict(
            &ft,
            2,
            &[
                (i64::MAX, None, &[]),
                (1, Some(0), &[0]),
                (2, Some(1), &[1]),
            ],
        ),
        s_proof_verdict(
            &sft,
            2,
            &[
                (i64::MAX, None, &[]),
                (1, Some(0), &[0]),
                (2, Some(1), &[1]),
            ],
        ),
        false,
    ));
    compare.push((
        "B21 boundary rule index 2 == rule count",
        proof_verdict(
            &ft,
            2,
            &[(0, None, &[]), (1, Some(2), &[0]), (2, Some(1), &[1])],
        ),
        s_proof_verdict(
            &sft,
            2,
            &[(0, None, &[]), (1, Some(2), &[0]), (2, Some(1), &[1])],
        ),
        false,
    ));
    compare.push((
        "B22 large rule index i64::MAX",
        proof_verdict(
            &ft,
            2,
            &[
                (0, None, &[]),
                (1, Some(i64::MAX), &[0]),
                (2, Some(1), &[1]),
            ],
        ),
        s_proof_verdict(
            &sft,
            2,
            &[
                (0, None, &[]),
                (1, Some(i64::MAX), &[0]),
                (2, Some(1), &[1]),
            ],
        ),
        false,
    ));
    compare.push((
        "B23 boundary premise index 1 == derived count at step 1",
        proof_verdict(
            &ft,
            2,
            &[(0, None, &[]), (1, Some(0), &[1]), (2, Some(1), &[1])],
        ),
        s_proof_verdict(
            &sft,
            2,
            &[(0, None, &[]), (1, Some(0), &[1]), (2, Some(1), &[1])],
        ),
        false,
    ));
    compare.push((
        "B24 large premise index i64::MAX",
        proof_verdict(
            &ft,
            2,
            &[
                (0, None, &[]),
                (1, Some(0), &[i64::MAX]),
                (2, Some(1), &[1]),
            ],
        ),
        s_proof_verdict(
            &sft,
            2,
            &[
                (0, None, &[]),
                (1, Some(0), &[i64::MAX]),
                (2, Some(1), &[1]),
            ],
        ),
        false,
    ));

    // --- Nonidentity derivations: atom indices differ from proof-step
    // positions, so a premise reference cannot be confused with the atom
    // it derives. Theory: fact 2; rules 2 -> 0 and 0 -> 1. The proof
    // derives atom 2 at position 0, atom 0 at position 1 (premise
    // position 0), atom 1 at position 2 (premise position 1).
    let ni = graph_theory(&["v0", "v1", "v2", "v3"], &[(2, 0), (0, 1)], 2)
        .expect("the nonidentity theory's indices are all in range");
    let s_ni = build_graph_theory(&["v0", "v1", "v2", "v3"], &[(2, 0), (0, 1)], 2);
    let ni_steps: [(i64, Option<i64>, &[i64]); 3] =
        [(2, None, &[]), (0, Some(0), &[0]), (1, Some(1), &[1])];
    compare.push((
        "N1 nonidentity proof of 1 (fact 2; 2->0; 0->1)",
        proof_verdict(&ni, 1, &ni_steps),
        s_proof_verdict(&s_ni, 1, &ni_steps),
        true,
    ));
    // Premise position 0 holds atom 2, but rule 1 needs premise atom 0:
    // referencing it for the last step must be rejected. (On the identity
    // chain above, position k holds atom k, so this confusion is
    // invisible there.)
    let ni_wrong_ref: [(i64, Option<i64>, &[i64]); 3] =
        [(2, None, &[]), (0, Some(0), &[0]), (1, Some(1), &[0])];
    compare.push((
        "N2 nonidentity proof, premise position holds wrong atom",
        proof_verdict(&ni, 1, &ni_wrong_ref),
        s_proof_verdict(&s_ni, 1, &ni_wrong_ref),
        false,
    ));
    let ni_oob_ref: [(i64, Option<i64>, &[i64]); 3] =
        [(2, None, &[]), (0, Some(0), &[0]), (1, Some(1), &[5])];
    compare.push((
        "N3 nonidentity proof, premise position 5 out of range",
        proof_verdict(&ni, 1, &ni_oob_ref),
        s_proof_verdict(&s_ni, 1, &ni_oob_ref),
        false,
    ));

    for (id, canonical, standalone, expected) in &compare {
        println!("A5-COMPARE {id} => canonical {canonical}, standalone {standalone} (expected {expected})");
        assert_eq!(*canonical, *expected, "{id} (canonical)");
        assert_eq!(*standalone, *expected, "{id} (standalone)");
    }

    // --- Standalone-only rows: operations the canonical checker does not
    // expose. Recorded with their own expected verdicts; NOT comparisons.
    let mut standalone_only: Vec<(&str, bool, bool)> = Vec::new();
    standalone_only.push((
        "P6-SA replay_steps(ft, [], good steps) == Some([0,1,2])",
        replay_steps(&sft, &[], &s_steps(&good_steps)) == Some(vec![0, 1, 2]),
        true,
    ));
    standalone_only.push((
        "P7-SA check_step(ft, [], step(1, Some(0), [0]))",
        check_step(
            &sft,
            &[],
            &IndexStep {
                conclusion: 1,
                rule: Some(0),
                premises: vec![0],
            },
        ),
        false,
    ));
    for (id, actual, expected) in &standalone_only {
        println!("A5-STANDALONE-ONLY {id} => {actual} (expected {expected})");
        assert_eq!(*actual, *expected, "{id}");
    }

    // --- Canonical-only rows: counterparts of the standalone-only rows.
    // P6-CA executes exactly P2's expression: a duplicated canonical
    // observation replacing the unavailable replay operation, NOT
    // independent evidence. P7-CA is P7-SA's counterpart (that step as
    // the first step of a proof of 1), a different observable contract
    // from `check_step` on an empty derived list.
    let mut canonical_only: Vec<(&str, bool, bool)> = Vec::new();
    canonical_only.push((
        "P6-CA replay content, via check_proof(ft, 2, good proof) [duplicate of P2]",
        proof_verdict(&ft, 2, &good_steps),
        true,
    ));
    canonical_only.push((
        "P7-CA premature rule step as first proof step",
        proof_verdict(&ft, 1, &[(1, Some(0), &[0])]),
        false,
    ));
    for (id, actual, expected) in &canonical_only {
        println!("A5-CANONICAL-ONLY {id} => {actual} (expected {expected})");
        assert_eq!(*actual, *expected, "{id}");
    }

    println!(
        "A5-ACCOUNTING {} recorded rows: {} genuine before/after comparison rows, \
         {} standalone-only rows, {} canonical-only rows (incl. one duplicated \
         canonical observation, P6-CA, replacing an unavailable replay operation)",
        compare.len() + standalone_only.len() + canonical_only.len(),
        compare.len(),
        standalone_only.len(),
        canonical_only.len(),
    );
}
