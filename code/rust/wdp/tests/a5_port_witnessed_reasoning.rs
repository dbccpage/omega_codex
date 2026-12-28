//! EPIC000 A5 — BASELINE harness (pre-migration state).
//!
//! The EPIC's named port test, `executable_reasoning_proof_and_countermodel`
//! in `code/rust/tests/port/standalone_calculi.rs` (line 940), was never
//! Cargo-discovered: the port file has no imports for the calculi API it
//! uses, no `[[test]]` target names it, and the standalone checker it calls
//! hangs off an explicitly uncompiled orphan module tree
//! (`code/rust/wdp/mod.rs`). This harness executes that test's OWN inputs —
//! copied verbatim below — against the standalone signed-i64 checker
//! (`code/rust/wdp/standalone_calculi/witnessed_reasoning.rs`) through a
//! Cargo-discovered `engine_wdp` test target, so the before-behavior is on
//! record. It does NOT establish that the original port test ever ran or
//! passed in its own file.
//!
//! The standalone file is included by path, unmodified. Its only external
//! hook is `super::outcome::{refuse, Outcome, RefusalCode}`, which in the
//! orphan tree is a re-export shim over `core_types`; the minimal local
//! mirror below supplies exactly the three variants and shapes the file
//! uses, so the included file compiles whole. No checker logic lives here.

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

fn graph_ft() -> FiniteTheory {
    build_graph_theory(&["v0", "v1", "v2", "v3"], &[(0, 1), (1, 2)], 0)
}

fn step(c: i64, r: Option<i64>, p: &[i64]) -> IndexStep {
    IndexStep {
        conclusion: c,
        rule: r,
        premises: p.to_vec(),
    }
}

fn good_proof(ft: &FiniteTheory) -> ProofCertificate {
    ProofCertificate {
        theory: ft.clone(),
        goal: 2,
        steps: vec![
            step(0, None, &[]),
            step(1, Some(0), &[0]),
            step(2, Some(1), &[1]),
        ],
    }
}

#[test]
fn a5_baseline_port_inputs_standalone_i64() {
    let ft = graph_ft();
    let proof = good_proof(&ft);

    // --- The port test's own inputs (standalone_calculi.rs:940-968), verbatim verdicts.
    let mut results: Vec<(&str, bool, bool)> = Vec::new(); // (id, actual, expected)
    results.push(("P1 ft.is_valid()", ft.is_valid(), true));
    results.push((
        "P2 check_proof_certificate(ft, 2, good proof)",
        check_proof_certificate(&ft, 2, &proof),
        true,
    ));
    results.push((
        "P3 check_countermodel_certificate(ft, 2, [T,T,F,F])",
        check_countermodel_certificate(
            &ft,
            2,
            &ModelCertificate {
                theory: ft.clone(),
                goal: 2,
                values: vec![true, true, false, false],
            },
        ),
        false,
    ));
    results.push((
        "P4 check_countermodel_certificate(ft, 3, [T,T,T,F])",
        check_countermodel_certificate(
            &ft,
            3,
            &ModelCertificate {
                theory: ft.clone(),
                goal: 3,
                values: vec![true, true, true, false],
            },
        ),
        true,
    ));
    let bad = ProofCertificate {
        theory: ft.clone(),
        goal: 3,
        steps: vec![step(0, None, &[]), step(3, Some(0), &[0])],
    };
    results.push((
        "P5 check_proof_certificate(ft, 3, bad proof)",
        check_proof_certificate(&ft, 3, &bad),
        false,
    ));
    results.push((
        "P6 replay_steps(ft, [], good steps) == Some([0,1,2])",
        replay_steps(&ft, &[], &proof.steps) == Some(vec![0, 1, 2]),
        true,
    ));
    results.push((
        "P7 check_step(ft, [], step(1, Some(0), [0]))",
        check_step(&ft, &[], &step(1, Some(0), &[0])),
        false,
    ));
    let disconnected = build_graph_theory(&["v0", "v1", "v2"], &[(0, 1)], 0);
    results.push((
        "P8 disconnected countermodel goal 2 [T,T,F]",
        check_countermodel_certificate(
            &disconnected,
            2,
            &ModelCertificate {
                theory: disconnected.clone(),
                goal: 2,
                values: vec![true, true, false],
            },
        ),
        true,
    ));
    let dup = build_graph_theory(&["v0", "v0"], &[], 0);
    results.push(("P9 dup atoms is_valid()", dup.is_valid(), false));

    // --- Index battery on ft (4 atoms, 2 rules). Every out-of-range input
    // must be a clean rejection (false), never a panic.
    let neg_goal = ProofCertificate {
        theory: ft.clone(),
        goal: -1,
        steps: proof.steps.clone(),
    };
    results.push((
        "B1 negative goal -1 (proof)",
        check_proof_certificate(&ft, -1, &neg_goal),
        false,
    ));
    let neg_conclusion = ProofCertificate {
        theory: ft.clone(),
        goal: 2,
        steps: vec![step(-1, None, &[]), step(1, Some(0), &[0]), step(2, Some(1), &[1])],
    };
    results.push((
        "B2 negative step conclusion -1",
        check_proof_certificate(&ft, 2, &neg_conclusion),
        false,
    ));
    let neg_rule = ProofCertificate {
        theory: ft.clone(),
        goal: 2,
        steps: vec![step(0, None, &[]), step(1, Some(-1), &[0]), step(2, Some(1), &[1])],
    };
    results.push((
        "B3 negative rule index -1",
        check_proof_certificate(&ft, 2, &neg_rule),
        false,
    ));
    let neg_premise = ProofCertificate {
        theory: ft.clone(),
        goal: 2,
        steps: vec![step(0, None, &[]), step(1, Some(0), &[-1]), step(2, Some(1), &[1])],
    };
    results.push((
        "B4 negative premise index -1",
        check_proof_certificate(&ft, 2, &neg_premise),
        false,
    ));
    let boundary_goal = ProofCertificate {
        theory: ft.clone(),
        goal: 4,
        steps: proof.steps.clone(),
    };
    results.push((
        "B5 boundary goal 4 == atom count (proof)",
        check_proof_certificate(&ft, 4, &boundary_goal),
        false,
    ));
    results.push((
        "B6 boundary goal 4 == atom count (countermodel)",
        check_countermodel_certificate(
            &ft,
            4,
            &ModelCertificate {
                theory: ft.clone(),
                goal: 4,
                values: vec![true, true, true, false],
            },
        ),
        false,
    ));
    let large_goal = ProofCertificate {
        theory: ft.clone(),
        goal: i64::MAX,
        steps: proof.steps.clone(),
    };
    results.push((
        "B7 large goal i64::MAX (proof)",
        check_proof_certificate(&ft, i64::MAX, &large_goal),
        false,
    ));
    results.push((
        "B8 large goal i64::MAX (countermodel)",
        check_countermodel_certificate(
            &ft,
            i64::MAX,
            &ModelCertificate {
                theory: ft.clone(),
                goal: i64::MAX,
                values: vec![true, true, true, false],
            },
        ),
        false,
    ));
    // Largest valid index (atom count - 1 = 3) accepted: that is P4.
    let neg_fact = FiniteTheory {
        facts: vec![-1],
        ..graph_ft()
    };
    results.push(("B9 theory with fact -1 is_valid()", neg_fact.is_valid(), false));
    let boundary_fact = FiniteTheory {
        facts: vec![4],
        ..graph_ft()
    };
    results.push((
        "B10 theory with fact 4 == atom count is_valid()",
        boundary_fact.is_valid(),
        false,
    ));
    let large_fact = FiniteTheory {
        facts: vec![i64::MAX],
        ..graph_ft()
    };
    results.push((
        "B11 theory with fact i64::MAX is_valid()",
        large_fact.is_valid(),
        false,
    ));

    for (id, actual, expected) in &results {
        println!("A5-BASELINE {id} => {actual} (expected {expected})");
        assert_eq!(*actual, *expected, "{id}");
    }
    println!("A5-BASELINE total {} inputs", results.len());
}
