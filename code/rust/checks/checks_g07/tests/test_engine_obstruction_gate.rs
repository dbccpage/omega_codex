//! Finite checks for Wave 2 Test 4 (`H_transfer`, `DER-15050`, `OWE-11000`),
//! Rust module `omega_codex_kernels::spine::information::engine_obstruction_gate`.
//!
//! Verifies image-scoped `FactorWitness` (`n = 0` empty, unseen `None` lookup),
//! unique lex-first `MinResidueWitness`, strict Stage A before Stage B precedence,
//! `ReportClosure.r12` adapter parity, exact `F_2` parity solution/dual-mask soundness
//! (3-cycle, Mermin-Peres odd vs even control, GHZ), declared conjunction checks,
//! exact SHA-256 verification of pinned git blob `17dab78b:dag/derivation_dag.json`
//! against the pinned digest in `anomalon#1715`
//! (`bf2add110785df7065f454e35776774e0c5346c9`), and typed [`Refused`] error paths.
//! Zero floats.

use std::path::PathBuf;
use std::process::Command;

use sha2::{Digest, Sha256};

use omega_codex_kernels::spine::information::engine_obstruction_gate::{
    ck_add_usize, decide_table, evaluate_conjunction, evaluate_gate, pinned_test4_provenance,
    validate_provenance_metadata, verify_factor_witness, verify_min_residue_witness,
    verify_provenance_receipt, AuthorityEffect, ConjunctionDecision, CrossRepoTest4Provenance,
    F2ParitySystem, GateDecision, ParityDecision, Refused, StageARefusal, TableDecision,
    ANOMALON_COMMIT_SHA, ANOMALON_DRAFT_PR_URL, FROZEN_BENCHMARK_MANIFEST_SHA256,
    MAX_PARITY_COLS, MAX_PARITY_ROWS, MAX_RECORDS, PINNED_DERIVATION_DAG_SHA256,
};

fn repo_root() -> PathBuf {
    // CARGO_MANIFEST_DIR is `<repo>/code/rust/src/checks/checks_g07`.
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .expect("repo root")
        .to_path_buf()
}

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

#[test]
fn independent_verifiers_refuse_oversized_tables_and_certificates() {
    use omega_codex_kernels::spine::information::engine_obstruction_gate::{
        FactorWitness, MinResidueWitness,
    };

    let reports = vec![0u8; MAX_RECORDS + 1];
    let mut readouts = vec![0u8; MAX_RECORDS + 1];
    let factor = FactorWitness {
        inventory_len: reports.len(),
        rows: vec![(0u8, 0u8)],
        authority_effect: AuthorityEffect::None,
    };
    assert!(matches!(
        verify_factor_witness(&reports, &readouts, &factor),
        Err(Refused::DomainBound { param: "n", .. })
    ));
    readouts[1] = 1;
    let residue = MinResidueWitness {
        i: 0,
        j: 1,
        report: 0u8,
        readout_i: 0u8,
        readout_j: 1u8,
        authority_effect: AuthorityEffect::None,
    };
    assert!(matches!(
        verify_min_residue_witness(&reports, &readouts, &residue),
        Err(Refused::DomainBound { param: "n", .. })
    ));
    let forged = FactorWitness {
        inventory_len: 1,
        rows: vec![(0u8, 0u8); MAX_RECORDS + 1],
        authority_effect: AuthorityEffect::None,
    };
    assert!(matches!(
        verify_factor_witness(&[0u8], &[0u8], &forged),
        Err(Refused::DomainBound { param: "factor_rows", .. })
    ));
    // Each raw slice is bounded even when its length disagrees with the other.
    assert!(matches!(
        verify_factor_witness(&[0u8], &readouts, &forged),
        Err(Refused::DomainBound { param: "n", .. })
    ));
    assert!(matches!(
        verify_min_residue_witness(&[0u8], &readouts, &residue),
        Err(Refused::DomainBound { param: "n", .. })
    ));
    // The inclusive boundary still accepts valid positive and negative witnesses.
    let q = vec![0u8; MAX_RECORDS];
    let mut a = vec![0u8; MAX_RECORDS];
    let at_cap = FactorWitness {
        inventory_len: MAX_RECORDS,
        rows: vec![(0u8, 0u8)],
        authority_effect: AuthorityEffect::None,
    };
    assert_eq!(verify_factor_witness(&q, &a, &at_cap), Ok(true));
    a[1] = 1;
    assert_eq!(verify_min_residue_witness(&q, &a, &residue), Ok(true));
}

#[test]
fn der15050_decide_table_empty_unseen_lex_min_and_r12_adapter() {
    // n = 0 empty table -> Factor with rows = [] and None on every lookup.
    let empty_q: Vec<u8> = Vec::new();
    let empty_a: Vec<i64> = Vec::new();
    match decide_table(&empty_q, &empty_a).expect("empty") {
        TableDecision::Factor(w) => {
            assert_eq!(w.inventory_len, 0);
            assert!(w.rows.is_empty());
            assert_eq!(w.lookup(&0u8), None);
            assert_eq!(w.authority_effect, AuthorityEffect::None);
            assert_eq!(verify_factor_witness(&empty_q, &empty_a, &w), Ok(true));
        }
        TableDecision::MinResidue(_) => panic!("empty table must yield Factor"),
    }

    // n = 1 singleton -> Factor with 1 row, None on unseen keys.
    match decide_table(&[7u8], &[42i64]).expect("singleton") {
        TableDecision::Factor(w) => {
            assert_eq!(w.rows, vec![(7u8, 42i64)]);
            assert_eq!(w.lookup(&7u8), Some(&42i64));
            assert_eq!(w.lookup(&8u8), None);
            assert_eq!(verify_factor_witness(&[7u8], &[42i64], &w), Ok(true));
        }
        TableDecision::MinResidue(_) => panic!("singleton must yield Factor"),
    }

    // Competing residues: (0, 2) collides AND (1, 3) collides -> lex-first must be (0, 2).
    let comp_q = vec!["r0", "r1", "r0", "r1", "r0"];
    let comp_a = vec![10i64, 20, 11, 21, 12];
    match decide_table(&comp_q, &comp_a).expect("competing") {
        TableDecision::MinResidue(r) => {
            assert_eq!((r.i, r.j), (0, 2));
            assert_eq!(r.report, "r0");
            assert_eq!((r.readout_i, r.readout_j), (10, 11));
            assert_eq!(r.authority_effect, AuthorityEffect::None);
            assert_eq!(verify_min_residue_witness(&comp_q, &comp_a, &r), Ok(true));
            let mut non_min = r.clone();
            non_min.i = 1;
            non_min.j = 3;
            non_min.report = "r1";
            non_min.readout_i = 20;
            non_min.readout_j = 21;
            assert_eq!(verify_min_residue_witness(&comp_q, &comp_a, &non_min), Ok(false));
        }
        TableDecision::Factor(_) => panic!("colliding table must yield MinResidue"),
    }

    // ReportClosure.r12 adapter parity:
    // r12(0) = [0, 0, 1], r12(1) = [0, 1, 1], a3 = [0, 1, 0].
    let r12_0 = vec![0u8, 0, 1];
    let a3 = vec![0i64, 1, 0];
    match decide_table(&r12_0, &a3).expect("r12_0") {
        TableDecision::MinResidue(r) => {
            assert_eq!((r.i, r.j), (0, 1));
            assert_eq!(r.report, 0u8);
            assert_eq!((r.readout_i, r.readout_j), (0, 1));
        }
        TableDecision::Factor(_) => panic!("singleton r12_0 must yield MinResidue (0, 1)"),
    }

    let r12_joint = vec![(0u8, 0u8), (0, 1), (1, 1)];
    match decide_table(&r12_joint, &a3).expect("r12_joint") {
        TableDecision::Factor(w) => {
            assert_eq!(w.rows, vec![((0, 0), 0), ((0, 1), 1), ((1, 1), 0)]);
            assert_eq!(w.lookup(&(0, 0)), Some(&0));
            assert_eq!(w.lookup(&(0, 1)), Some(&1));
            assert_eq!(w.lookup(&(1, 1)), Some(&0));
            // Unseen report (1, 0) strictly returns None.
            assert_eq!(w.lookup(&(1, 0)), None);
            assert_eq!(verify_factor_witness(&r12_joint, &a3, &w), Ok(true));
        }
        TableDecision::MinResidue(_) => panic!("joint r12 must yield Factor"),
    }
}

#[test]
fn der15050_stage_a_precedence_never_fabricates_stage_b() {
    let colliding_q = vec![0u8, 0];
    let colliding_a = vec![0i64, 1];
    let valid_q = vec![0u8, 1];
    let valid_a = vec![10i64, 20];

    let all_stage_a = [
        StageARefusal::MissingScope,
        StageARefusal::DigestMismatch,
        StageARefusal::SlotTransplant,
        StageARefusal::InvalidTerms,
        StageARefusal::CapacityExceeded,
    ];
    for err in all_stage_a {
        assert_eq!(
            evaluate_gate(Some(err), &colliding_q, &colliding_a),
            Ok(GateDecision::StageARefused(err))
        );
        assert_eq!(
            evaluate_gate(Some(err), &valid_q, &valid_a),
            Ok(GateDecision::StageARefused(err))
        );
    }

    assert!(matches!(
        evaluate_gate(None, &colliding_q, &colliding_a),
        Ok(GateDecision::StageBResidue(_))
    ));
    assert!(matches!(
        evaluate_gate(None, &valid_q, &valid_a),
        Ok(GateDecision::StageBFactor(_))
    ));
}

#[test]
fn der15050_f2_parity_dual_masks_and_declared_conjunction() {
    // 3-cycle: x + y = 0, y + z = 0, z + x = 1 (distinct row reports -> zero report collisions,
    // yet inconsistent over F_2 with dual mask w = [1, 1, 1]).
    let cycle3 = F2ParitySystem {
        num_vars: 3,
        rows: vec![
            vec![true, true, false],
            vec![false, true, true],
            vec![true, false, true],
        ],
        rhs: vec![false, false, true],
    };
    match cycle3.solve_or_dual_mask().expect("cycle3") {
        ParityDecision::DualMask(d) => {
            assert_eq!(d.w, vec![true, true, true]);
            assert_eq!(cycle3.verify_dual_mask(&d.w), Ok(true));
            // Exhaustively check all 2^3 = 8 assignments fail to solve cycle3.
            for mask in 0u8..8 {
                let x = vec![(mask & 1) != 0, (mask & 2) != 0, (mask & 4) != 0];
                assert_eq!(cycle3.verify_solution(&x), Ok(false));
            }
        }
        ParityDecision::Solution(_) => panic!("cycle3 has no F_2 solution"),
    }

    // Mermin-Peres 6x9 parity system: odd rhs -> DualMask [1,1,1,1,1,1]; even rhs -> Solution.
    let mp_rows = vec![
        vec![true, true, true, false, false, false, false, false, false],
        vec![false, false, false, true, true, true, false, false, false],
        vec![false, false, false, false, false, false, true, true, true],
        vec![true, false, false, true, false, false, true, false, false],
        vec![false, true, false, false, true, false, false, true, false],
        vec![false, false, true, false, false, true, false, false, true],
    ];
    let mp_odd = F2ParitySystem {
        num_vars: 9,
        rows: mp_rows.clone(),
        rhs: vec![false, false, false, false, false, true],
    };
    match mp_odd.solve_or_dual_mask().expect("mp_odd") {
        ParityDecision::DualMask(d) => {
            assert_eq!(d.w, vec![true, true, true, true, true, true]);
            assert_eq!(mp_odd.verify_dual_mask(&d.w), Ok(true));
        }
        ParityDecision::Solution(_) => panic!("Mermin-Peres odd rhs must yield DualMask"),
    }

    let mp_even = F2ParitySystem {
        num_vars: 9,
        rows: mp_rows,
        rhs: vec![false, false, false, false, false, false],
    };
    match mp_even.solve_or_dual_mask().expect("mp_even") {
        ParityDecision::Solution(s) => {
            assert_eq!(mp_even.verify_solution(&s.x), Ok(true));
            assert_eq!(mp_even.verify_dual_mask(&[true; 6]), Ok(false));
        }
        ParityDecision::DualMask(_) => panic!("Mermin-Peres even rhs must yield Solution"),
    }

    // Declared conjunction: requires BOTH Factor and ParitySolution.
    let distinct_reports = vec![0u8, 1, 2];
    let readouts = vec![0i64, 0, 1];
    assert!(matches!(
        evaluate_conjunction(&distinct_reports, &readouts, &mp_even),
        Ok(ConjunctionDecision::Admitted(_))
    ));
    assert!(matches!(
        evaluate_conjunction(&distinct_reports, &readouts, &cycle3),
        Ok(ConjunctionDecision::RefusedParityDualMask(_))
    ));
    assert!(matches!(
        evaluate_conjunction(&[0u8, 0, 1], &[0i64, 1, 0], &mp_even),
        Ok(ConjunctionDecision::RefusedReportResidue(_))
    ));
}

#[test]
fn der15050_pinned_provenance_live_dag_sha256_and_refusals() {
    let prov = pinned_test4_provenance();
    assert_eq!(prov.anomalon_pr_url, ANOMALON_DRAFT_PR_URL);
    assert_eq!(prov.anomalon_commit_sha, ANOMALON_COMMIT_SHA);
    assert_eq!(prov.pinned_derivation_dag_sha256, PINNED_DERIVATION_DAG_SHA256);
    assert_eq!(
        prov.frozen_benchmark_manifest_sha256,
        FROZEN_BENCHMARK_MANIFEST_SHA256
    );
    assert_eq!(prov.total_cases, 60);
    assert_eq!(prov.true_positives, 21);
    assert_eq!(prov.true_negatives, 39);
    assert_eq!(prov.false_positives, 0);
    assert_eq!(prov.false_negatives, 0);
    assert_eq!(prov.rust_tests_passed, 544);
    assert_eq!(prov.python_tests_passed, 72);
    assert!(!prov.anomalon_pr_is_draft);
    assert_eq!(prov.authority_effect.as_str(), "None");
    assert_eq!(verify_provenance_receipt(&prov), Ok(()));

    // Verify exact byte-for-byte SHA-256 of the immutable pinned pre-link git blob
    // `17dab78bac882bfba8a4562b76df6bfb1da43496:dag/derivation_dag.json` (so this test stays
    // green after Stage 2 integration updates the mutable working-tree `dag/derivation_dag.json`).
    let root = repo_root();
    assert!(
        root.join("dag").join("derivation_dag.json").is_file(),
        "dag/derivation_dag.json must exist in repo root"
    );
    let out = Command::new("git")
        .args([
            "cat-file",
            "blob",
            "17dab78bac882bfba8a4562b76df6bfb1da43496:dag/derivation_dag.json",
        ])
        .current_dir(&root)
        .output()
        .expect("run git cat-file blob on pinned 17dab78b derivation_dag.json");
    assert!(
        out.status.success(),
        "git cat-file failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let pinned_blob_sha = sha256_hex(&out.stdout);
    assert_eq!(
        pinned_blob_sha, PINNED_DERIVATION_DAG_SHA256,
        "pinned 17dab78b:dag/derivation_dag.json blob digest must match pinned anomalon#1715 digest"
    );

    // Typed Refused error paths.
    assert_eq!(
        ck_add_usize(usize::MAX, 1, "ov"),
        Err(Refused::Overflow { op: "ov" })
    );
    assert_eq!(
        decide_table(&[0u8, 1], &[0i64]),
        Err(Refused::InvalidModel {
            reason: "table_len_mismatch"
        })
    );
    let oversized_q = vec![0u8; MAX_RECORDS + 1];
    let oversized_a = vec![0i64; MAX_RECORDS + 1];
    assert_eq!(
        decide_table(&oversized_q, &oversized_a),
        Err(Refused::DomainBound {
            param: "n",
            given: MAX_RECORDS + 1,
            max: MAX_RECORDS,
        })
    );
    let bad_parity_rows = F2ParitySystem {
        num_vars: 1,
        rows: vec![vec![false]; MAX_PARITY_ROWS + 1],
        rhs: vec![false; MAX_PARITY_ROWS + 1],
    };
    assert_eq!(
        bad_parity_rows.solve_or_dual_mask(),
        Err(Refused::DomainBound {
            param: "parity_rows",
            given: MAX_PARITY_ROWS + 1,
            max: MAX_PARITY_ROWS,
        })
    );
    let bad_parity_cols = F2ParitySystem {
        num_vars: MAX_PARITY_COLS + 1,
        rows: vec![],
        rhs: vec![],
    };
    assert_eq!(
        bad_parity_cols.solve_or_dual_mask(),
        Err(Refused::DomainBound {
            param: "parity_cols",
            given: MAX_PARITY_COLS + 1,
            max: MAX_PARITY_COLS,
        })
    );

    let mut bad_prov: CrossRepoTest4Provenance = prov.clone();
    bad_prov.false_positives = 1;
    bad_prov.true_negatives = 38;
    assert_eq!(
        verify_provenance_receipt(&bad_prov),
        Err(Refused::InvalidModel {
            reason: "nonzero_fp_or_fn"
        })
    );

    // Improvement 2 negative regressions: placeholder zeroes, wrong PR URL, and zero test counts
    // must be rejected.
    let zero_40 = "0000000000000000000000000000000000000000";
    let zero_64 = "0000000000000000000000000000000000000000000000000000000000000000";

    let mut zero_commit = prov.clone();
    zero_commit.anomalon_commit_sha = zero_40;
    assert_eq!(
        validate_provenance_metadata(&zero_commit),
        Err(Refused::InvalidModel {
            reason: "invalid_anomalon_commit_sha"
        })
    );
    assert_eq!(
        verify_provenance_receipt(&zero_commit),
        Err(Refused::InvalidModel {
            reason: "invalid_anomalon_commit_sha"
        })
    );

    let mut zero_dag = prov.clone();
    zero_dag.pinned_derivation_dag_sha256 = zero_64;
    assert_eq!(
        verify_provenance_receipt(&zero_dag),
        Err(Refused::InvalidModel {
            reason: "invalid_pinned_dag_sha256"
        })
    );

    let mut zero_manifest = prov.clone();
    zero_manifest.frozen_benchmark_manifest_sha256 = zero_64;
    assert_eq!(
        verify_provenance_receipt(&zero_manifest),
        Err(Refused::InvalidModel {
            reason: "invalid_benchmark_manifest_sha256"
        })
    );

    let mut wrong_pr = prov.clone();
    wrong_pr.anomalon_pr_url = "https://github.com/dbccpage/anomalon/pull/999999";
    assert_eq!(validate_provenance_metadata(&wrong_pr), Ok(()));
    assert_eq!(
        verify_provenance_receipt(&wrong_pr),
        Err(Refused::InvalidModel {
            reason: "anomalon_pr_url_mismatch"
        })
    );

    let mut zero_rust = prov.clone();
    zero_rust.rust_tests_passed = 0;
    assert_eq!(
        validate_provenance_metadata(&zero_rust),
        Err(Refused::InvalidModel {
            reason: "zero_test_count"
        })
    );
    assert_eq!(
        verify_provenance_receipt(&zero_rust),
        Err(Refused::InvalidModel {
            reason: "zero_test_count"
        })
    );

    let mut zero_py = prov;
    zero_py.python_tests_passed = 0;
    assert_eq!(
        validate_provenance_metadata(&zero_py),
        Err(Refused::InvalidModel {
            reason: "zero_test_count"
        })
    );
    assert_eq!(
        verify_provenance_receipt(&zero_py),
        Err(Refused::InvalidModel {
            reason: "zero_test_count"
        })
    );
}
