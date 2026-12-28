//! Replay verification of serialized `(op, run)` pairs, with no proposing engine.
//!
//! Honest runs of every op must verify to exactly their receipt's status. A
//! tampered pair must be rejected even when the tamperer recomputes the
//! digests: the digests bind the pair to the receipt, not to the truth.

use omega_atpu::fixtures::{dimension_filtration, klein_4x4, rp2_six_vertex, sphere_s2, torus_3x3};
use omega_atpu::modp::{CpuEngine, RankEngine};
use omega_atpu::receipt::{sha256_json, Verification};
use omega_atpu::vm::{AtpuResult, DEFAULT_EVIDENCE_ENTRIES};
use omega_atpu::{
    execute, verify, AtpuBudget, AtpuOp, AtpuOutcome, AtpuRun, CertificateRejection, IntMatrix,
    SimplicialComplex, VerifyError, VerifyRejection,
};
use omega_atpu::{AtpuError, RefusalReason};

const M31: u32 = 2_147_483_647;

fn b() -> AtpuBudget {
    AtpuBudget::default()
}

fn run(op: &AtpuOp) -> AtpuRun {
    execute(op, &CpuEngine, &b()).unwrap()
}

/// Recompute the outcome digest after tampering, as a careful forger would.
fn redigest(r: &mut AtpuRun) {
    r.receipt.outcome_sha256 = sha256_json(&r.outcome).unwrap();
}

fn d(facets: &[Vec<u32>], k: usize) -> IntMatrix {
    SimplicialComplex::from_facets(facets, 10_000)
        .unwrap()
        .boundary(k)
        .unwrap()
}

fn corpus() -> Vec<AtpuOp> {
    let square2 = IntMatrix::from_rows(&[vec![2, 0], vec![0, 2]]).unwrap();
    vec![
        AtpuOp::RankModP {
            matrix: d(&torus_3x3(), 2),
            p: 2,
        },
        AtpuOp::RankModP {
            matrix: d(&rp2_six_vertex(), 2),
            p: M31,
        },
        AtpuOp::RankQ {
            matrix: square2.clone(),
            primes: vec![2, 3],
        },
        AtpuOp::RankQ {
            matrix: square2,
            primes: vec![2],
        }, // Unresolved
        AtpuOp::BettiModP {
            facets: rp2_six_vertex(),
            p: 2,
        },
        AtpuOp::BettiModP {
            facets: vec![],
            p: 3,
        }, // empty complex
        AtpuOp::BettiQ {
            facets: rp2_six_vertex(),
            primes: vec![M31, 2, 3],
        },
        AtpuOp::BettiQ {
            facets: klein_4x4(),
            primes: vec![M31, 2],
        },
        AtpuOp::BettiQ {
            facets: rp2_six_vertex(),
            primes: vec![2],
        }, // Unresolved at k = 2
        AtpuOp::Persistence {
            filtration: dimension_filtration(&rp2_six_vertex()).unwrap(),
        },
        AtpuOp::CheckBoundarySquaredZero {
            facets: torus_3x3(),
        },
        AtpuOp::RankModP {
            matrix: d(&sphere_s2(), 1),
            p: 4,
        }, // Refused
    ]
}

#[test]
fn honest_runs_verify_to_their_receipt_status() {
    let mut seen = Vec::new();
    for op in corpus() {
        let r = run(&op);
        assert_eq!(verify(&op, &r, &b()), Ok(r.receipt.verification), "{op:?}");
        seen.push(r.receipt.verification);
    }
    for v in [
        Verification::AnswerCertified,
        Verification::ResidualChecked,
        Verification::NoAcceptedEvidence,
    ] {
        assert!(seen.contains(&v), "corpus lacks {v:?}");
    }
}

#[test]
fn envelope_tampering_is_rejected() {
    let op = AtpuOp::BettiModP {
        facets: rp2_six_vertex(),
        p: 2,
    };
    let honest = run(&op);
    let rej = |r: &AtpuRun, o: &AtpuOp| match verify(o, r, &b()) {
        Err(VerifyError::Rejected(x)) => x,
        other => panic!("expected rejection, got {other:?}"),
    };

    let mut r = honest.clone();
    r.receipt.schema = "omega_atpu.receipt.v0".into();
    assert!(matches!(
        rej(&r, &op),
        VerifyRejection::SchemaMismatch { .. }
    ));

    let other_op = AtpuOp::BettiModP {
        facets: rp2_six_vertex(),
        p: 3,
    };
    assert_eq!(rej(&honest, &other_op), VerifyRejection::OpDigestMismatch);

    let mut r = honest.clone();
    if let AtpuOutcome::Certified(AtpuResult::Betti { betti, .. }) = &mut r.outcome {
        betti[1] = 0;
    }
    assert_eq!(rej(&r, &op), VerifyRejection::OutcomeDigestMismatch);

    let mut r = honest.clone();
    r.receipt.outcome_kind = "Unresolved".into();
    assert!(matches!(
        rej(&r, &op),
        VerifyRejection::OutcomeKindMismatch { .. }
    ));

    let mut r = honest.clone();
    r.receipt.verification = Verification::ResidualChecked;
    assert!(matches!(
        rej(&r, &op),
        VerifyRejection::VerificationMismatch { .. }
    ));

    // A stop relabelled as certified.
    let stop_op = AtpuOp::RankModP {
        matrix: d(&sphere_s2(), 1),
        p: 4,
    };
    let mut r = run(&stop_op);
    r.receipt.verification = Verification::AnswerCertified;
    assert!(matches!(
        rej(&r, &stop_op),
        VerifyRejection::VerificationMismatch { .. }
    ));
}

fn rejected(op: &AtpuOp, r: &AtpuRun) -> VerifyRejection {
    match verify(op, r, &b()) {
        Err(VerifyError::Rejected(x)) => x,
        other => panic!("expected rejection, got {other:?}"),
    }
}

#[test]
fn redigested_forgeries_are_rejected_by_the_mathematics() {
    // Betti numbers that do not follow from the ranks.
    let op = AtpuOp::BettiModP {
        facets: rp2_six_vertex(),
        p: 2,
    };
    let mut r = run(&op);
    if let AtpuOutcome::Certified(AtpuResult::Betti { betti, .. }) = &mut r.outcome {
        betti[1] = 0;
    }
    redigest(&mut r);
    assert_eq!(
        rejected(&op, &r),
        VerifyRejection::ClaimMismatch {
            what: "Betti numbers".into()
        }
    );

    // A forged rank list that would underflow c_k - r_k - r_{k+1}: rejected, no panic.
    let mut r = run(&op);
    if let AtpuOutcome::Certified(AtpuResult::Betti { boundary_ranks, .. }) = &mut r.outcome {
        boundary_ranks[1] = usize::MAX;
    }
    redigest(&mut r);
    assert!(matches!(
        rejected(&op, &r),
        VerifyRejection::ClaimMismatch { .. }
    ));

    // The right certificate shape for the wrong modulus.
    let a = IntMatrix::from_rows(&[vec![2]]).unwrap();
    let op = AtpuOp::RankModP {
        matrix: a.clone(),
        p: 2,
    };
    let mut r = run(&op);
    let cert3 = CpuEngine.rank_certificate(&a, 3, &b()).unwrap();
    if let AtpuOutcome::Certified(AtpuResult::Rank {
        rank, certificate, ..
    }) = &mut r.outcome
    {
        *rank = 1;
        *certificate = cert3;
    }
    redigest(&mut r);
    assert_eq!(
        rejected(&op, &r),
        VerifyRejection::Certificate {
            rejection: CertificateRejection::ModulusMismatch {
                requested: 2,
                certified: 3
            }
        }
    );

    // RankQ whose lower bound uses a prime that was never requested.
    let op = AtpuOp::RankQ {
        matrix: a.clone(),
        primes: vec![2],
    };
    let mut honest_q = run(&AtpuOp::RankQ {
        matrix: a,
        primes: vec![3],
    });
    honest_q.receipt.op_sha256 = sha256_json(&op).unwrap();
    assert!(matches!(
        rejected(&op, &honest_q),
        VerifyRejection::ClaimMismatch { .. }
    ));
}

#[test]
fn torsion_list_must_be_complete_and_exact() {
    let op = AtpuOp::BettiQ {
        facets: rp2_six_vertex(),
        primes: vec![M31, 2, 3],
    };
    let honest = run(&op);

    let mut r = honest.clone();
    if let AtpuOutcome::Certified(AtpuResult::BettiQ { torsion, .. }) = &mut r.outcome {
        assert_eq!(torsion.len(), 1);
        torsion.clear(); // hide the 2-torsion of RP^2
    }
    redigest(&mut r);
    assert_eq!(
        rejected(&op, &r),
        VerifyRejection::ClaimMismatch {
            what: "torsion list".into()
        }
    );

    let mut r = honest.clone();
    if let AtpuOutcome::Certified(AtpuResult::BettiQ { prime_checks, .. }) = &mut r.outcome {
        prime_checks.pop();
    }
    redigest(&mut r);
    assert!(matches!(
        rejected(&op, &r),
        VerifyRejection::ClaimMismatch { .. }
    ));

    // Claim 3-torsion that is not there: a rank mod 3 below rank_Q needs a certificate.
    let mut r = honest;
    if let AtpuOutcome::Certified(AtpuResult::BettiQ { prime_checks, .. }) = &mut r.outcome {
        let pc = prime_checks
            .iter_mut()
            .find(|pc| pc.k == 2 && pc.p == 3)
            .unwrap();
        pc.rank -= 1;
    }
    redigest(&mut r);
    assert!(matches!(
        rejected(&op, &r),
        VerifyRejection::ClaimMismatch { .. }
    ));
}

#[test]
fn a_consistent_rewrite_for_another_proposition_is_rejected() {
    // Run on the sphere, then relabel the op as the torus with every digest recomputed.
    let sphere = AtpuOp::BettiModP {
        facets: sphere_s2(),
        p: 2,
    };
    let torus = AtpuOp::BettiModP {
        facets: torus_3x3(),
        p: 2,
    };
    let mut r = run(&sphere);
    r.receipt.op_sha256 = sha256_json(&torus).unwrap();
    assert_eq!(
        rejected(&torus, &r),
        VerifyRejection::ClaimMismatch {
            what: "cell counts".into()
        }
    );

    // An answer of the wrong kind.
    let rank_op = AtpuOp::RankModP {
        matrix: d(&sphere_s2(), 1),
        p: 2,
    };
    r.receipt.op_sha256 = sha256_json(&rank_op).unwrap();
    assert_eq!(
        rejected(&rank_op, &r),
        VerifyRejection::ResultDoesNotAnswerOp
    );
}

#[test]
fn residuals_and_persistence_are_replayed() {
    let op = AtpuOp::BettiQ {
        facets: rp2_six_vertex(),
        primes: vec![2],
    };
    let mut r = run(&op);
    assert_eq!(r.receipt.verification, Verification::ResidualChecked);
    // Claim it was the rank of d_1 that failed to close.
    if let AtpuOutcome::Unresolved { k, .. } = &mut r.outcome {
        *k = 1;
    }
    redigest(&mut r);
    assert!(verify(&op, &r, &b()).is_err());

    // A residual listing fewer primes than were requested.
    let six = IntMatrix::from_rows(&[vec![6, 0], vec![0, 6]]).unwrap();
    let op = AtpuOp::RankQ {
        matrix: six,
        primes: vec![2, 3],
    };
    let mut r = run(&op);
    if let AtpuOutcome::Unresolved { residual, .. } = &mut r.outcome {
        residual.prime_ranks.pop();
        residual.prime_certificates.pop();
    }
    redigest(&mut r);
    assert!(matches!(
        rejected(&op, &r),
        VerifyRejection::ClaimMismatch { .. }
    ));

    let op = AtpuOp::Persistence {
        filtration: dimension_filtration(&sphere_s2()).unwrap(),
    };
    let mut r = run(&op);
    if let AtpuOutcome::Certified(AtpuResult::Persistence { pairs, .. }) = &mut r.outcome {
        pairs.essential.pop();
    }
    redigest(&mut r);
    assert_eq!(
        rejected(&op, &r),
        VerifyRejection::ClaimMismatch {
            what: "persistence pairs".into()
        }
    );
}

#[test]
fn verifier_budget_exhaustion_is_not_a_rejection() {
    let op = AtpuOp::BettiModP {
        facets: torus_3x3(),
        p: 2,
    };
    let r = run(&op);
    let tight = AtpuBudget {
        max_dense_entries: 10,
        ..AtpuBudget::default()
    };
    assert!(matches!(
        verify(&op, &r, &tight),
        Err(VerifyError::BudgetExhausted { .. })
    ));
}

#[test]
fn cli_round_trip() {
    let dir = std::env::temp_dir().join(format!("atpu_replay_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let op_path = dir.join("op.json");
    let op = AtpuOp::BettiQ {
        facets: klein_4x4(),
        primes: vec![M31, 2],
    };
    std::fs::write(&op_path, serde_json::to_vec(&op).unwrap()).unwrap();

    let produced = std::process::Command::new(env!("CARGO_BIN_EXE_atpu_run"))
        .arg(&op_path)
        .output()
        .unwrap();
    assert_eq!(
        produced.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&produced.stderr)
    );
    let pair_path = dir.join("pair.json");
    std::fs::write(&pair_path, &produced.stdout).unwrap();

    let check = |path: &std::path::Path| {
        std::process::Command::new(env!("CARGO_BIN_EXE_atpu_verify"))
            .arg(path)
            .output()
            .unwrap()
    };
    let ok = check(&pair_path);
    assert_eq!(
        ok.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&ok.stdout)
    );
    assert!(String::from_utf8_lossy(&ok.stdout).contains("AnswerCertified"));

    let mut pair: serde_json::Value = serde_json::from_slice(&produced.stdout).unwrap();
    pair["run"]["receipt"]["verification"] = "ResidualChecked".into();
    let bad_path = dir.join("bad.json");
    std::fs::write(&bad_path, serde_json::to_vec(&pair).unwrap()).unwrap();
    let bad = check(&bad_path);
    assert_eq!(bad.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&bad.stdout).contains("VerificationMismatch"));
    std::fs::remove_dir_all(&dir).unwrap();
}

fn refused(op: &AtpuOp, r: &AtpuRun) -> RefusalReason {
    match rejected(op, r) {
        VerifyRejection::InputRefused { reason } => reason,
        other => panic!("expected InputRefused, got {other:?}"),
    }
}

/// Take an honest run and rebind it to `op`, recomputing both digests.
fn rebind(mut r: AtpuRun, op: &AtpuOp) -> AtpuRun {
    r.receipt.op_sha256 = sha256_json(op).unwrap();
    redigest(&mut r);
    r
}

#[test]
fn forged_residual_with_no_primes_is_input_refused() {
    // The VM refuses an empty prime list, so no honest pair has one. A forger
    // takes a real residual, empties it, and redigests everything: the trial
    // set then matches the (empty) request and every carried certificate is
    // vacuously fine. Only the admission rule stops it.
    let two = IntMatrix::from_rows(&[vec![2, 0], vec![0, 2]]).unwrap();
    let empty = AtpuOp::RankQ {
        matrix: two.clone(),
        primes: vec![],
    };
    assert!(matches!(
        run(&empty).outcome,
        AtpuOutcome::Stopped(AtpuError::Refused(RefusalReason::NoPrimes))
    ));
    let mut r = run(&AtpuOp::RankQ {
        matrix: two,
        primes: vec![2],
    });
    if let AtpuOutcome::Unresolved { residual, .. } = &mut r.outcome {
        residual.prime_ranks.clear();
        residual.prime_certificates.clear();
    } else {
        panic!("expected a residual");
    }
    let r = rebind(r, &empty);
    assert_eq!(refused(&empty, &r), RefusalReason::NoPrimes);

    // The same for BettiQ, whose residual is at k = 2 of RP^2.
    let empty = AtpuOp::BettiQ {
        facets: rp2_six_vertex(),
        primes: vec![],
    };
    let mut r = run(&AtpuOp::BettiQ {
        facets: rp2_six_vertex(),
        primes: vec![2],
    });
    if let AtpuOutcome::Unresolved { residual, .. } = &mut r.outcome {
        residual.prime_ranks.clear();
        residual.prime_certificates.clear();
    } else {
        panic!("expected a residual");
    }
    let r = rebind(r, &empty);
    assert_eq!(refused(&empty, &r), RefusalReason::NoPrimes);
}

#[test]
fn duplicate_primes_are_refused_by_vm_and_verifier() {
    let a = IntMatrix::from_rows(&[vec![2, 0], vec![0, 3]]).unwrap();
    let dup = AtpuOp::RankQ {
        matrix: a.clone(),
        primes: vec![5, 2, 5],
    };
    assert!(matches!(
        run(&dup).outcome,
        AtpuOutcome::Stopped(AtpuError::Refused(RefusalReason::DuplicatePrime { p: 5 }))
    ));
    let honest = run(&AtpuOp::RankQ {
        matrix: a,
        primes: vec![5, 2],
    });
    let r = rebind(honest, &dup);
    assert_eq!(refused(&dup, &r), RefusalReason::DuplicatePrime { p: 5 });

    let dup = AtpuOp::BettiQ {
        facets: rp2_six_vertex(),
        primes: vec![3, 3],
    };
    assert!(matches!(
        run(&dup).outcome,
        AtpuOutcome::Stopped(AtpuError::Refused(RefusalReason::DuplicatePrime { p: 3 }))
    ));
    let honest = run(&AtpuOp::BettiQ {
        facets: rp2_six_vertex(),
        primes: vec![3],
    });
    let r = rebind(honest, &dup);
    assert_eq!(refused(&dup, &r), RefusalReason::DuplicatePrime { p: 3 });
}

#[test]
fn a_forged_modulus_is_refused_before_any_certificate_check() {
    let a = IntMatrix::from_rows(&[vec![1]]).unwrap();
    let op = AtpuOp::RankModP {
        matrix: a.clone(),
        p: 4,
    };
    let r = rebind(run(&AtpuOp::RankModP { matrix: a, p: 2 }), &op);
    assert!(matches!(refused(&op, &r), RefusalReason::NotPrime { .. }));
}

/// Every op whose verification does work, honest and accepted at the default
/// budget, must hit `BudgetExhausted` with a zero entry budget, never run to
/// completion and never report a rejection.
#[test]
fn verifier_entry_budget_binds_on_every_operation() {
    let zero = AtpuBudget {
        max_dense_entries: 0,
        ..AtpuBudget::default()
    };
    let mut kinds = std::collections::BTreeSet::new();
    for op in corpus() {
        let r = run(&op);
        if r.receipt.verification == Verification::NoAcceptedEvidence {
            continue;
        }
        if matches!(&op, AtpuOp::BettiModP { facets, .. } if facets.is_empty()) {
            continue; // nothing to rebuild or check
        }
        assert!(verify(&op, &r, &b()).is_ok(), "{op:?}");
        match verify(&op, &r, &zero) {
            Err(VerifyError::BudgetExhausted { .. }) => {}
            other => panic!("{op:?}: expected BudgetExhausted, got {other:?}"),
        }
        kinds.insert(
            format!("{op:?}")
                .split([' ', '{'])
                .next()
                .unwrap()
                .to_string(),
        );
    }
    let all: std::collections::BTreeSet<String> = [
        "RankModP",
        "RankQ",
        "BettiModP",
        "BettiQ",
        "Persistence",
        "CheckBoundarySquaredZero",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    assert_eq!(kinds, all);
}

#[test]
fn rational_bits_budget_binds_on_a_supplied_kernel() {
    // d_1 of RP^2 is 6 x 15 of rank 5: a ten-vector integer kernel carries bits.
    let op = AtpuOp::RankQ {
        matrix: d(&rp2_six_vertex(), 1),
        primes: vec![M31],
    };
    let r = run(&op);
    assert_eq!(r.receipt.verification, Verification::AnswerCertified);
    let tight = AtpuBudget {
        max_rational_bits: 1,
        ..AtpuBudget::default()
    };
    match verify(&op, &r, &tight) {
        Err(VerifyError::BudgetExhausted { resource, .. }) => assert_eq!(resource, "rational_bits"),
        other => panic!("expected BudgetExhausted, got {other:?}"),
    }
}

#[test]
fn cumulative_evidence_is_budgeted_in_vm_and_verifier() {
    let op = AtpuOp::BettiQ {
        facets: rp2_six_vertex(),
        primes: vec![M31, 2, 3],
    };
    let tight = AtpuBudget {
        max_evidence_entries: 10,
        ..AtpuBudget::default()
    };
    match execute(&op, &CpuEngine, &tight).unwrap().outcome {
        AtpuOutcome::Stopped(AtpuError::BudgetExhausted { resource, .. }) => {
            assert_eq!(resource, "evidence_entries")
        }
        other => panic!("expected an evidence stop, got {other:?}"),
    }
    let r = run(&op);
    match verify(&op, &r, &tight) {
        Err(VerifyError::BudgetExhausted { resource, .. }) => {
            assert_eq!(resource, "evidence_entries")
        }
        other => panic!("expected BudgetExhausted, got {other:?}"),
    }
    assert!(DEFAULT_EVIDENCE_ENTRIES > 10);

    // A forged pair padded with extra certificates is refused on size, before
    // any of them is checked.
    let mut r = run(&op);
    if let AtpuOutcome::Certified(AtpuResult::BettiQ { prime_checks, .. }) = &mut r.outcome {
        let pad = prime_checks[0].clone();
        prime_checks.extend(std::iter::repeat_n(pad, 200));
    }
    redigest(&mut r);
    let small = AtpuBudget {
        max_evidence_entries: u64::try_from(omega_atpu::vm::outcome_evidence_entries(
            &run(&op).outcome,
        ))
        .unwrap(),
        ..AtpuBudget::default()
    };
    assert!(verify(&op, &run(&op), &small).is_ok());
    assert!(matches!(
        verify(&op, &r, &small),
        Err(VerifyError::BudgetExhausted { .. })
    ));
}

fn cli(args: &[&std::ffi::OsStr]) -> std::process::Output {
    std::process::Command::new(env!("CARGO_BIN_EXE_atpu_verify"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn cli_exit_codes_distinguish_answer_residual_stop_and_size() {
    let dir = std::env::temp_dir().join(format!("atpu_exit_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let write = |name: &str, op: &AtpuOp| {
        let path = dir.join(name);
        let pair = serde_json::json!({ "op": op, "run": run(op) });
        std::fs::write(&path, serde_json::to_vec(&pair).unwrap()).unwrap();
        path
    };
    let answer = write(
        "answer.json",
        &AtpuOp::BettiModP {
            facets: sphere_s2(),
            p: 2,
        },
    );
    let residual = write(
        "residual.json",
        &AtpuOp::RankQ {
            matrix: IntMatrix::from_rows(&[vec![2, 0], vec![0, 2]]).unwrap(),
            primes: vec![2],
        },
    );
    let stop = write(
        "stop.json",
        &AtpuOp::RankModP {
            matrix: d(&sphere_s2(), 1),
            p: 4,
        },
    );
    let code = |p: &std::path::Path| cli(&[p.as_os_str()]).status.code();
    assert_eq!(code(&answer), Some(0));
    assert_eq!(code(&residual), Some(4));
    assert_eq!(code(&stop), Some(5));

    // Over the input cap: refused as bad input before parsing.
    let capped = cli(&[
        answer.as_os_str(),
        std::ffi::OsStr::new("--max-input-bytes"),
        std::ffi::OsStr::new("16"),
    ]);
    assert_eq!(capped.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&capped.stderr).contains("--max-input-bytes"));
    std::fs::remove_dir_all(&dir).unwrap();
}
