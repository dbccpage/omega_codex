//! ATPU v0 fixtures: known homology, torsion detection, persistence, and
//! negative cases (tampered certificates, refusals, budget exhaustion).

use omega_atpu::error::{AtpuError, CertificateRejection, RefusalReason};
use omega_atpu::fixtures::{dimension_filtration, klein_4x4, rp2_six_vertex, sphere_s2, torus_3x3};
use omega_atpu::modp::{
    check_rank_certificate, check_rank_certificate_for, is_prime_u32, CpuEngine, RankEngine,
};
use omega_atpu::persistence::{boundary_columns, check_persistence, reduce_cpu};
use omega_atpu::rational::{
    check_rational_rank, check_rational_unresolved, rational_rank_certificate,
};
use omega_atpu::receipt::Verification;
use omega_atpu::vm::{PrimeRankCheck, TorsionWitness};
use omega_atpu::{
    execute, AtpuBudget, AtpuOp, AtpuOutcome, AtpuResult, IntMatrix, SimplicialComplex,
};

const M31: u32 = 2_147_483_647;
const P1E9: u32 = 1_000_000_007;

fn budget() -> AtpuBudget {
    AtpuBudget::default()
}

fn betti_mod_p(facets: Vec<Vec<u32>>, p: u32) -> Vec<usize> {
    let run = execute(&AtpuOp::BettiModP { facets, p }, &CpuEngine, &budget()).expect("receipt");
    assert_eq!(run.receipt.verification, Verification::AnswerCertified);
    match run.outcome {
        AtpuOutcome::Certified(AtpuResult::Betti { betti, .. }) => betti,
        other => panic!("expected certified Betti numbers, got {other:?}"),
    }
}

fn betti_q(facets: Vec<Vec<u32>>, primes: Vec<u32>) -> (Vec<usize>, Vec<TorsionWitness>) {
    let (b, t, _) = betti_q_checks(facets, primes);
    (b, t)
}

fn betti_q_checks(
    facets: Vec<Vec<u32>>,
    primes: Vec<u32>,
) -> (Vec<usize>, Vec<TorsionWitness>, Vec<PrimeRankCheck>) {
    let run = execute(&AtpuOp::BettiQ { facets, primes }, &CpuEngine, &budget()).expect("receipt");
    assert_eq!(run.receipt.outcome_kind, "Certified");
    match run.outcome {
        AtpuOutcome::Certified(AtpuResult::BettiQ {
            betti,
            torsion,
            prime_checks,
            ..
        }) => (betti, torsion, prime_checks),
        other => panic!("expected certified rational Betti numbers, got {other:?}"),
    }
}

#[test]
fn trial_division_primality() {
    let small: Vec<u32> = (0..30).filter(|&n| is_prime_u32(n)).collect();
    assert_eq!(small, vec![2, 3, 5, 7, 11, 13, 17, 19, 23, 29]);
    assert!(is_prime_u32(M31));
    assert!(is_prime_u32(P1E9));
    assert!(!is_prime_u32(M31 - 2)); // 2147483645 = 5 * 429496729
}

#[test]
fn sphere_torus_klein_rp2_over_gf2() {
    assert_eq!(betti_mod_p(sphere_s2(), 2), vec![1, 0, 1]);
    assert_eq!(betti_mod_p(torus_3x3(), 2), vec![1, 2, 1]);
    assert_eq!(betti_mod_p(klein_4x4(), 2), vec![1, 2, 1]);
    assert_eq!(betti_mod_p(rp2_six_vertex(), 2), vec![1, 1, 1]);
}

#[test]
fn odd_prime_does_not_see_two_torsion() {
    assert_eq!(betti_mod_p(rp2_six_vertex(), 3), vec![1, 0, 0]);
    assert_eq!(betti_mod_p(klein_4x4(), M31), vec![1, 1, 0]);
}

#[test]
fn rational_betti_and_torsion_witnesses() {
    let primes = vec![M31, 2, 3];
    assert_eq!(
        betti_q(sphere_s2(), primes.clone()),
        (vec![1, 0, 1], vec![])
    );
    assert_eq!(
        betti_q(torus_3x3(), primes.clone()),
        (vec![1, 2, 1], vec![])
    );

    // RP^2: d_2 has rank 10 over Q and 9 over GF(2), so H_1(Z) has 2-torsion; nothing at 3.
    let (b, t, checks) = betti_q_checks(rp2_six_vertex(), primes.clone());
    assert_eq!(b, vec![1, 0, 0]);
    let summary: Vec<(usize, u32, usize, usize)> = t
        .iter()
        .map(|w| (w.k, w.p, w.rank_mod_p, w.rank_q))
        .collect();
    assert_eq!(summary, vec![(2, 2, 9, 10)]);
    // The witness points at its prime check, whose certificate re-checks against d_2 mod 2.
    let pc = &checks[t[0].prime_check];
    assert_eq!((pc.k, pc.p, pc.rank), (2, 2, 9));
    let d2 = SimplicialComplex::from_facets(&rp2_six_vertex(), 1000)
        .unwrap()
        .boundary(2)
        .unwrap();
    assert_eq!(
        check_rank_certificate_for(&d2, 2, &pc.certificate).unwrap(),
        9
    );

    // Klein bottle: H_1(Z) = Z + Z/2, so the witness is again at k = 2, p = 2.
    let (b, t) = betti_q(klein_4x4(), primes);
    assert_eq!(b, vec![1, 1, 0]);
    assert_eq!(t.len(), 1);
    assert_eq!((t[0].k, t[0].p), (2, 2));
}

#[test]
fn rank_q_unresolved_when_every_prime_divides_the_top_invariant_factor() {
    // A = [2 0; 0 2]: rank_Q = 2, rank mod 2 = 0. Only p = 2 supplied, so the bounds cannot close.
    let a = IntMatrix::from_rows(&[vec![2, 0], vec![0, 2]]).unwrap();
    let run = execute(
        &AtpuOp::RankQ {
            matrix: a.clone(),
            primes: vec![2],
        },
        &CpuEngine,
        &budget(),
    )
    .unwrap();
    match run.outcome {
        AtpuOutcome::Unresolved { residual, .. } => {
            assert_eq!(residual.upper_bound, 2);
            assert_eq!(residual.prime_ranks.len(), 1);
            assert_eq!(residual.prime_ranks[0].rank, 0);
            // The residual keeps its certificates and they re-check.
            check_rational_unresolved(&a, &residual).unwrap();
            let mut lied = residual.clone();
            lied.prime_ranks[0].rank = 1;
            assert!(check_rational_unresolved(&a, &lied).is_err());
            let mut lied = residual;
            lied.upper_bound = 1;
            assert!(check_rational_unresolved(&a, &lied).is_err());
        }
        other => panic!("expected Unresolved, got {other:?}"),
    }
    assert_eq!(run.receipt.verification, Verification::ResidualChecked);
    let run = execute(
        &AtpuOp::RankQ {
            matrix: a,
            primes: vec![2, 3],
        },
        &CpuEngine,
        &budget(),
    )
    .unwrap();
    assert!(matches!(
        run.outcome,
        AtpuOutcome::Certified(AtpuResult::RankQ { rank: 2, .. })
    ));
}

#[test]
fn tampered_rank_certificates_are_rejected() {
    let cx = SimplicialComplex::from_facets(&rp2_six_vertex(), 1000).unwrap();
    let d2 = cx.boundary(2).unwrap();
    let good = CpuEngine.rank_certificate(&d2, 2, &budget()).unwrap();
    assert_eq!(check_rank_certificate(&d2, &good).unwrap(), 9);

    // Claim one more rank than is true by dropping a kernel vector and inventing a pivot.
    let mut over = good.clone();
    over.rank += 1;
    over.kernel.pop();
    assert!(check_rank_certificate(&d2, &over).is_err());

    // Corrupt X: the left inverse fails.
    let mut bad_left = good.clone();
    let c0 = bad_left.pivot_cols[0];
    let k = (0..d2.rows)
        .find(|&k| d2.get(k, c0) % 2 != 0)
        .expect("pivot column is nonzero");
    bad_left.left[0][k] ^= 1;
    assert!(matches!(
        check_rank_certificate(&d2, &bad_left),
        Err(AtpuError::CertificateRejected {
            rejection: CertificateRejection::LeftInverseFails { .. },
            ..
        })
    ));

    // Corrupt a kernel vector on a pivot coordinate: it leaves the kernel.
    let mut bad_kernel = good.clone();
    let c = bad_kernel.pivot_cols[0];
    bad_kernel.kernel[0][c] ^= 1;
    assert!(matches!(
        check_rank_certificate(&d2, &bad_kernel),
        Err(AtpuError::CertificateRejected {
            rejection: CertificateRejection::KernelVectorNotInKernel { .. },
            ..
        })
    ));

    // A certificate for GF(2) does not certify GF(3): rank differs.
    let mut wrong_p = good;
    wrong_p.p = 3;
    assert!(check_rank_certificate(&d2, &wrong_p).is_err());
}

#[test]
fn tampered_rational_certificate_is_rejected() {
    let cx = SimplicialComplex::from_facets(&torus_3x3(), 1000).unwrap();
    let d1 = cx.boundary(1).unwrap();
    let mut cert = rational_rank_certificate(&d1, &[M31], &CpuEngine, &budget())
        .unwrap()
        .unwrap();
    assert_eq!(check_rational_rank(&d1, &cert).unwrap(), 8);
    cert.kernel.vectors[0][0] += 1;
    assert!(check_rational_rank(&d1, &cert).is_err());
}

#[test]
fn refusals_are_typed() {
    let a = IntMatrix::from_rows(&[vec![1, 1]]).unwrap();
    let stop = |p| match execute(
        &AtpuOp::RankModP {
            matrix: a.clone(),
            p,
        },
        &CpuEngine,
        &budget(),
    )
    .unwrap()
    .outcome
    {
        AtpuOutcome::Stopped(e) => e,
        other => panic!("expected a stop, got {other:?}"),
    };
    assert_eq!(
        stop(4),
        AtpuError::Refused(RefusalReason::NotPrime { p: 4 })
    );
    assert_eq!(
        stop(u32::MAX),
        AtpuError::Refused(RefusalReason::ModulusTooLarge { p: u32::MAX })
    );
    assert!(IntMatrix::new(2, 2, vec![1, 2, 3]).is_err());
    assert!(SimplicialComplex::from_facets(&[vec![1, 1, 2]], 100).is_err());
}

#[test]
fn budget_exhaustion_is_not_a_refusal() {
    let big = AtpuBudget {
        max_cells: 10,
        max_dense_entries: 1_000,
        ..AtpuBudget::default()
    };
    let run = execute(
        &AtpuOp::BettiModP {
            facets: torus_3x3(),
            p: 2,
        },
        &CpuEngine,
        &big,
    )
    .unwrap();
    assert_eq!(run.receipt.outcome_kind, "BudgetExhausted");
    let tiny = AtpuBudget {
        max_cells: 1_000,
        max_dense_entries: 10,
        ..AtpuBudget::default()
    };
    let run = execute(
        &AtpuOp::BettiModP {
            facets: torus_3x3(),
            p: 2,
        },
        &CpuEngine,
        &tiny,
    )
    .unwrap();
    assert!(
        matches!(run.outcome, AtpuOutcome::Stopped(AtpuError::BudgetExhausted { ref resource, .. }) if resource == "boundary_entries")
    );
}

#[test]
fn persistence_of_sphere_and_rp2() {
    for (facets, essential_dims) in [
        (sphere_s2(), vec![0usize, 2]),
        (rp2_six_vertex(), vec![0, 1, 2]),
    ] {
        let filtration = dimension_filtration(&facets).unwrap();
        let d = boundary_columns(&filtration).unwrap();
        let cert = reduce_cpu(&d);
        let pairs = check_persistence(&d, &cert).unwrap();
        let dims: Vec<usize> = pairs
            .essential
            .iter()
            .map(|&i| filtration[i].len() - 1)
            .collect();
        assert_eq!(dims, essential_dims);
    }
}

#[test]
fn persistence_rejects_tampering_and_bad_filtrations() {
    let filtration = dimension_filtration(&torus_3x3()).unwrap();
    let d = boundary_columns(&filtration).unwrap();
    let mut cert = reduce_cpu(&d);
    let j = (0..d.len()).find(|&j| cert.transform[j].len() > 1).unwrap();
    cert.transform[j].remove(0);
    assert!(check_persistence(&d, &cert).is_err());

    let mut out_of_order = filtration.clone();
    let last_vertex = out_of_order.iter().position(|s| s.len() == 2).unwrap() - 1;
    let v = out_of_order.remove(last_vertex);
    out_of_order.push(v);
    assert!(matches!(
        boundary_columns(&out_of_order),
        Err(AtpuError::Refused(
            RefusalReason::FiltrationNotFaceClosed { .. }
        ))
    ));
}

#[test]
fn boundary_squared_is_zero_and_receipts_are_deterministic() {
    let op = AtpuOp::CheckBoundarySquaredZero {
        facets: klein_4x4(),
    };
    let a = execute(&op, &CpuEngine, &budget()).unwrap();
    let b = execute(&op, &CpuEngine, &budget()).unwrap();
    assert!(
        matches!(a.outcome, AtpuOutcome::Certified(AtpuResult::BoundarySquaredZero { ref degrees_checked }) if degrees_checked == &vec![2])
    );
    assert_eq!(a.receipt, b.receipt);
    assert_eq!(a.receipt.op_sha256.len(), 64);
}
