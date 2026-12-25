//! Dishonest and careless proposers, malformed inputs, and oversize requests.
//!
//! The principle under test: a valid certificate is not the same as a
//! certificate valid for the requested proposition. Every engine here returns
//! something internally consistent; the host must still refuse to certify it
//! unless it answers the question that was asked.

use omega_atpu::error::{AtpuError, CertificateRejection, RefusalReason};
use omega_atpu::fixtures::{klein_4x4, random_flag_facets, rp2_six_vertex, sphere_s2, torus_3x3};
use omega_atpu::modp::{check_rank_certificate, check_rank_certificate_for, CpuEngine, RankEngine};
use omega_atpu::rational::integer_kernel;
use omega_atpu::receipt::Verification;
use omega_atpu::{
    execute, AtpuBudget, AtpuOp, AtpuOutcome, AtpuResult, IntMatrix, ModPRankCertificate,
};

const M31: u32 = 2_147_483_647;

/// Answers every request with an honest certificate for a different prime.
struct WrongPrime(u32);

impl RankEngine for WrongPrime {
    fn name(&self) -> String {
        format!("wrong-prime-{}", self.0)
    }
    fn rank_certificate(
        &self,
        a: &IntMatrix,
        _p: u32,
        budget: &AtpuBudget,
    ) -> Result<ModPRankCertificate, AtpuError> {
        CpuEngine.rank_certificate(a, self.0, budget)
    }
}

/// Answers every request with an honest certificate for a different matrix.
struct WrongMatrix(IntMatrix);

impl RankEngine for WrongMatrix {
    fn name(&self) -> String {
        "wrong-matrix".into()
    }
    fn rank_certificate(
        &self,
        _a: &IntMatrix,
        p: u32,
        budget: &AtpuBudget,
    ) -> Result<ModPRankCertificate, AtpuError> {
        CpuEngine.rank_certificate(&self.0, p, budget)
    }
}

/// Must never be reached: the host refuses or budgets before asking it.
struct MustNotBeCalled;

impl RankEngine for MustNotBeCalled {
    fn name(&self) -> String {
        "must-not-be-called".into()
    }
    fn rank_certificate(
        &self,
        _a: &IntMatrix,
        _p: u32,
        _budget: &AtpuBudget,
    ) -> Result<ModPRankCertificate, AtpuError> {
        panic!("the host consulted the engine before its own admission checks");
    }
}

fn outcome(op: AtpuOp, engine: &dyn RankEngine, budget: &AtpuBudget) -> AtpuOutcome {
    let run = execute(&op, engine, budget).expect("receipt");
    assert_eq!(
        run.receipt.verification,
        match run.outcome {
            AtpuOutcome::Certified(_) => Verification::AnswerCertified,
            AtpuOutcome::Unresolved { .. } => Verification::ResidualChecked,
            AtpuOutcome::Stopped(_) => Verification::NoAcceptedEvidence,
        }
    );
    run.outcome
}

fn is_modulus_mismatch(o: &AtpuOutcome, requested: u32, certified: u32) -> bool {
    matches!(
        o,
        AtpuOutcome::Stopped(AtpuError::CertificateRejected {
            rejection: CertificateRejection::ModulusMismatch { requested: r, certified: c },
            ..
        }) if *r == requested && *c == certified
    )
}

#[test]
fn wrong_prime_certificate_is_rejected_for_rank_mod_p() {
    // A = [2]: rank 0 mod 2, rank 1 mod 3. The p = 3 certificate is valid, for p = 3.
    let a = IntMatrix::from_rows(&[vec![2]]).unwrap();
    let cert3 = CpuEngine
        .rank_certificate(&a, 3, &AtpuBudget::default())
        .unwrap();
    assert_eq!(check_rank_certificate(&a, &cert3).unwrap(), 1);
    assert!(matches!(
        check_rank_certificate_for(&a, 2, &cert3),
        Err(AtpuError::CertificateRejected {
            rejection: CertificateRejection::ModulusMismatch {
                requested: 2,
                certified: 3
            },
            ..
        })
    ));
    let o = outcome(
        AtpuOp::RankModP { matrix: a, p: 2 },
        &WrongPrime(3),
        &AtpuBudget::default(),
    );
    assert!(is_modulus_mismatch(&o, 2, 3), "{o:?}");
}

#[test]
fn wrong_prime_certificate_is_rejected_on_every_op_that_asks_for_a_rank() {
    let b = AtpuBudget::default();
    let o = outcome(
        AtpuOp::BettiModP {
            facets: rp2_six_vertex(),
            p: 2,
        },
        &WrongPrime(3),
        &b,
    );
    assert!(is_modulus_mismatch(&o, 2, 3), "BettiModP: {o:?}");

    let a = IntMatrix::from_rows(&[vec![2]]).unwrap();
    let o = outcome(
        AtpuOp::RankQ {
            matrix: a,
            primes: vec![2],
        },
        &WrongPrime(3),
        &b,
    );
    assert!(is_modulus_mismatch(&o, 2, 3), "RankQ: {o:?}");

    let o = outcome(
        AtpuOp::BettiQ {
            facets: rp2_six_vertex(),
            primes: vec![M31, 2],
        },
        &WrongPrime(3),
        &b,
    );
    assert!(is_modulus_mismatch(&o, M31, 3), "BettiQ: {o:?}");
}

#[test]
fn certificate_for_a_different_matrix_is_rejected() {
    let a = IntMatrix::from_rows(&[vec![1, 0], vec![0, 1]]).unwrap();
    let other = IntMatrix::from_rows(&[vec![1, 1], vec![1, 1]]).unwrap();
    let o = outcome(
        AtpuOp::RankModP {
            matrix: a.clone(),
            p: 2,
        },
        &WrongMatrix(other),
        &AtpuBudget::default(),
    );
    assert!(
        matches!(o, AtpuOutcome::Stopped(AtpuError::CertificateRejected { ref engine, .. }) if engine == "wrong-matrix"),
        "{o:?}"
    );
    let wider = IntMatrix::from_rows(&[vec![1, 0, 0], vec![0, 1, 0]]).unwrap();
    let o = outcome(
        AtpuOp::RankModP { matrix: a, p: 2 },
        &WrongMatrix(wider),
        &AtpuBudget::default(),
    );
    assert!(
        matches!(
            o,
            AtpuOutcome::Stopped(AtpuError::CertificateRejected {
                rejection: CertificateRejection::ShapeMismatch { .. },
                ..
            })
        ),
        "{o:?}"
    );
}

#[test]
fn malformed_deserialized_matrix_is_refused_not_a_panic() {
    let bad: IntMatrix = serde_json::from_str(r#"{"rows":1,"cols":1,"data":[]}"#).unwrap();
    let shape = AtpuError::Refused(RefusalReason::Shape {
        rows: 1,
        cols: 1,
        len: 0,
    });
    for op in [
        AtpuOp::RankModP {
            matrix: bad.clone(),
            p: 2,
        },
        AtpuOp::RankQ {
            matrix: bad.clone(),
            primes: vec![2],
        },
    ] {
        match outcome(op, &MustNotBeCalled, &AtpuBudget::default()) {
            AtpuOutcome::Stopped(e) => assert_eq!(e, shape),
            other => panic!("expected Refused(Shape), got {other:?}"),
        }
    }
    // Direct calls refuse too.
    let good = IntMatrix::from_rows(&[vec![1]]).unwrap();
    let cert = CpuEngine
        .rank_certificate(&good, 2, &AtpuBudget::default())
        .unwrap();
    assert_eq!(check_rank_certificate(&bad, &cert), Err(shape.clone()));
    assert_eq!(
        CpuEngine.rank_certificate(&bad, 2, &AtpuBudget::default()),
        Err(shape.clone())
    );
    assert_eq!(integer_kernel(&bad, &AtpuBudget::default()), Err(shape));
    // An overflowing shape is refused, not wrapped.
    let huge: IntMatrix =
        serde_json::from_str(&format!(r#"{{"rows":{},"cols":2,"data":[]}}"#, usize::MAX)).unwrap();
    assert!(matches!(huge.validate(), Err(RefusalReason::Shape { .. })));
}

#[test]
fn oversize_certificate_is_budgeted_before_the_engine_runs() {
    // 0 x 100000: the kernel certificate alone would be 10^10 entries (about 40 GB).
    let wide = IntMatrix::zeros(0, 100_000);
    let o = outcome(
        AtpuOp::RankModP {
            matrix: wide.clone(),
            p: 2,
        },
        &MustNotBeCalled,
        &AtpuBudget::default(),
    );
    assert!(
        matches!(o, AtpuOutcome::Stopped(AtpuError::BudgetExhausted { ref resource, required, .. })
            if resource == "dense_entries" && required == 10_000_000_000),
        "{o:?}"
    );
    // The CPU engine applies the same bound on its own.
    assert!(matches!(
        CpuEngine.rank_certificate(&wide, 2, &AtpuBudget::default()),
        Err(AtpuError::BudgetExhausted { .. })
    ));
    // Over Q the host's rational kernel is admitted first.
    let o = outcome(
        AtpuOp::RankQ {
            matrix: wide,
            primes: vec![2],
        },
        &MustNotBeCalled,
        &AtpuBudget::default(),
    );
    assert!(
        matches!(o, AtpuOutcome::Stopped(AtpuError::BudgetExhausted { ref resource, .. }) if resource == "rational_kernel_entries"),
        "{o:?}"
    );
}

#[test]
fn boundaries_and_persistence_are_budgeted_before_allocation() {
    let tight = AtpuBudget {
        max_cells: 100_000,
        max_dense_entries: 200,
        ..AtpuBudget::default()
    };
    for op in [
        AtpuOp::BettiModP {
            facets: torus_3x3(),
            p: 2,
        },
        AtpuOp::BettiQ {
            facets: torus_3x3(),
            primes: vec![2],
        },
        AtpuOp::CheckBoundarySquaredZero {
            facets: torus_3x3(),
        },
    ] {
        let o = outcome(op.clone(), &MustNotBeCalled, &tight);
        assert!(
            matches!(o, AtpuOutcome::Stopped(AtpuError::BudgetExhausted { ref resource, .. }) if resource == "boundary_entries"),
            "{op:?}: {o:?}"
        );
    }
    let filtration = omega_atpu::fixtures::dimension_filtration(&torus_3x3()).unwrap();
    let o = outcome(AtpuOp::Persistence { filtration }, &MustNotBeCalled, &tight);
    assert!(
        matches!(o, AtpuOutcome::Stopped(AtpuError::BudgetExhausted { ref resource, .. }) if resource == "persistence_entries"),
        "{o:?}"
    );
}

fn ranks_q(facets: &[Vec<u32>]) -> (Vec<usize>, Vec<usize>) {
    let o = outcome(
        AtpuOp::BettiQ {
            facets: facets.to_vec(),
            primes: vec![M31, 1_000_000_007],
        },
        &CpuEngine,
        &AtpuBudget::default(),
    );
    match o {
        AtpuOutcome::Certified(AtpuResult::BettiQ {
            betti,
            boundary_ranks,
            ..
        }) => (betti, boundary_ranks),
        other => panic!("expected certified BettiQ, got {other:?}"),
    }
}

fn ranks_mod_p(facets: &[Vec<u32>], p: u32) -> (Vec<usize>, Vec<usize>) {
    let o = outcome(
        AtpuOp::BettiModP {
            facets: facets.to_vec(),
            p,
        },
        &CpuEngine,
        &AtpuBudget::default(),
    );
    match o {
        AtpuOutcome::Certified(AtpuResult::Betti {
            betti,
            boundary_ranks,
            ..
        }) => (betti, boundary_ranks),
        other => panic!("expected certified Betti, got {other:?}"),
    }
}

/// Universal coefficients: beta_k(F_p) = beta_k(Q) + tau_k(p) + tau_{k-1}(p), with
/// tau_{k-1}(p) = rank_Q(d_k) - rank_p(d_k). Given the ranks this is an identity,
/// so the test checks that two independent pipelines (BettiModP and BettiQ) agree,
/// and that no prime ever raises a rank above its rational value.
#[test]
fn universal_coefficient_cross_check() {
    let mut corpus = vec![sphere_s2(), torus_3x3(), klein_4x4(), rp2_six_vertex()];
    for seed in 1..=4u64 {
        corpus.push(random_flag_facets(12, 450, seed, 3));
    }
    for facets in &corpus {
        let (beta_q, rank_q) = ranks_q(facets);
        for p in [2u32, 3, 5] {
            let (beta_p, rank_p) = ranks_mod_p(facets, p);
            assert_eq!(rank_p.len(), rank_q.len());
            // tau[j] = p-torsion rank of H_{j-1}(Z), from d_j.
            let tau: Vec<usize> = rank_q
                .iter()
                .zip(&rank_p)
                .map(|(&q, &r)| q.checked_sub(r).expect("rank mod p exceeds rank over Q"))
                .collect();
            for k in 0..beta_q.len() {
                let tau_k = tau.get(k + 1).copied().unwrap_or(0);
                let tau_km1 = tau[k];
                assert_eq!(beta_p[k], beta_q[k] + tau_k + tau_km1, "p = {p}, k = {k}");
            }
        }
    }
}

// ---- Second review (f3000de): zero-storage shapes and the bench path ----

fn tall_empty() -> IntMatrix {
    // usize::MAX x 0 with no data: a valid shape that stores nothing.
    serde_json::from_str(&format!(r#"{{"rows":{},"cols":0,"data":[]}}"#, usize::MAX)).unwrap()
}

#[test]
fn rank_q_on_tall_empty_matrix_is_budgeted_not_a_panic() {
    let a = tall_empty();
    assert!(a.validate().is_ok());
    let o = std::panic::catch_unwind(|| {
        outcome(
            AtpuOp::RankQ {
                matrix: a.clone(),
                primes: vec![2],
            },
            &MustNotBeCalled,
            &AtpuBudget::default(),
        )
    })
    .expect("RankQ on usize::MAX x 0 must not panic");
    assert!(
        matches!(o, AtpuOutcome::Stopped(AtpuError::BudgetExhausted { ref resource, .. }) if resource == "rational_kernel_entries"),
        "{o:?}"
    );
    let o = std::panic::catch_unwind(|| {
        outcome(
            AtpuOp::RankModP {
                matrix: a.clone(),
                p: 2,
            },
            &MustNotBeCalled,
            &AtpuBudget::default(),
        )
    })
    .expect("RankModP on usize::MAX x 0 must not panic");
    assert!(
        matches!(o, AtpuOutcome::Stopped(AtpuError::BudgetExhausted { ref resource, .. }) if resource == "dense_entries"),
        "{o:?}"
    );
    assert!(matches!(
        integer_kernel(&a, &AtpuBudget::default()),
        Err(AtpuError::BudgetExhausted { .. })
    ));
}

#[test]
fn checkers_on_zero_storage_shapes_neither_allocate_nor_loop() {
    let a = tall_empty();
    let empty = ModPRankCertificate {
        p: 2,
        rows: usize::MAX,
        cols: 0,
        rank: 0,
        pivot_cols: vec![],
        left: vec![],
        kernel: vec![],
    };
    let r = std::panic::catch_unwind(|| check_rank_certificate_for(&a, 2, &empty))
        .expect("checker must not panic on usize::MAX x 0");
    assert_eq!(r, Ok(0));
    let k = omega_atpu::rational::IntegerKernelCertificate {
        cols: 0,
        free_cols: vec![],
        vectors: vec![],
    };
    let r = std::panic::catch_unwind(|| omega_atpu::rational::check_integer_kernel(&a, &k))
        .expect("kernel checker must not panic on usize::MAX x 0");
    assert_eq!(r, Ok(0));
}

#[test]
fn checked_mul_refuses_an_unrepresentable_output_shape() {
    let a = tall_empty();
    let b = IntMatrix::zeros(0, 2);
    assert!(matches!(
        std::panic::catch_unwind(|| a.checked_mul(&b)),
        Ok(None)
    ));
    let wide: IntMatrix =
        serde_json::from_str(&format!(r#"{{"rows":0,"cols":{},"data":[]}}"#, usize::MAX)).unwrap();
    let c = IntMatrix::zeros(2, 0);
    assert!(matches!(
        std::panic::catch_unwind(|| c.checked_mul(&wide)),
        Ok(None)
    ));
    // A representable empty product is still computed, without iterating the empty dimension.
    let d = IntMatrix::zeros(0, 0);
    let out = a
        .checked_mul(&d)
        .expect("usize::MAX x 0 times 0 x 0 is representable");
    assert_eq!((out.rows, out.cols, out.data.len()), (usize::MAX, 0, 0));
}

/// The review's bench case: 300 vertices, 300 permille, seed 1, dimension 2.
const BENCH_BUDGET: AtpuBudget = AtpuBudget {
    max_cells: 5_000_000,
    max_dense_entries: 4_000_000_000,
    max_rational_bits: omega_atpu::vm::DEFAULT_RATIONAL_BITS,
    max_evidence_entries: omega_atpu::vm::DEFAULT_EVIDENCE_ENTRIES,
};

#[test]
fn bench_sized_boundary_is_budget_exhausted_before_construction() {
    use omega_atpu::fixtures::random_flag_facets_bounded;
    use omega_atpu::vm::boundary_admitted;
    let facets = random_flag_facets_bounded(300, 300, 1, 2, &BENCH_BUDGET).unwrap();
    let cx = omega_atpu::SimplicialComplex::from_facets(&facets, BENCH_BUDGET.max_cells).unwrap();
    assert_eq!(cx.counts(), vec![300, 13_398, 118_759]);
    assert_eq!(cx.boundary_shape(2), (13_398, 118_759));
    match boundary_admitted(&cx, 2, &BENCH_BUDGET) {
        Err(AtpuError::BudgetExhausted {
            resource, required, ..
        }) => {
            assert_eq!(resource, "boundary_entries");
            assert_eq!(required, 15_874_339_567);
        }
        other => panic!("expected BudgetExhausted, got {other:?}"),
    }
}

#[test]
fn fixture_generation_is_bounded() {
    use omega_atpu::fixtures::{random_flag_facets, random_flag_facets_bounded};
    // Same output as the unbounded generator when it fits.
    assert_eq!(
        random_flag_facets_bounded(14, 450, 3, 3, &AtpuBudget::default()).unwrap(),
        random_flag_facets(14, 450, 3, 3)
    );
    let small = AtpuBudget {
        max_cells: 1_000,
        max_dense_entries: 4_000_000_000,
        ..AtpuBudget::default()
    };
    assert!(matches!(
        random_flag_facets_bounded(300, 300, 1, 2, &small),
        Err(AtpuError::BudgetExhausted { ref resource, .. }) if resource == "cells"
    ));
    // 100000^2 adjacency entries exceed the bench budget: refused before allocation.
    assert!(matches!(
        random_flag_facets_bounded(100_000, 300, 1, 2, &BENCH_BUDGET),
        Err(AtpuError::BudgetExhausted { ref resource, .. }) if resource == "adjacency_entries"
    ));
}

#[test]
fn bench_binary_reports_budget_exhaustion_instead_of_allocating() {
    // With a 10^6-entry budget both boundaries of the 300-vertex complex must be
    // refused before construction; building d_2 alone would need about 12.7 GB.
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_atpu_bench"))
        .args([
            "--vertices",
            "300",
            "--permille",
            "300",
            "--seed",
            "1",
            "--max-dim",
            "2",
            "--max-dense-entries",
            "1000000",
        ])
        .output()
        .expect("run atpu_bench");
    assert_eq!(
        out.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let record: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let stops: Vec<String> = record["boundaries"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["stop"].as_str().unwrap_or("").to_string())
        .collect();
    assert_eq!(stops.len(), 2);
    assert!(
        stops
            .iter()
            .all(|s| s.contains("BudgetExhausted") && s.contains("boundary_entries")),
        "{stops:?}"
    );
}

// ---- Third review (b2ff4ca): dimension loop, rational bit growth, receipt status ----

#[test]
fn clique_generation_stops_at_an_empty_layer() {
    use omega_atpu::fixtures::{random_flag_facets, random_flag_facets_bounded};
    let huge = 1_000_000_000_000usize;
    // One vertex: no edges, so the first layer past the vertices is empty.
    assert_eq!(random_flag_facets(1, 300, 1, huge), vec![vec![0]]);
    assert_eq!(
        random_flag_facets_bounded(1, 300, 1, huge, &AtpuBudget::default()).unwrap(),
        vec![vec![0]]
    );
    // Complete graph on 5 vertices: every nonempty subset, 2^5 - 1 = 31, then stop.
    assert_eq!(random_flag_facets(5, 1000, 1, huge).len(), 31);
    // The bench binary returns promptly too.
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_atpu_bench"))
        .args(["--vertices", "1", "--max-dim", "1000000000000"])
        .output()
        .expect("run atpu_bench");
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn rational_bit_growth_is_budgeted() {
    let d1 = omega_atpu::SimplicialComplex::from_facets(&torus_3x3(), 1000)
        .unwrap()
        .boundary(1)
        .unwrap();
    let starved = AtpuBudget {
        max_rational_bits: 64,
        ..AtpuBudget::default()
    };
    assert!(matches!(
        integer_kernel(&d1, &starved),
        Err(AtpuError::BudgetExhausted { ref resource, limit: 64, .. }) if resource == "rational_bits"
    ));
    let o = outcome(
        AtpuOp::RankQ {
            matrix: d1.clone(),
            primes: vec![M31],
        },
        &MustNotBeCalled,
        &starved,
    );
    assert!(
        matches!(o, AtpuOutcome::Stopped(AtpuError::BudgetExhausted { ref resource, .. }) if resource == "rational_bits"),
        "{o:?}"
    );
    // Entries that grow: in the reduced form of a dense 6 x 12 integer matrix the
    // six free columns hold ratios of 6 x 6 minors, far longer than the inputs.
    let rows: Vec<Vec<i64>> = (0..6i64)
        .map(|i| {
            (0..12i64)
                .map(|j| (i * 7 + j * 13 + i * j * 5) % 97 - 48)
                .collect()
        })
        .collect();
    let v = IntMatrix::from_rows(&rows).unwrap();
    let k = integer_kernel(&v, &AtpuBudget::default()).unwrap();
    assert_eq!(k.vectors.len(), 6);
    // Exactly the bits of the input (numerator bits + 1 denominator bit each):
    // loading succeeds, so the stop below is growth during elimination.
    let input_bits: u64 = v
        .data
        .iter()
        .map(|&x| u64::from(64 - x.unsigned_abs().leading_zeros()) + 1)
        .sum();
    let tight = AtpuBudget {
        max_rational_bits: input_bits,
        ..AtpuBudget::default()
    };
    assert!(matches!(
        integer_kernel(&v, &tight),
        Err(AtpuError::BudgetExhausted { ref resource, .. }) if resource == "rational_bits"
    ));
    // An old receipt-free budget without the field still deserialises, with the default.
    let b: AtpuBudget = serde_json::from_str(r#"{"max_cells":10,"max_dense_entries":20}"#).unwrap();
    assert_eq!(b.max_rational_bits, omega_atpu::vm::DEFAULT_RATIONAL_BITS);
}

#[test]
fn receipt_separates_a_certified_answer_from_a_checked_residual() {
    let b = AtpuBudget::default();
    let a = IntMatrix::from_rows(&[vec![2, 0], vec![0, 2]]).unwrap();
    let certified = execute(
        &AtpuOp::RankQ {
            matrix: a.clone(),
            primes: vec![3],
        },
        &CpuEngine,
        &b,
    )
    .unwrap();
    let residual = execute(
        &AtpuOp::RankQ {
            matrix: a.clone(),
            primes: vec![2],
        },
        &CpuEngine,
        &b,
    )
    .unwrap();
    let stopped = execute(
        &AtpuOp::RankQ {
            matrix: a,
            primes: vec![4],
        },
        &CpuEngine,
        &b,
    )
    .unwrap();
    assert_eq!(
        certified.receipt.verification,
        Verification::AnswerCertified
    );
    assert_eq!(residual.receipt.verification, Verification::ResidualChecked);
    assert_eq!(
        stopped.receipt.verification,
        Verification::NoAcceptedEvidence
    );
    assert_eq!(certified.receipt.schema, "omega_atpu.receipt.v1");
}

// ---- Fourth review (03bc3bb): input length admitted before normalisation ----

#[test]
fn oversized_duplicate_facet_is_refused_before_normalisation() {
    // Ten million copies of one vertex. Normalising first would dedup and report
    // MalformedSimplex; admitting the length first reports facet_vertices.
    let facet = vec![1u32; 10_000_000];
    let expected = AtpuError::BudgetExhausted {
        resource: "facet_vertices".into(),
        limit: omega_atpu::complex::MAX_FACET_VERTICES as u64,
        required: 10_000_000,
    };
    assert_eq!(
        omega_atpu::complex::normalise_simplex(&facet),
        Err(expected.clone())
    );
    assert_eq!(
        omega_atpu::SimplicialComplex::from_facets(&[facet.clone()], 1),
        Err(expected.clone())
    );
    assert_eq!(
        omega_atpu::persistence::boundary_columns(&[facet.clone()]),
        Err(expected.clone())
    );
    let b = AtpuBudget::default();
    for op in [
        AtpuOp::BettiModP {
            facets: vec![facet.clone()],
            p: 2,
        },
        AtpuOp::Persistence {
            filtration: vec![facet.clone()],
        },
    ] {
        match outcome(op, &MustNotBeCalled, &b) {
            AtpuOutcome::Stopped(e) => assert_eq!(e, expected),
            other => panic!("expected facet_vertices stop, got {other:?}"),
        }
    }
    // At the limit the length passes and the duplicates are then refused as malformed.
    let at_limit = vec![1u32; omega_atpu::complex::MAX_FACET_VERTICES];
    assert!(matches!(
        omega_atpu::complex::normalise_simplex(&at_limit),
        Err(AtpuError::Refused(RefusalReason::MalformedSimplex { .. }))
    ));
}

#[test]
fn facet_list_longer_than_the_cell_budget_is_refused_before_it_is_read() {
    let facets = vec![vec![0u32]; 11];
    assert!(matches!(
        omega_atpu::SimplicialComplex::from_facets(&facets, 10),
        Err(AtpuError::BudgetExhausted { ref resource, required: 11, .. }) if resource == "cells"
    ));
}
