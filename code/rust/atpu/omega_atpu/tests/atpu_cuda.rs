//! CUDA proposer vs CPU reference. Needs a CUDA device and driver, so these are
//! `#[ignore]`d by default and run explicitly on a GPU host:
//!
//!   cargo test -p omega_atpu --features cuda --test atpu_cuda -- --ignored
//!
//! Every device certificate is checked by the host checker, and the certified
//! ranks and pivot columns must equal the CPU engine's (RREF is unique, so the
//! pivot columns are too).

use omega_atpu::cuda::CudaEngine;
use omega_atpu::fixtures::{klein_4x4, random_flag_facets, rp2_six_vertex, sphere_s2, torus_3x3};
use omega_atpu::modp::{check_rank_certificate_for, CpuEngine, RankEngine};
use omega_atpu::receipt::Verification;
use omega_atpu::{execute, AtpuBudget, AtpuOp, AtpuOutcome, AtpuResult, SimplicialComplex};

const PRIMES: [u32; 3] = [2, 3, 2_147_483_647];

fn agree_on(engine: &CudaEngine, facets: &[Vec<u32>], label: &str) {
    let cx = SimplicialComplex::from_facets(facets, 5_000_000).unwrap();
    let budget = AtpuBudget {
        max_cells: 5_000_000,
        max_dense_entries: 4_000_000_000,
        ..AtpuBudget::default()
    };
    for k in 1..cx.counts().len() {
        let d = cx.boundary(k).unwrap();
        for p in PRIMES {
            let gpu = engine.rank_certificate(&d, p, &budget).unwrap();
            let gpu_rank = check_rank_certificate_for(&d, p, &gpu).unwrap_or_else(|e| {
                panic!("{label} d_{k} mod {p}: device certificate rejected: {e}")
            });
            let cpu = CpuEngine.rank_certificate(&d, p, &budget).unwrap();
            assert_eq!(gpu_rank, cpu.rank, "{label} d_{k} mod {p}");
            assert_eq!(gpu.pivot_cols, cpu.pivot_cols, "{label} d_{k} mod {p}");
        }
    }
}

#[test]
#[ignore = "needs a CUDA device"]
fn cuda_agrees_with_cpu_on_fixtures() {
    let engine = CudaEngine::new(0).expect("CUDA device 0");
    for (label, facets) in [
        ("S2", sphere_s2()),
        ("T2", torus_3x3()),
        ("K", klein_4x4()),
        ("RP2", rp2_six_vertex()),
    ] {
        agree_on(&engine, &facets, label);
    }
}

#[test]
#[ignore = "needs a CUDA device"]
fn cuda_agrees_with_cpu_on_random_flag_complexes() {
    let engine = CudaEngine::new(0).expect("CUDA device 0");
    for seed in 1..=4u64 {
        agree_on(
            &engine,
            &random_flag_facets(40, 300, seed, 2),
            &format!("flag(40,300,{seed})"),
        );
    }
}

#[test]
#[ignore = "needs a CUDA device"]
fn cuda_betti_through_the_vm_is_host_checked() {
    let engine = CudaEngine::new(0).expect("CUDA device 0");
    let run = execute(
        &AtpuOp::BettiQ {
            facets: rp2_six_vertex(),
            primes: PRIMES.to_vec(),
        },
        &engine,
        &AtpuBudget::default(),
    )
    .unwrap();
    assert!(run.receipt.engine.starts_with("cuda:"));
    assert_eq!(run.receipt.verification, Verification::AnswerCertified);
    match run.outcome {
        AtpuOutcome::Certified(AtpuResult::BettiQ { betti, torsion, .. }) => {
            assert_eq!(betti, vec![1, 0, 0]);
            assert_eq!(torsion.len(), 1);
        }
        other => panic!("expected certified Betti numbers, got {other:?}"),
    }
}
