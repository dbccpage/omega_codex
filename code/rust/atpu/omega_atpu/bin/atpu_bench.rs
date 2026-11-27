//! ATPU bench: propose mod-p rank certificates for the boundary maps of a
//! deterministic random flag complex, check each on the host, and print one JSON
//! record with timings. Timings are measurements (integer nanoseconds), not results.
//!
//! Usage:
//!   atpu_bench [--backend cpu|cuda] [--vertices N] [--permille P] [--seed S]
//!              [--prime p] [--max-dim D] [--device ORDINAL]
//!              [--max-dense-entries E] [--max-cells C] [--max-rational-bits B]
//!
//! Fixture generation and every boundary are admitted against the budget before
//! they allocate; a degree that does not fit is recorded as `BudgetExhausted`.
//!
//! Exit status: 0 when every certificate passed the host check, 1 otherwise, 2 on bad arguments.

use omega_atpu::fixtures::random_flag_facets_bounded;
use omega_atpu::modp::{check_rank_certificate_for, CpuEngine, RankEngine};
use omega_atpu::receipt::sha256_json;
use omega_atpu::vm::boundary_admitted;
use omega_atpu::{AtpuBudget, SimplicialComplex};
use serde::Serialize;
use std::time::Instant;

#[derive(Serialize)]
struct BoundaryRecord {
    k: usize,
    rows: usize,
    cols: usize,
    rank: Option<usize>,
    engine_ns: u128,
    check_ns: u128,
    certificate_sha256: Option<String>,
    stop: Option<String>,
}

#[derive(Serialize)]
struct BenchRecord {
    schema: &'static str,
    engine: String,
    vertices: u32,
    permille: u32,
    seed: u64,
    prime: u32,
    max_dim: usize,
    counts: Vec<usize>,
    boundaries: Vec<BoundaryRecord>,
    all_checked: bool,
}

fn arg<T: std::str::FromStr>(args: &[String], name: &str, default: T) -> Result<T, String> {
    match args.iter().position(|a| a == name) {
        None => Ok(default),
        Some(i) => args
            .get(i + 1)
            .ok_or(format!("{name} needs a value"))?
            .parse()
            .map_err(|_| format!("bad value for {name}")),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let parsed = (|| -> Result<_, String> {
        Ok((
            arg(&args, "--backend", "cpu".to_string())?,
            arg(&args, "--vertices", 60u32)?,
            arg(&args, "--permille", 300u32)?,
            arg(&args, "--seed", 1u64)?,
            arg(&args, "--prime", 2_147_483_647u32)?,
            arg(&args, "--max-dim", 2usize)?,
            arg(&args, "--device", 0usize)?,
            arg(&args, "--max-dense-entries", 4_000_000_000u64)?,
            arg(&args, "--max-cells", 5_000_000usize)?,
            arg(
                &args,
                "--max-rational-bits",
                omega_atpu::vm::DEFAULT_RATIONAL_BITS,
            )?,
        ))
    })();
    let (
        backend,
        n,
        permille,
        seed,
        p,
        max_dim,
        device,
        max_dense_entries,
        max_cells,
        max_rational_bits,
    ) = match parsed {
        Ok(v) => v,
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(2);
        }
    };
    let engine: Box<dyn RankEngine> = match backend.as_str() {
        "cpu" => Box::new(CpuEngine),
        #[cfg(feature = "cuda")]
        "cuda" => match omega_atpu::cuda::CudaEngine::new(device) {
            Ok(e) => Box::new(e),
            Err(e) => {
                eprintln!("cuda backend unavailable: {e}");
                std::process::exit(2);
            }
        },
        other => {
            let _ = device;
            eprintln!(
                "unknown or not-compiled backend: {other} (build with --features cuda for cuda)"
            );
            std::process::exit(2);
        }
    };
    let budget = AtpuBudget {
        max_cells,
        max_dense_entries,
        max_rational_bits,
        max_evidence_entries: omega_atpu::vm::DEFAULT_EVIDENCE_ENTRIES,
    };
    let facets = match random_flag_facets_bounded(n, permille, seed, max_dim, &budget) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("fixture refused: {e}");
            std::process::exit(1);
        }
    };
    let cx = match SimplicialComplex::from_facets(&facets, budget.max_cells) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("complex refused: {e}");
            std::process::exit(1);
        }
    };
    let mut boundaries = Vec::new();
    let mut all_checked = true;
    for k in 1..cx.counts().len() {
        if let Err(e) = boundary_admitted(&cx, k, &budget) {
            let (rows, cols) = cx.boundary_shape(k);
            all_checked = false;
            boundaries.push(BoundaryRecord {
                k,
                rows,
                cols,
                rank: None,
                engine_ns: 0,
                check_ns: 0,
                certificate_sha256: None,
                stop: Some(e.to_string()),
            });
            continue;
        }
        let d = match cx.boundary(k) {
            Ok(d) => d,
            Err(e) => {
                eprintln!("boundary refused: {e:?}");
                std::process::exit(1);
            }
        };
        let t0 = Instant::now();
        let proposed = engine.rank_certificate(&d, p, &budget);
        let engine_ns = t0.elapsed().as_nanos();
        let mut rec = BoundaryRecord {
            k,
            rows: d.rows,
            cols: d.cols,
            rank: None,
            engine_ns,
            check_ns: 0,
            certificate_sha256: None,
            stop: None,
        };
        match proposed {
            Ok(cert) => {
                let t1 = Instant::now();
                let checked = check_rank_certificate_for(&d, p, &cert);
                rec.check_ns = t1.elapsed().as_nanos();
                match checked {
                    Ok(rank) => {
                        rec.rank = Some(rank);
                        rec.certificate_sha256 = sha256_json(&cert).ok();
                    }
                    Err(e) => {
                        all_checked = false;
                        rec.stop = Some(e.to_string());
                    }
                }
            }
            Err(e) => {
                all_checked = false;
                rec.stop = Some(e.to_string());
            }
        }
        boundaries.push(rec);
    }
    let record = BenchRecord {
        schema: "omega_atpu.bench.v0",
        engine: engine.name(),
        vertices: n,
        permille,
        seed,
        prime: p,
        max_dim,
        counts: cx.counts(),
        boundaries,
        all_checked,
    };
    match serde_json::to_string_pretty(&record) {
        Ok(s) => println!("{s}"),
        Err(e) => {
            eprintln!("serialisation failed: {e}");
            std::process::exit(1);
        }
    }
    std::process::exit(if all_checked { 0 } else { 1 });
}
