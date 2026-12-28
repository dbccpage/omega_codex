//! Execute one ATPU op and print the `{"op": .., "run": ..}` pair that
//! `atpu_verify` replays.
//!
//!   atpu_run OP.json [--backend cpu|cuda] [--device ORDINAL]
//!            [--max-dense-entries E] [--max-cells C] [--max-rational-bits B]
//!
//! Exit status: 0 when the outcome is Certified or Unresolved (evidence was
//! checked), 1 for a stop, 2 for bad input.

use omega_atpu::modp::{CpuEngine, RankEngine};
use omega_atpu::vm::DEFAULT_RATIONAL_BITS;
use omega_atpu::{execute, AtpuBudget, AtpuOp, AtpuOutcome};

fn arg<T: std::str::FromStr>(args: &[String], name: &str, default: T) -> Result<T, String> {
    match args.iter().position(|a| a == name) {
        None => Ok(default),
        Some(i) => args
            .get(i + 1)
            .ok_or(format!("{name} needs a value"))?
            .parse()
            .map_err(|_| format!("{name}: not a valid value")),
    }
}

fn fail(msg: &str) -> ! {
    eprintln!("{msg}");
    std::process::exit(2);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let Some(path) = args.get(1).filter(|a| !a.starts_with("--")) else {
        fail("usage: atpu_run OP.json [--backend cpu|cuda] [--device N] [budget flags]");
    };
    let defaults = AtpuBudget::default();
    let parsed = (|| -> Result<_, String> {
        Ok((
            arg(&args, "--backend", "cpu".to_string())?,
            arg(&args, "--device", 0usize)?,
            AtpuBudget {
                max_cells: arg(&args, "--max-cells", defaults.max_cells)?,
                max_dense_entries: arg(&args, "--max-dense-entries", defaults.max_dense_entries)?,
                max_rational_bits: arg(&args, "--max-rational-bits", DEFAULT_RATIONAL_BITS)?,
                max_evidence_entries: arg(
                    &args,
                    "--max-evidence-entries",
                    defaults.max_evidence_entries,
                )?,
            },
        ))
    })();
    let (backend, device, budget) = parsed.unwrap_or_else(|e| fail(&e));
    let engine: Box<dyn RankEngine> = match backend.as_str() {
        "cpu" => Box::new(CpuEngine),
        #[cfg(feature = "cuda")]
        "cuda" => match omega_atpu::cuda::CudaEngine::new(device) {
            Ok(e) => Box::new(e),
            Err(e) => fail(&format!("cuda backend unavailable: {e}")),
        },
        other => {
            let _ = device;
            fail(&format!(
                "unknown or not-compiled backend: {other} (build with --features cuda for cuda)"
            ))
        }
    };
    let bytes = std::fs::read(path).unwrap_or_else(|e| fail(&format!("{path}: {e}")));
    let op: AtpuOp =
        serde_json::from_slice(&bytes).unwrap_or_else(|e| fail(&format!("{path}: {e}")));
    let run = execute(&op, engine.as_ref(), &budget)
        .unwrap_or_else(|e| fail(&format!("receipt serialisation failed: {e}")));
    let stopped = matches!(run.outcome, AtpuOutcome::Stopped(_));
    let pair = serde_json::json!({ "op": op, "run": run });
    println!("{pair}");
    std::process::exit(if stopped { 1 } else { 0 });
}
