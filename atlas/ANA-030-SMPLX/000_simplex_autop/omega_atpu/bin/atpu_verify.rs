//! Replay-verify a saved ATPU `(op, run)` pair without any proposing engine.
//!
//!   atpu_verify PAIR.json [--max-input-bytes N] [--max-dense-entries E]
//!               [--max-cells C] [--max-rational-bits B] [--max-evidence-entries V]
//!
//! `PAIR.json` is `{"op": <AtpuOp>, "run": <AtpuRun>}`. Prints one JSON line:
//! `{"verified": "<Verification>"}` or `{"error": <VerifyError>}`.
//!
//! Exit status:
//!
//! | code | meaning |
//! |---|---|
//! | 0 | `AnswerCertified`: the answer is proved |
//! | 4 | `ResidualChecked`: consistent, but no answer (bounds proved only) |
//! | 5 | `NoAcceptedEvidence`: a consistent stop, nothing proved |
//! | 1 | rejected: the pair is not evidence for its receipt |
//! | 3 | the verifier's own budget was exhausted |
//! | 2 | bad input: usage, unreadable, over `--max-input-bytes`, or not a pair |
//!
//! So only an answer exits 0; a script that tests `$? -eq 0` cannot mistake a
//! consistent stop for a result.
//!
//! The file is size-checked before it is read and read through a bounded
//! reader, so at most `--max-input-bytes` (default 256 MiB) are ever held.
//! `serde_json` keeps its recursion limit (128), and the parsed pair is a
//! constant multiple of the input size, since every number it holds is
//! written out in the file. The verifier budgets then bound the work done
//! on that pair.

use omega_atpu::receipt::Verification;
use omega_atpu::vm::DEFAULT_RATIONAL_BITS;
use omega_atpu::{verify, AtpuBudget, AtpuOp, AtpuRun, VerifyError};
use serde::Deserialize;
use std::io::Read;

/// Default cap on the size of `PAIR.json`.
const DEFAULT_MAX_INPUT_BYTES: u64 = 256 * 1024 * 1024;

#[derive(Deserialize)]
struct Pair {
    op: AtpuOp,
    run: AtpuRun,
}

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

/// Read at most `cap` bytes; a longer file is refused, not truncated.
fn read_capped(path: &str, cap: u64) -> Result<Vec<u8>, String> {
    let file = std::fs::File::open(path).map_err(|e| format!("{path}: {e}"))?;
    let len = file.metadata().map_err(|e| format!("{path}: {e}"))?.len();
    if len > cap {
        return Err(format!(
            "{path}: {len} bytes exceeds --max-input-bytes {cap}"
        ));
    }
    let mut bytes = Vec::new();
    file.take(cap.saturating_add(1))
        .read_to_end(&mut bytes)
        .map_err(|e| format!("{path}: {e}"))?;
    // The file can grow between the size check and the read.
    if bytes.len() as u64 > cap {
        return Err(format!("{path}: exceeds --max-input-bytes {cap}"));
    }
    Ok(bytes)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let Some(path) = args.get(1).filter(|a| !a.starts_with("--")) else {
        fail("usage: atpu_verify PAIR.json [--max-input-bytes N] [--max-dense-entries E] [--max-cells C] [--max-rational-bits B] [--max-evidence-entries V]");
    };
    let defaults = AtpuBudget::default();
    let (cap, budget) = (|| -> Result<(u64, AtpuBudget), String> {
        Ok((
            arg(&args, "--max-input-bytes", DEFAULT_MAX_INPUT_BYTES)?,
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
    })()
    .unwrap_or_else(|e| fail(&e));
    let bytes = read_capped(path, cap).unwrap_or_else(|e| fail(&e));
    let pair: Pair =
        serde_json::from_slice(&bytes).unwrap_or_else(|e| fail(&format!("{path}: {e}")));
    drop(bytes);
    let (line, code) = match verify(&pair.op, &pair.run, &budget) {
        Ok(v) => {
            let code = match v {
                Verification::AnswerCertified => 0,
                Verification::ResidualChecked => 4,
                Verification::NoAcceptedEvidence => 5,
            };
            (serde_json::json!({ "verified": v }), code)
        }
        Err(e) => {
            let code = match e {
                VerifyError::BudgetExhausted { .. } => 3,
                VerifyError::Rejected(_) | VerifyError::Serialization { .. } => 1,
            };
            (serde_json::json!({ "error": e }), code)
        }
    };
    println!("{line}");
    std::process::exit(code);
}
