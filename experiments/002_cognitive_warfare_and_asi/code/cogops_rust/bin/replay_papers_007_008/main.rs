//! Recompile the supplied Lean modules and regenerate both finite census receipts.

mod censuses;
mod lean_replay;

use serde_json::{json, Value};
use std::{collections::BTreeMap, env, error::Error, fs, path::Path, process::ExitCode};

const PAPER_SEVEN: &str = "dag/derivations/cw_migration/source/atlas/archive/007_mathematics_without_a_human_container";
const PAPER_EIGHT: &str = "dag/derivations/cw_migration/source/atlas/archive/008_carrier_relative_first_contact";

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn replay_censuses(paper: &Path) -> Result<BTreeMap<&'static str, &'static str>> {
    let replays = [
        (
            "obs_factor.py",
            "obs_factor_output.json",
            censuses::observation_factors()?,
        ),
        (
            "architectures.py",
            "architectures_output.json",
            censuses::architectures(),
        ),
    ];
    let mut result = BTreeMap::new();
    for (source, receipt, reproduced) in replays {
        // Prevent path traversal attacks by rejecting paths containing '..'.
        let receipt_path = Path::new(receipt);
        if receipt_path.components().any(|c| c == std::path::Component::ParentDir) {
            return Err(format!("Invalid input: {}", receipt_path.display()).into());
        }
        let expected: Value =
            serde_json::from_slice(&fs::read(paper.join("receipts").join(receipt_path))?)?;
        if reproduced != expected {
            return Err(format!("{receipt} does not match the Rust replay of {source}").into());
        }
        result.insert(source, "receipt reproduced");
    }
    Ok(result)
}

fn run() -> Result<()> {
    let default_lean = env::var_os("PAPER_LEAN").unwrap_or_else(|| "lean".into());
    let lean: Vec<_> = default_lean
        .to_str()
        .ok_or("PAPER_LEAN must be valid UTF-8")?
        .split_whitespace()
        .collect();
    if lean.is_empty() {
        return Err("PAPER_LEAN must name a Lean executable".into());
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()?;
    let seven = root.join(PAPER_SEVEN);
    let eight = root.join(PAPER_EIGHT);
    let modules = lean_replay::compile(&lean, &seven, &eight)?;
    let censuses = replay_censuses(&seven)?;
    // Retain the receipt schema's key for the published Python reference scripts.
    let report = json!({"lean": lean, "modules": modules, "python": censuses});
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_censuses_reproduce_both_sealed_receipts() {
        let paper = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../..")
            .join(PAPER_SEVEN);
        assert_eq!(replay_censuses(&paper).unwrap().len(), 2);
    }
}
