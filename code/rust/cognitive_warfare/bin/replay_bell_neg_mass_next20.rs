//! Replay twenty archived BellNegMass declarations with the pinned Lean toolchain.
//!
//! The archived source is read and elaborated unchanged; a scratch copy gains a
//! `#print axioms` trailer for the twenty declarations. The fresh receipt must
//! equal `dag/derivations/cw_migration/source/bell_neg_mass_next20/receipt.json`.
//! `--write-receipt` rewrites that file instead of comparing.
//!
//! The receipt's `source` and `command` fields record the archived identity of
//! the replay: the source path inside the archived Cognitive Warfare repository
//! (now under `atlas/papers/004_cognitive_warfare_and_limits_of_knowing/`) and the archived replay
//! (now under `atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/`) and the archived replay
//! command. They are compared as recorded.

use inquiry_boundary::archived_lean::{execute, repository_root, split_lines, Scratch, PROCESS_TIMEOUT};
use inquiry_boundary::py::py_eq;
use regex::Regex;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::{self, Write},
    process::ExitCode,
};

/// The source path relative to the archive root of either repository.
const PAPER_PATH: &str =
    "003_bell_positive_extensions_and_projection_residuals/docs/source_inputs/glm_2026_10_23/BellNegMass.lean";
const PAPER_ON_DISK: &str =
    "040_bell_positive_extensions_and_projection_residuals/docs/source_inputs/glm_2026_10_23/BellNegMass.lean";
const ARCHIVE: &str = "atlas/papers/004_cognitive_warfare_and_limits_of_knowing";
const ARCHIVE: &str = "atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS";
const RECORDED_ARCHIVE: &str = "atlas/archive";
const RECORDED_COMMAND: &str = "python dag/derivations/bell_neg_mass_next20/replay_next20.py";
const RECEIPT: &str = "dag/derivations/cw_migration/source/bell_neg_mass_next20/receipt.json";
const TOOLCHAIN: &str = "leanprover/lean4:v4.35.0";
const SOURCE_SHA256: &str = "aa6f88de1acbbb791d426e9e7e3a1e1182d447c23fdac25a251d5e6e94e4ea45";
const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
const DECLARATIONS: [&str; 20] = [
    "qsum_succ",
    "qsum_ext",
    "qsum_add",
    "qsum_one",
    "qsum_const",
    "qsum_mul_left",
    "qsum_mul_right",
    "qsum_le",
    "qsum_nonneg",
    "qsum_comm",
    "ite_as_mul",
    "mul_ite_swap",
    "ite_add_mul",
    "max_split",
    "K_pm1",
    "sumK_zero",
    "cntK_neg",
    "cardC",
    "matchK",
    "sumCoef_zero",
];

/// The receipt in the archived key order, two-space indented, newline-terminated.
fn render(source: &str, digest: &str, reports: &BTreeMap<&str, String>) -> String {
    let text = |value: &str| serde_json::to_string(value).expect("JSON string");
    let declarations: Vec<String> = DECLARATIONS
        .iter()
        .map(|name| {
            format!(
                "    {{\n      \"symbol\": {},\n      \"axiom_report\": {}\n    }}",
                text(name),
                text(&reports[name])
            )
        })
        .collect();
    format!(
        "{{\n  \"source\": {},\n  \"source_sha256\": {},\n  \"toolchain\": {},\n  \"command\": {},\n  \"declarations\": [\n{}\n  ]\n}}\n",
        text(source),
        text(digest),
        text(TOOLCHAIN),
        text(RECORDED_COMMAND),
        declarations.join(",\n")
    )
}

fn run(write_receipt: bool) -> Result<bool, String> {
    let root = repository_root()?;
    let source_path = root.join(ARCHIVE).join(PAPER_ON_DISK);
    let source = fs::read(&source_path).map_err(|error| format!("{}: {error}", source_path.display()))?;
    let digest = format!("{:x}", Sha256::digest(&source));
    if digest != SOURCE_SHA256 {
        eprintln!("source digest drift: {digest}");
        return Ok(false);
    }
    let trailer: String = DECLARATIONS.iter().map(|name| format!("#print axioms {name}\n")).collect();
    let scratch = Scratch::create("bell-neg-mass-replay-")?;
    let replay_path = scratch.path.join("BellNegMassReplay.lean");
    let mut replay = source;
    replay.push(b'\n');
    replay.extend_from_slice(trailer.as_bytes());
    fs::write(&replay_path, replay).map_err(|error| error.to_string())?;
    let argv = vec!["lean".to_owned(), format!("+{TOOLCHAIN}"), replay_path.display().to_string()];
    let completed = execute(&argv, &root, &scratch.path, PROCESS_TIMEOUT)?;
    io::stdout().write_all(completed.stdout.as_bytes()).map_err(|error| error.to_string())?;
    io::stderr().write_all(completed.stderr.as_bytes()).map_err(|error| error.to_string())?;

    let pattern = Regex::new(r"^'(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])$")
        .expect("axiom report pattern");
    let mut reports: BTreeMap<&str, String> = BTreeMap::new();
    for line in split_lines(&completed.stdout) {
        let Some(found) = pattern.captures(line) else {
            continue;
        };
        let Some(&name) = DECLARATIONS.iter().find(|name| **name == &found[1]) else {
            continue;
        };
        let axioms: BTreeSet<&str> = found
            .get(2)
            .map(|list| list.as_str().split(',').map(str::trim).collect())
            .unwrap_or_default();
        if reports.contains_key(name) || !axioms.iter().all(|axiom| ALLOWED_AXIOMS.contains(axiom)) {
            eprintln!("invalid axiom report for {name}: {line}");
            return Ok(false);
        }
        reports.insert(name, line.to_owned());
    }
    let missing: Vec<_> = DECLARATIONS.iter().filter(|name| !reports.contains_key(**name)).collect();
    if !completed.status.success() || !missing.is_empty() {
        eprintln!(
            "replay failed: exit {}, missing {missing:?}",
            completed.status.code().map_or_else(|| "signal".to_owned(), |code| code.to_string())
        );
        return Ok(false);
    }

    let recorded_source = format!("{RECORDED_ARCHIVE}/{PAPER_PATH}");
    let rendered = render(&recorded_source, &digest, &reports);
    let receipt_path = root.join(RECEIPT);
    if write_receipt {
        fs::write(&receipt_path, rendered).map_err(|error| error.to_string())?;
        return Ok(true);
    }
    let fresh: Value = serde_json::from_str(&rendered).map_err(|error| error.to_string())?;
    let committed: Value = serde_json::from_str(
        &fs::read_to_string(&receipt_path).map_err(|error| format!("{}: {error}", receipt_path.display()))?,
    )
    .map_err(|error| error.to_string())?;
    if !py_eq(&fresh, &committed) {
        eprintln!("fresh replay differs from the checked-in receipt");
        return Ok(false);
    }
    Ok(true)
}

fn main() -> ExitCode {
    let arguments: Vec<String> = env::args().skip(1).collect();
    let write_receipt = match arguments.as_slice() {
        [] => false,
        [flag] if flag == "--write-receipt" => true,
        _ => {
            eprintln!("usage: replay_bell_neg_mass_next20 [--write-receipt]");
            return ExitCode::from(2);
        }
    };
    match run(write_receipt) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `--write-receipt` must reproduce the committed bytes from the same reports.
    #[test]
    fn rendering_reproduces_the_committed_receipt_bytes() {
        let root = repository_root().unwrap();
        let text = fs::read_to_string(root.join(RECEIPT)).unwrap();
        let committed: Value = serde_json::from_str(&text).unwrap();
        let reports: BTreeMap<&str, String> = committed["declarations"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| {
                let symbol = row["symbol"].as_str().unwrap();
                let name = DECLARATIONS.iter().find(|name| **name == symbol).unwrap();
                (*name, row["axiom_report"].as_str().unwrap().to_owned())
            })
            .collect();
        let source = format!("{RECORDED_ARCHIVE}/{PAPER_PATH}");
        assert_eq!(render(&source, SOURCE_SHA256, &reports), text);
    }
}
