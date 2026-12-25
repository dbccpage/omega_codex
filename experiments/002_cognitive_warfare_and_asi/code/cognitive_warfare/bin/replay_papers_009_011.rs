//! Replay the Lean modules, finite suites and blind experiment of Papers 009-011.
//!
//! Read-only. Exits non-zero on any failure and prints one JSON object.
//!
//! 1. `WarrantAndDeception.lean` (009), `SituatedInquiry.lean` (010) and
//!    `InstitutionalCorrection.lean` (011) compile to scratch `.olean` files.
//! 2. No `sorryAx` is reported and no `sorry`, `admit` or `native_decide`
//!    survives comment stripping; `Classical.choice` appears only in the two
//!    non-constructive step-trap theorems of `SituatedInquiry`.
//! 3. Fresh `#print axioms` output reproduces the committed `*_axioms.txt`
//!    receipts verbatim and reports 22, 14 and 9 theorems.
//! 4. The four finite suites regenerate their committed JSON receipts.

use inquiry_boundary::archived_lean::{
    axioms_single_line, has_forbidden_keyword, lean_command, repository_root, run_checked,
    strip_lean_comments, Scratch,
};
use inquiry_boundary::{
    blind_source, epistemic_witnesses, institution::{ProofChecker, PROOF_SOURCE}, institutional_correction,
    py::py_eq, situated_inquiry,
};
use serde_json::{json, Map, Value};
use std::{fs, path::Path, process::ExitCode};

const ARCHIVE: &str = "atlas/papers/004_cognitive_warfare_and_limits_of_knowing";
const ARCHIVE: &str = "atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS";
const P9: &str = "100_compressed_assertions_and_epistemic_integrity";
const P10: &str = "110_situated_inquiry_coupling_feedback_and_retained_distinctions";
const P11: &str = "120_institutions_shared_warrant_and_suppression_of_correction";
const CLASSICAL_OK: [&str; 2] = [
    "SituatedInquiry.proxy_positive_while_objective_declines",
    "SituatedInquiry.persistent_proxy_loop_after_steps",
];
const LEAN_JOBS: [(&str, &str, &str, &str, usize); 3] = [
    ("WarrantAndDeception", P9, "lean/WarrantAndDeception.lean", "receipts/warrant_and_deception_axioms.txt", 22),
    ("SituatedInquiry", P10, "lean/SituatedInquiry.lean", "receipts/situated_inquiry_axioms.txt", 14),
    ("InstitutionalCorrection", P11, "lean/InstitutionalCorrection.lean", "receipts/institutional_correction_axioms.txt", 9),
];

type Result<T> = std::result::Result<T, String>;

fn contained(root: &Path, path: &Path) -> Result<std::path::PathBuf> {
    let resolved = path.canonicalize().map_err(|error| format!("{}: {error}", path.display()))?;
    if !resolved.starts_with(root) {
        return Err(format!("path resolves outside {}: {}", root.display(), path.display()));
    }
    Ok(resolved)
}

fn read(root: &Path, path: &Path) -> Result<String> {
    fs::read_to_string(contained(root, path)?).map_err(|error| format!("{}: {error}", path.display()))
}

fn replay_module(lean: &[String], build: &Path, archive: &Path, job: (&str, &str, &str, &str, usize)) -> Result<Value> {
    let (module, paper, source, receipt, expected) = job;
    let package = contained(archive, &archive.join(paper))?;
    let source_path = contained(&package, &package.join(source))?;
    let mut argv = lean.to_vec();
    argv.extend([
        "-o".to_owned(),
        build.join(format!("{module}.olean")).display().to_string(),
        source_path.display().to_string(),
    ]);
    let text = run_checked(&argv, &package, build)?;
    let axioms = axioms_single_line(&text);
    let code = strip_lean_comments(&read(&package, &source_path)?);
    if text.contains("sorryAx") || has_forbidden_keyword(&code) {
        return Err(format!("{module}: forbidden keyword or sorryAx present"));
    }
    let unexpected: Vec<_> = axioms
        .iter()
        .filter(|(name, dependencies)| {
            dependencies.iter().any(|axiom| axiom == "Classical.choice") && !CLASSICAL_OK.contains(&name.as_str())
        })
        .map(|(name, _)| name.clone())
        .collect();
    if !unexpected.is_empty() {
        return Err(format!("{module}: unexpected Classical.choice in {unexpected:?}"));
    }
    if axioms.len() != expected {
        return Err(format!(
            "{module}: expected {expected} axiom-checked theorems, got {}",
            axioms.len()
        ));
    }
    if text.trim() != read(&package, &package.join(receipt))?.trim() {
        return Err(format!("{module}: fresh Lean axiom output differs from {receipt}"));
    }
    Ok(json!({"theorems_reported": axioms.len(), "axioms": axioms}))
}

fn institutional_checker(root: &Path) -> Result<ProofChecker> {
    contained(root, &root.join(PROOF_SOURCE))?;
    Ok(ProofChecker::new(root))
}

/// The four suites and the committed receipts they must reproduce.
fn suites(root: &Path) -> Result<Vec<(&'static str, Value, String)>> {
    let archive = root.join(ARCHIVE);
    let mut checker = institutional_checker(root)?;
    Ok(vec![
        (
            "epistemic_witnesses.py",
            epistemic_witnesses::run_all_witnesses()?,
            format!("{P9}/receipts/epistemic_witnesses.json"),
        ),
        (
            "blind_source_experiment.py",
            blind_source::run_experiment()?,
            format!("{P9}/receipts/blind_source_experiment.json"),
        ),
        (
            "situated_inquiry_check.py",
            situated_inquiry::run_situated_inquiry_suite()?,
            format!("{P10}/receipts/situated_inquiry_receipt.json"),
        ),
        (
            "institutional_correction_check.py",
            institutional_correction::run_institutional_correction_suite(&mut checker)?,
            format!("{P11}/receipts/institutional_correction_receipt.json"),
        ),
    ]
    .into_iter()
    .map(|(name, fresh, receipt)| (name, fresh, archive.join(receipt).display().to_string()))
    .collect())
}

/// Compare each fresh suite with its committed receipt.
fn replay_suites(root: &Path) -> Result<Map<String, Value>> {
    let mut reproduced = Map::new();
    for (script, fresh, receipt) in suites(root)? {
        let committed: Value = serde_json::from_str(&read(root, Path::new(&receipt))?)
            .map_err(|error| format!("{receipt}: {error}"))?;
        if !py_eq(&fresh, &committed) {
            let name = Path::new(&receipt).file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned());
            return Err(format!("{name} does not match a fresh run of {script}"));
        }
        reproduced.insert(script.to_owned(), json!(Path::new(&receipt).file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned())));
    }
    Ok(reproduced)
}

fn run() -> Result<Value> {
    let root = repository_root()?.canonicalize().map_err(|error| error.to_string())?;
    let lean = lean_command()?;
    let archive = contained(&root, &root.join(ARCHIVE))?;
    let build = Scratch::create("papers_009_011_lean_")?;
    let mut modules = Map::new();
    for job in LEAN_JOBS {
        modules.insert(job.0.to_owned(), replay_module(&lean, &build.path, &archive, job)?);
    }
    // `receipts_reproduced` maps each archived suite to the committed receipt its
    // native port regenerated exactly; any mismatch has already returned an error.
    Ok(json!({"lean": lean, "modules": modules, "receipts_reproduced": replay_suites(&root)?}))
}

fn main() -> ExitCode {
    match run() {
        Ok(report) => {
            println!("{}", serde_json::to_string_pretty(&report).expect("JSON report"));
            ExitCode::SUCCESS
        }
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
    fn registered_institution_source_is_inside_repository() {
        assert!(institutional_checker(&repository_root().unwrap()).is_ok());
    }

    #[cfg(unix)]
    #[test]
    fn institutional_checker_requires_a_contained_source() {
        let scratch = Scratch::create("replay_institution_scope_").unwrap();
        let root = scratch.path.join("repository");
        let source = root.join(PROOF_SOURCE);
        fs::create_dir_all(source.parent().unwrap()).unwrap();
        let other = scratch.path.join("sample.lean");
        fs::write(&other, "-- fixture").unwrap();
        std::os::unix::fs::symlink(other, source).unwrap();
        assert!(matches!(institutional_checker(&root), Err(reason) if reason.contains("outside")));
    }
}
