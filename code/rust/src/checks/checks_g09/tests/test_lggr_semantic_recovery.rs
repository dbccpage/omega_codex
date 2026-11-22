//! Compile exact source-to-canonical proof applications; never substitute text presence for Lean.
use codex_check_common::recorded_path;
use codex_check_common::{repo_root, sha256_hex};
use std::{fs, process::{Command, Output}, time::{SystemTime, UNIX_EPOCH}};
const PROOF: &str = "lean4/DerivationSources/09_information/lggr_semantic_recovery/BooleanRecovery.lean";
fn checked(output: Output, stage: &str) -> String {
    assert!(output.status.success(), "{stage}: {}\n{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stdout).unwrap().replace("\r\n", "\n")
}
#[test]
fn boolean_claims_are_recovered_by_actual_lean_and_independent_rust() {
    let root = repo_root();
    let manifest: serde_json::Value = serde_json::from_slice(&fs::read(root.join("dag/derivations/09_information/lggr_semantic_recovery/recovery.json")).unwrap()).unwrap();
    for (p, expected) in manifest["inputs_sha256_lf"].as_object().unwrap() {
        let text = fs::read_to_string(recorded_path(&root, p)).unwrap().replace("\r\n", "\n");
        assert_eq!(sha256_hex(text.as_bytes()), expected.as_str().unwrap(), "changed checked input: {p}");
    }
    let custody = &manifest["source_custody"];
    assert_eq!(sha256_hex(&fs::read(recorded_path(&root, custody["destination"].as_str().unwrap())).unwrap()), custody["sha256"].as_str().unwrap(), "published source changed");

    checked(Command::new("lake").args(["build", "WitnessedDifference.EvaluatorGluingDefect", "WitnessedDifference.LggrIFiveTraceSource"]).current_dir(&root).output().expect("lake required"), "existing modules");
    let output = checked(Command::new("lake").args(["env", "lean", PROOF]).current_dir(&root).output().expect("Lean required"), "source recovery");
    let mut expected = Vec::new();
    for a in [false, true] { for b in [false, true] { for g in [false, true] {
        // Independent signed lookup from the four (local,global) cells.
        let delta = match (a && b, g) { (true,false) => -1, (false,true) => 1, _ => 0 };
        expected.push(format!("ROW {a} {b} {g} {delta} {delta}"));
    }}}
    let rows: Vec<_> = output.lines().filter(|l| l.starts_with("ROW ")).collect();
    assert_eq!(rows, expected);
    for name in ["source_delta_eq_omega", "recover_B1", "recover_D1", "local_passes_do_not_force_global"] {
        assert!(output.contains(&format!("'LggrSemanticRecovery.{name}' does not depend on any axioms")), "axiom audit missing: {name}\n{output}");
    }
    println!("{output}");
    let original = fs::read_to_string(root.join(PROOF)).unwrap();
    let dir = root.join(".lake/lggr_semantic_recovery").join(format!("{}-{}", std::process::id(), SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()));
    fs::create_dir_all(&dir).unwrap();
    for (label, before, after) in [
        ("swapped_global", "PaperAE004.deltaEval a b g = delta ⟨a, b, g⟩", "PaperAE004.deltaEval a b g = delta ⟨g, b, a⟩"),
        ("wrong_witness", "theorem recover_B1 : PaperAE004.deltaEval true true false = -1", "theorem recover_B1 : PaperAE004.deltaEval true true false = 1"),
        ("incomplete_range", "PaperAE004.deltaEval a b g = 1 := by", "PaperAE004.deltaEval a b g = 2 := by"),
    ] {
        assert_eq!(original.matches(before).count(), 1);
        let mutant = dir.join(format!("{label}.lean"));
        fs::write(&mutant, original.replacen(before, after, 1)).unwrap();
        let result = Command::new("lake").args(["env", "lean"]).arg(&mutant).current_dir(&root).output().expect("Lean required for negative control");
        let diagnostics = String::from_utf8_lossy(&result.stdout);
        assert!(!result.status.success() && diagnostics.contains("error:"), "false control did not fail in Lean: {label}");
        assert!(!diagnostics.contains("unknown module") && !diagnostics.contains("unknown identifier"), "infrastructure failure is not a rejected theorem: {label}");
        fs::write(dir.join(format!("{label}.stdout.txt")), &result.stdout).unwrap();
        fs::write(dir.join(format!("{label}.stderr.txt")), &result.stderr).unwrap();
        println!("REJECTED {label}");
    }
    println!("PASS: source recovery; 8 exact rows; 4 axiom-free declarations; 3 rejected false controls");
}
