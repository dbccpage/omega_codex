//! Lean replay for the batch-01 modules. Runs only when `OMEGA_TEST_LEAN_MUTATIONS=1`.
//! The check is `check_primitive_difference --verify-receipt`, which reprints each
//! theorem's axioms and compares them with the stored receipt.
use std::path::PathBuf;
use std::process::Command;

const MODULES: &[(&str, &str)] = &[
    (
        "WitnessedDifference.LggrRecovery.Batch01.Histories",
        "dag/derivations/integration/lggr_recovery_batch_01/histories/execution/evidence/lean_receipt.json",
    ),
    (
        "WitnessedDifference.LggrRecovery.Batch01.Cochains",
        "dag/derivations/integration/lggr_recovery_batch_01/cochains/execution/evidence/lean_receipt.json",
    ),
    (
        "WitnessedDifference.LggrRecovery.Batch01.FiniteStructures",
        "dag/derivations/integration/lggr_recovery_batch_01/finite_structures/execution/evidence/lean_receipt.json",
    ),
    (
        "WitnessedDifference.LggrRecovery.Batch01.Reports",
        "dag/derivations/integration/lggr_recovery_batch_01/reports/execution/evidence/lean_receipt.json",
    ),
    (
        "WitnessedDifference.LggrRecovery.Batch01.Contextual",
        "dag/derivations/integration/lggr_recovery_batch_01/contextual/execution/evidence/lean_receipt.json",
    ),
    (
        "WitnessedDifference.LggrRecovery.Batch01.CompletionFinite",
        "dag/derivations/integration/lggr_recovery_batch_01/completion_finite/execution/evidence/lean_receipt.json",
    ),
    (
        "WitnessedDifference.LggrRecovery.Batch01.Holonomy",
        "dag/derivations/integration/lggr_recovery_batch_01/holonomy/execution/evidence/lean_receipt.json",
    ),
    (
        "WitnessedDifference.LggrRecovery.Batch01.HostRule",
        "dag/derivations/integration/lggr_recovery_batch_01/host_rule/execution/evidence/lean_receipt.json",
    ),
];

fn lean_enabled() -> bool {
    std::env::var("OMEGA_TEST_LEAN_MUTATIONS").ok().as_deref() == Some("1")
}

fn checker_bin(root: &std::path::Path) -> PathBuf {
    let mut bin = root.join("code/rust/target/debug/check_primitive_difference");
    if cfg!(windows) {
        bin.set_extension("exe");
    }
    bin
}

#[test]
fn batch01_receipts_match_axiom_census() {
    if !lean_enabled() {
        return;
    }
    let root = codex_check_common::repo_root();
    let bin = checker_bin(&root);
    assert!(bin.is_file(), "missing checker at {}", bin.display());
    for (module, receipt) in MODULES {
        let output = Command::new(&bin)
            .current_dir(&root)
            .env("OMEGA_CODEX_ROOT", &root)
            .args(["--module", module, "--verify-receipt", receipt])
            .output()
            .expect("checker");
        assert!(
            output.status.success(),
            "verify {module} failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let src_name = module.rsplit('.').next().unwrap();
        let src = std::fs::read_to_string(
            root.join("lean4/WitnessedDifference/LggrRecovery/Batch01")
                .join(format!("{src_name}.lean")),
        )
        .unwrap();
        assert!(!src.contains("sorry"), "{src_name} contains sorry");
        assert!(!src.contains("sorryAx"), "{src_name} contains sorryAx");
        assert!(
            !src.contains("Classical.choice"),
            "{src_name} names Classical.choice"
        );
    }
}
