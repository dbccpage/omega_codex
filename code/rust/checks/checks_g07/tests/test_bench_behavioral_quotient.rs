use std::path::PathBuf;
use std::process::Command;

use serde_json::Value;

fn workspace_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .expect("resolve omega_codex workspace root")
        .to_path_buf()
}

#[test]
fn bench_behavioral_quotient_quick_json_passes() {
    let bin = env!("CARGO_BIN_EXE_bench_behavioral_quotient");
    let out = Command::new(bin)
        .args(["--quick", "--json"])
        .current_dir(workspace_root())
        .output()
        .expect("run bench_behavioral_quotient --quick --json");
    assert!(
        out.status.success(),
        "bench_behavioral_quotient --quick --json failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: Value =
        serde_json::from_slice(&out.stdout).expect("parse bench_behavioral_quotient JSON");
    assert_eq!(parsed["ok"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_controls_passed"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_zero_alloc"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_oracle_matched"].as_bool(), Some(true));

    let grid = parsed["scaling_grid"]
        .as_array()
        .expect("scaling_grid array");
    assert_eq!(grid.len(), 4);
    let r128 = grid
        .iter()
        .find(|r| r["n"].as_u64() == Some(128))
        .expect("N=128 row present");
    assert!(
        r128["refiner_ops"].as_u64().unwrap() < r128["bfs_ops"].as_u64().unwrap(),
        "expected N=128 signature refiner ops < product BFS ops"
    );
    assert!(
        r128["depth1_classes"].as_u64().unwrap() < r128["true_classes"].as_u64().unwrap(),
        "expected depth-1 aliasing to strictly under-separate vs true behavioral quotient at N=128"
    );
}

#[test]
#[ignore = "runs full scaling grid up to N=1024; invoke with --include-ignored"]
fn bench_behavioral_quotient_full_grid_json_passes() {
    let bin = env!("CARGO_BIN_EXE_bench_behavioral_quotient");
    let out = Command::new(bin)
        .args(["--json"])
        .current_dir(workspace_root())
        .output()
        .expect("run bench_behavioral_quotient --json");
    assert!(
        out.status.success(),
        "bench_behavioral_quotient --json failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: Value = serde_json::from_slice(&out.stdout).expect("parse full JSON");
    assert_eq!(parsed["ok"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_controls_passed"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_zero_alloc"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_oracle_matched"].as_bool(), Some(true));
}

#[test]
fn cli_help_and_unknown_argument_handling() {
    let bin = env!("CARGO_BIN_EXE_bench_behavioral_quotient");
    let help = Command::new(bin)
        .arg("--help")
        .output()
        .expect("run --help");
    assert_eq!(help.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&help.stdout).contains("Usage:"));

    let bad = Command::new(bin)
        .arg("--unknown-flag-xyz")
        .output()
        .expect("run unknown flag");
    assert_eq!(bad.status.code(), Some(2));
}

fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut block_depth: usize = 0;
    while i < bytes.len() {
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
            } else {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
        } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

#[test]
fn watched_hyp_b1_report_and_witnessed_package_composition_lean_anchors() {
    let root = workspace_root();
    let report_raw = std::fs::read_to_string(
        root.join("research/benchmarks/2026-11-14_hyp_b1_quotient/report.json"),
    )
    .expect("read research/benchmarks/2026-11-14_hyp_b1_quotient/report.json");
    let report: Value = serde_json::from_str(&report_raw).expect("parse HYP-B1 report.json");
    assert_eq!(report["ok"].as_bool(), Some(true));
    assert_eq!(report["summary"]["all_zero_alloc"].as_bool(), Some(true));
    assert_eq!(report["summary"]["all_oracle_matched"].as_bool(), Some(true));
    assert_eq!(report["summary"]["all_controls_passed"].as_bool(), Some(true));

    let lean_src = std::fs::read_to_string(
        root.join("lean4/OmegaCodex/WitnessedPackageComposition.lean"),
    )
    .expect("read lean4/OmegaCodex/WitnessedPackageComposition.lean");
    let lean_code = strip_lean_comments(&lean_src);
    assert!(!lean_code.contains("sorry"), "WitnessedPackageComposition.lean must be sorry-free");
    assert!(!lean_code.contains("Mathlib"), "WitnessedPackageComposition.lean must be core-only");
    assert!(
        !lean_code.contains("Classical.choice"),
        "WitnessedPackageComposition.lean must avoid Classical.choice"
    );
    assert!(
        !lean_code.lines().any(|l| l.trim_start().starts_with("axiom ")),
        "WitnessedPackageComposition.lean must introduce no custom axioms"
    );
    for required in [
        "structure WitnessedPackage",
        "theorem compose_preserves_same",
        "theorem admission_cannot_vanish",
        "structure DistinguishingWitness",
        "theorem transport_via_packages",
        "theorem workCost_mono_left",
        "theorem total_certSteps_le_workCost",
        "theorem obstruction_of_decideSame_false",
    ] {
        assert!(
            lean_code.contains(required),
            "WitnessedPackageComposition.lean missing required declaration `{required}`"
        );
    }
}
