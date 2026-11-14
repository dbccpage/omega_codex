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
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth: usize = 0;
    while i < chars.len() {
        if block_depth > 0 {
            if i + 1 < chars.len() && chars[i] == '/' && chars[i + 1] == '-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '/' {
                block_depth -= 1;
                i += 2;
            } else {
                if chars[i] == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if i + 1 < chars.len() && chars[i] == '/' && chars[i + 1] == '-' {
            block_depth = 1;
            i += 2;
        } else if i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '-' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            if i < chars.len() {
                out.push('\n');
                i += 1;
            }
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out
}

fn is_lean_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}

fn contains_lean_anchor(haystack: &str, needle: &str) -> bool {
    let mut offset = 0usize;
    while let Some(rel) = haystack[offset..].find(needle) {
        let start = offset + rel;
        let end = start + needle.len();
        let left_ok = haystack[..start]
            .chars()
            .next_back()
            .is_none_or(|c| !is_lean_ident_char(c));
        let right_ok = haystack[end..]
            .chars()
            .next()
            .is_none_or(|c| !is_lean_ident_char(c));
        if left_ok && right_ok {
            return true;
        }
        let step = haystack[start..].chars().next().map_or(1, char::len_utf8);
        offset = start + step;
    }
    false
}

fn has_forbidden_lean_axiom_or_unsafe(code: &str) -> bool {
    code.lines().any(|line| {
        let mut tokens = line.split_whitespace();
        let Some(first) = tokens.next() else {
            return false;
        };
        if matches!(first, "axiom" | "unsafe") {
            return true;
        }
        matches!(first, "private" | "protected" | "noncomputable")
            && matches!(tokens.next(), Some("axiom" | "unsafe"))
    })
}

#[test]
fn watched_hyp_b1_report_and_witnessed_package_composition_lean_anchors() {
    let probe = strip_lean_comments("theorem u : ∀ n, n → n := by /- sorry -/ admit -- x\n");
    assert!(probe.contains("∀") && probe.contains("→"));
    assert!(!contains_lean_anchor(&probe, "sorry"));
    assert!(contains_lean_anchor(&probe, "admit"));
    assert!(!contains_lean_anchor(
        "theorem compose_preserves_same_fake : True",
        "theorem compose_preserves_same"
    ));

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
    assert!(!contains_lean_anchor(&lean_code, "sorry"), "WitnessedPackageComposition.lean must be sorry-free");
    assert!(!contains_lean_anchor(&lean_code, "admit"), "WitnessedPackageComposition.lean must be admit-free");
    assert!(!lean_code.contains("sorryAx"), "WitnessedPackageComposition.lean must not reference sorryAx");
    assert!(!lean_code.contains("@[implemented_by"), "WitnessedPackageComposition.lean must not use @[implemented_by]");
    assert!(!lean_code.contains("@[extern"), "WitnessedPackageComposition.lean must not use @[extern]");
    assert!(!lean_code.contains("Mathlib"), "WitnessedPackageComposition.lean must be core-only");
    assert!(
        !lean_code.contains("Classical.choice"),
        "WitnessedPackageComposition.lean must avoid Classical.choice"
    );
    assert!(
        !has_forbidden_lean_axiom_or_unsafe(&lean_code),
        "WitnessedPackageComposition.lean must introduce no custom axioms or unsafe declarations"
    );
    for required in [
        "import OmegaCodex.Presentation",
        "import Computation.ReachCertificate",
        "structure WitnessedPackage",
        "def compose",
        "theorem compose_preserves_same",
        "theorem admission_cannot_vanish",
        "inductive PkgChain",
        "def collapse",
        "structure ReachCertPkg",
        "def seq",
        "theorem swapComposed_reach",
        "structure DistinguishingWitness",
        "theorem transport_via_packages",
        "theorem workCost_mono_left",
        "theorem total_certSteps_le_workCost",
        "theorem obstruction_of_decideSame_false",
        "theorem fin_package_transport_obstruction",
    ] {
        assert!(
            contains_lean_anchor(&lean_code, required),
            "WitnessedPackageComposition.lean missing required declaration `{required}`"
        );
    }
}
