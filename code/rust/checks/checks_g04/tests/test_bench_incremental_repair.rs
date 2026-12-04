//! Integration tests for `bench_incremental_repair` (`Slice P1` / `HYP-B2`).
//! FINITE_COMPUTATION on bit masks; zero heap allocations inside the incremental step.

use checks_g04::pyjson::{parse, J};
use std::process::Command;

fn assert_benchmark_report(args: &[&str], expected_trials: i64, expected_ns: &[i64]) {
    let out = Command::new(env!("CARGO_BIN_EXE_bench_incremental_repair"))
        .args(args)
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr={}\nstdout={}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
    );
    let doc = parse(&String::from_utf8_lossy(&out.stdout)).expect("valid JSON output");
    assert_eq!(doc.at("label").as_str(), Some("FINITE_COMPUTATION"));
    assert_eq!(doc.at("hypothesis").as_str(), Some("HYP-B2"));
    assert_eq!(doc.at("total_trials").as_i64(), Some(expected_trials));
    assert_eq!(doc.at("zero_heap_allocations_verified").as_bool(), Some(true));
    assert_eq!(doc.at("ok").as_bool(), Some(true));

    let rows = doc.at("grid_rows").arr();
    assert_eq!(rows.len(), expected_ns.len() * 3);
    let mut sum_trials = 0i64;
    for r in rows {
        sum_trials += r.at("trials").as_i64().unwrap();
        assert_eq!(r.at("inc_alloc_calls").as_i64(), Some(0));
        assert_eq!(r.at("inc_alloc_bytes").as_i64(), Some(0));
        assert_eq!(r.at("verdict_mismatches").as_i64(), Some(0));
        assert_eq!(r.at("witness_failures").as_i64(), Some(0));
        assert!(r.at("max_syndrome_faces").as_i64().unwrap() <= 6);
    }
    assert_eq!(sum_trials, expected_trials);

    for &n in expected_ns {
        let g: i64 = rows
            .iter()
            .filter(|r| r.at("n_edges").as_i64() == Some(n))
            .map(|r| r.at("gauge_exact_count").as_i64().unwrap())
            .sum();
        let h: i64 = rows
            .iter()
            .filter(|r| r.at("n_edges").as_i64() == Some(n))
            .map(|r| r.at("global_h1_count").as_i64().unwrap())
            .sum();
        assert!(g > 0 && h > 0, "N={n} lacked sector coverage: gauge={g} h1={h}");
    }

    let woodbury = doc.at("woodbury_d0_updates").arr();
    assert!(!woodbury.is_empty());
    for w in woodbury {
        assert_eq!(w.at("rref_failures").as_i64(), Some(0));
        assert_eq!(w.at("solve_mismatches").as_i64(), Some(0));
        assert_eq!(w.at("inc_alloc_calls").as_i64(), Some(0));
        assert_eq!(w.at("inc_alloc_bytes").as_i64(), Some(0));
    }
    assert!(matches!(doc.at("woodbury_crossover_n"), J::Int(_)));

    assert_eq!(doc.at("coupled_zero_alloc").as_bool(), Some(true));
    assert_eq!(doc.at("coupled_controls_ok").as_bool(), Some(true));
    assert!(matches!(doc.at("coupled_crossover_n"), J::Int(_)));
    let coupled = doc.at("coupled_d0_d1_runs").arr();
    let coupled_ns: Vec<i64> = coupled.iter().map(|c| c.at("n").as_i64().unwrap()).collect();
    assert_eq!(coupled_ns, vec![16, 32, 64, 128, 256, 512]);
    for c in coupled {
        let n = c.at("n").as_i64().unwrap();
        assert_eq!(c.at("n_vertices").as_i64(), Some(n));
        assert_eq!(c.at("n_edges").as_i64(), Some(2 * n));
        assert_eq!(c.at("n_faces").as_i64(), Some(n));
        assert_eq!(c.at("inc_alloc_calls").as_i64(), Some(0));
        assert_eq!(c.at("inc_alloc_bytes").as_i64(), Some(0));
        assert_eq!(c.at("chain_law_failures").as_i64(), Some(0));
        assert_eq!(c.at("verdict_mismatches").as_i64(), Some(0));
        assert_eq!(c.at("witness_failures").as_i64(), Some(0));
        assert!(c.at("flat_steps").as_i64().unwrap() > 0);
        assert!(c.at("obstructed_steps").as_i64().unwrap() > 0);
        assert_eq!(c.at("uncoupled_refused_and_rolled_back").as_bool(), Some(true));
        if n >= 128 {
            assert!(
                c.at("ratio_bps").as_i64().unwrap() < 2000,
                "coupled N={n} exceeded 2000 bps: {}",
                c.at("ratio_bps").as_i64().unwrap()
            );
            assert_eq!(c.at("passes_20pct_gate").as_bool(), Some(true));
        }
    }

    assert_eq!(doc.at("coupled_fuzz_zero_alloc").as_bool(), Some(true));
    assert_eq!(doc.at("coupled_fuzz_exact").as_bool(), Some(true));
    let fuzz = doc.at("coupled_fuzz_runs").arr();
    let fuzz_ns: Vec<i64> = fuzz.iter().map(|c| c.at("n").as_i64().unwrap()).collect();
    assert_eq!(fuzz_ns, vec![16, 32, 64, 128, 256]);
    for fz in fuzz {
        let n = fz.at("n").as_i64().unwrap();
        assert_eq!(fz.at("n_vertices").as_i64(), Some(n));
        assert_eq!(fz.at("n_edges").as_i64(), Some(2 * n));
        assert_eq!(fz.at("n_faces").as_i64(), Some(n));
        assert_eq!(fz.at("inc_alloc_calls").as_i64(), Some(0));
        assert_eq!(fz.at("inc_alloc_bytes").as_i64(), Some(0));
        assert_eq!(fz.at("chain_law_failures").as_i64(), Some(0));
        assert_eq!(fz.at("verdict_mismatches").as_i64(), Some(0));
        assert_eq!(fz.at("witness_failures").as_i64(), Some(0));
        assert_eq!(fz.at("rollback_failures").as_i64(), Some(0));
        assert!(fz.at("flat_steps").as_i64().unwrap() > 0);
        assert!(fz.at("obstructed_steps").as_i64().unwrap() > 0);
        assert!(fz.at("accepted_shears").as_i64().unwrap() > 0);
        assert!(fz.at("gauge_shifts").as_i64().unwrap() > 0);
        assert!(fz.at("cocycle_shifts").as_i64().unwrap() > 0);
        assert!(fz.at("refused_edits").as_i64().unwrap() > 0);
    }

    let controls = doc.at("adversarial_controls").arr();
    assert_eq!(controls.len(), 9);
    for c in controls {
        assert_eq!(c.at("ok").as_bool(), Some(true), "control failed: {:?}", c);
    }
}

#[test]
fn help_and_unknown_argument_exit_codes() {
    let exe = env!("CARGO_BIN_EXE_bench_incremental_repair");
    let help = Command::new(exe).arg("--help").output().unwrap();
    assert_eq!(help.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&help.stdout).contains("bench_incremental_repair"));

    let bad = Command::new(exe).arg("--bogus").output().unwrap();
    assert_eq!(bad.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bad.stderr).contains("unrecognized argument"));
}

#[test]
fn quick_benchmark_matches_scratch_zero_allocs_and_controls() {
    assert_benchmark_report(&["--quick", "--json"], 108, &[16, 32, 64, 128, 256, 512]);
}

#[test]
#[ignore = "full 10,000-trial N<=2048 schedule (~2s in --release, ~2min in unoptimized debug); run with --release -- --include-ignored"]
fn full_ten_thousand_trial_benchmark_passes_and_allocates_zero() {
    assert_benchmark_report(&["--json"], 10_000, &[16, 32, 64, 128, 256, 512, 1024, 2048]);
}

#[test]
fn deterministic_word_ops_across_repeated_quick_runs() {
    let exe = env!("CARGO_BIN_EXE_bench_incremental_repair");
    let run = || {
        let out = Command::new(exe).args(["--quick", "--json"]).output().unwrap();
        assert_eq!(out.status.code(), Some(0));
        parse(&String::from_utf8_lossy(&out.stdout)).unwrap()
    };
    let a = run();
    let b = run();
    let ra = a.at("grid_rows").arr();
    let rb = b.at("grid_rows").arr();
    assert_eq!(ra.len(), 18);
    assert_eq!(ra.len(), rb.len());
    for (x, y) in ra.iter().zip(rb.iter()) {
        for field in [
            "n_edges",
            "w",
            "trials",
            "setup_word_ops",
            "inc_step_word_ops_total",
            "scratch_step_word_ops_total",
            "steady_ratio_bps",
            "amortized_ratio_bps",
        ] {
            assert_eq!(x.at(field), y.at(field), "field {field} drifted between runs");
        }
        assert_eq!(x.at("breakeven_20pct_queries"), y.at("breakeven_20pct_queries"));
    }
    assert!(matches!(a.at("crossover_steady_n"), J::Int(_)));
}

#[test]
fn committed_hyp_b2_report_json_satisfies_invariants() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
    let raw = std::fs::read_to_string(
        root.join("dag/derivations/integration/benchmarks/2026-11-14_hyp_b2_p1/report.json"),
    )
    .expect("read dag/derivations/integration/benchmarks/2026-11-14_hyp_b2_p1/report.json");
    let report = parse(&raw).expect("parse committed HYP-B2 report.json");
    assert_eq!(report.at("ok"), &J::Bool(true));
    assert_eq!(report.at("hypothesis"), &J::Str("HYP-B2".to_string()));
    assert_eq!(report.at("zero_heap_allocations_verified"), &J::Bool(true));
    assert_eq!(report.at("total_trials"), &J::Int(10_000));
    let rows = report.at("grid_rows").arr();
    assert!(!rows.is_empty());
    for row in rows {
        assert_eq!(row.at("verdict_mismatches"), &J::Int(0));
        assert_eq!(row.at("witness_failures"), &J::Int(0));
        assert_eq!(row.at("inc_alloc_calls"), &J::Int(0));
        assert_eq!(row.at("inc_alloc_bytes"), &J::Int(0));
    }
    for row in report.at("woodbury_d0_updates").arr() {
        assert_eq!(row.at("rref_failures"), &J::Int(0));
        assert_eq!(row.at("solve_mismatches"), &J::Int(0));
    }
    assert_eq!(report.at("coupled_zero_alloc"), &J::Bool(true));
    assert_eq!(report.at("coupled_controls_ok"), &J::Bool(true));
    let coupled = report.at("coupled_d0_d1_runs").arr();
    let coupled_ns: Vec<i64> = coupled.iter().map(|c| c.at("n").as_i64().unwrap()).collect();
    assert_eq!(coupled_ns, vec![16, 32, 64, 128, 256, 512]);
    for c in coupled {
        let n = c.at("n").as_i64().unwrap();
        assert_eq!(c.at("chain_law_failures"), &J::Int(0));
        assert_eq!(c.at("verdict_mismatches"), &J::Int(0));
        assert_eq!(c.at("witness_failures"), &J::Int(0));
        assert_eq!(c.at("inc_alloc_calls"), &J::Int(0));
        assert_eq!(c.at("inc_alloc_bytes"), &J::Int(0));
        assert_eq!(c.at("uncoupled_refused_and_rolled_back"), &J::Bool(true));
        if n >= 128 {
            assert!(c.at("ratio_bps").as_i64().unwrap() < 2000);
        }
    }
    for ctrl in report.at("adversarial_controls").arr() {
        assert_eq!(ctrl.at("ok"), &J::Bool(true));
    }
}

fn strip_lean_comments(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut depth = 0usize;
    while i < chars.len() {
        if depth == 0 && i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '-' {
            i += 2;
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            if i < chars.len() {
                out.push('\n');
                i += 1;
            }
        } else if i + 1 < chars.len() && chars[i] == '/' && chars[i + 1] == '-' {
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '/' {
            depth -= 1;
            i += 2;
        } else if depth > 0 {
            if chars[i] == '\n' {
                out.push('\n');
            }
            i += 1;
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
fn watched_incremental_f2_repair_lean_source_anchors_and_hygiene() {
    let probe = strip_lean_comments("theorem u : ∀ n, n → n := by /- sorry -/ admit -- c\n");
    assert!(probe.contains("∀") && probe.contains("→"));
    assert!(!contains_lean_anchor(&probe, "sorry"));
    assert!(contains_lean_anchor(&probe, "admit"));
    assert!(!contains_lean_anchor(
        "theorem syndrome_vadd_fake : True",
        "theorem syndrome_vadd"
    ));
    assert!(has_forbidden_lean_axiom_or_unsafe("private axiom foo : False"));

    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
    let src = std::fs::read_to_string(
        root.join("fm/lean/Math/WitnessedDifference/IncrementalF2Repair.lean"),
    )
    .expect("read fm/lean/Math/WitnessedDifference/IncrementalF2Repair.lean");
    let code = strip_lean_comments(&src);

    assert!(
        !contains_lean_anchor(&code, "sorry"),
        "IncrementalF2Repair.lean must remain sorry-free"
    );
    assert!(
        !contains_lean_anchor(&code, "admit"),
        "IncrementalF2Repair.lean must remain admit-free"
    );
    assert!(
        !code.contains("sorryAx"),
        "IncrementalF2Repair.lean must not reference sorryAx"
    );
    assert!(
        !code.contains("@[implemented_by") && !code.contains("@[extern"),
        "IncrementalF2Repair.lean must not override definitions via @[implemented_by] or @[extern]"
    );
    assert!(
        !code.contains("Mathlib"),
        "IncrementalF2Repair.lean must remain core-only (no Mathlib imports)"
    );
    assert!(
        !code.contains("Classical.choice"),
        "IncrementalF2Repair.lean must remain constructive (no Classical.choice)"
    );
    assert!(
        !has_forbidden_lean_axiom_or_unsafe(&code),
        "IncrementalF2Repair.lean must introduce no custom axioms or unsafe declarations"
    );
    assert!(
        contains_lean_anchor(&code, "import WitnessedDifference.F2WitnessTrichotomy"),
        "IncrementalF2Repair.lean must import WitnessedDifference.F2WitnessTrichotomy"
    );

    for decl in [
        "theorem syndrome_vadd",
        "theorem flat_after_repair_iff",
        "theorem gaugeExact_vadd",
        "structure DualBasis",
        "theorem pairing_vadd",
        "theorem extractor_vadd",
        "theorem separator_of_nonzero_pairing",
        "theorem exact_iff_pairings_zero",
        "theorem dualBasis_step_invariant",
        "def runSteps",
        "def ValidRepairs",
        "theorem runSteps_maintains",
        "def rowUpdate",
        "def toggleEntry",
        "theorem applyT_rowUpdate",
        "theorem toggleEntry_breaks_cocycle",
        "theorem cocycle_survives_rowUpdate_of_zero",
        "theorem cocycle_vadd_repair_rowUpdate",
        "def matMulRow",
        "theorem matMulRow_rowUpdate",
        "theorem rowAdd_preserves_mul",
        "theorem zero_mulRow_is_cocycle",
        "theorem tri_static_cocycle_ok",
        "theorem tri_toggle_breaks_static_cocycle",
        "def diamondD0",
        "theorem diamond_cocycle1_ok",
        "theorem diamond_cocycle2_ok",
        "theorem diamond_toggle_vadd_repaired",
        "abbrev F2Vec",
        "abbrev F2Mat",
        "def zeroVec",
        "def zeroMat",
        "def matVec",
        "def matMul",
        "def rowAdd",
        "def colAdd",
        "def vecAddBit",
        "def ChainLaw",
        "theorem colAdd_self_cancel",
        "theorem vecAddBit_self_cancel",
        "theorem rowAdd_self_cancel",
        "theorem coupled_colAdd_rowAdd_mul",
        "theorem coupled_preserves_chainLaw",
        "theorem coupled_chainLaw_iff",
        "theorem coupled_cocycle_transport",
        "theorem coupled_flat_transport",
        "def diamondD1",
        "theorem diamond_chainLaw",
        "theorem uncoupled_diamond_breaks_chainLaw",
        "theorem coupled_diamond_preserves_chainLaw",
        "structure CoupledState",
        "def ValidCoupledState",
        "inductive CoupledEdit",
        "def stepCoupledEdit",
        "def runCoupledTrace",
        "theorem shear_preserves_valid",
        "theorem gaugeShift_preserves_valid",
        "theorem checkedCochainDelta_preserves_valid",
        "theorem runCoupledTrace_preserves_valid",
        "theorem diamond_shears_noncommuting",
    ] {
        assert!(
            contains_lean_anchor(&code, decl),
            "IncrementalF2Repair.lean missing expected declaration anchor: {decl}"
        );
    }
}
