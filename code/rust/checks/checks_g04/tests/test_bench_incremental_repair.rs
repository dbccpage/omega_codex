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
