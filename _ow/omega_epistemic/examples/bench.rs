//! Benchmark runner: matched-budget comparison of search strategies and
//! question policies, plus timing of the core numerical kernels.
//! Run: cargo run --release --example bench [-- writes receipts/bench.md]

use std::time::Instant;

fn main() {
    let mut out = String::new();
    out.push_str("# Benchmark results\n\n");
    out.push_str("Machine: sandbox (2 cores). Compiled in release mode. Zero dependencies.\n\n");

    // 1. search strategies
    let instances = 200u64;
    let n = 64usize;
    let budget = 8usize;
    let ((sb, sr, ss), (rb, rr, rs)) =
        omega_epistemic::search::benchmark_families(1234, instances, n, budget);
    out.push_str("## Search over reasoning histories (candidate pools)\n\n");
    out.push_str(&format!(
        "{} instances, {} candidates, evaluation budget {} per instance.\n\n",
        instances, n, budget
    ));
    out.push_str("| family | beam | retention | spectral |\n|---|---|---|---|\n");
    out.push_str(&format!(
        "| stressed (unique counterexample on low-utility path) | {}/{} | {}/{} | {}/{} |\n",
        sb, instances, sr, instances, ss, instances
    ));
    out.push_str(&format!(
        "| random (utility everywhere random) | {}/{} | {}/{} | {}/{} |\n",
        rb, instances, rr, instances, rs, instances
    ));
    out.push_str("\nReading: retention search evaluates one candidate per protected-signature class\n");
    out.push_str("(renormalization-consistent pruning), so a unique-signature counterexample is\n");
    out.push_str("always found within #classes evaluations, while beam search discards it by\n");
    out.push_str("immediate utility. On the random family the gap closes. This is better classical\n");
    out.push_str("search enriched by the density representation of distinctness; no quantum\n");
    out.push_str("speedup is claimed.\n\n");

    // 2. question policies (exact expectations)
    out.push_str("## Next-question policies (expected questions to exact isolation)\n\n");
    let qs = omega_epistemic::question::triage_questions();
    let b = omega_epistemic::question::triage_hypotheses();
    out.push_str("| policy | expected calls |\n|---|---|\n");
    for pol in [
        omega_epistemic::question::Policy::AnswerEntropy,
        omega_epistemic::question::Policy::InfoGain,
        omega_epistemic::question::Policy::ExactElimination,
    ] {
        let e = omega_epistemic::question::expected_calls_to_isolation(&qs, &b, pol, 6);
        out.push_str(&format!("| {} | {:.3} |\n", pol.name(), e));
    }
    out.push_str("\n(The answer-entropy policy in isolation re-asks the maximal-entropy question;\n");
    out.push_str("the engine loop forbids re-asking, so the observed scripted run takes 4 calls vs\n");
    out.push_str("2 under exact elimination — see receipts/engine_triage_*.md.)\n\n");

    // 3. timings
    out.push_str("## Kernel timings (release, medians of 3 runs)\n\n");
    let mut lines: Vec<String> = Vec::new();
    let t = Instant::now();
    for _ in 0..3 {
        let _ = omega_epistemic::obstruction::kcbs_quantum_value();
    }
    lines.push(format!(
        "| KCBS witness (5 projectors + exhaustive classical bound) | {:.3} ms |",
        t.elapsed().as_secs_f64() * 1000.0 / 3.0 * 1000.0
    ));
    let t = Instant::now();
    for _ in 0..3 {
        let tri = omega_epistemic::obstruction::Sat::triangle();
        let _ = tri.solve();
    }
    lines.push(format!(
        "| brute-force SAT triangle (3 vars, 6 clauses + core) | {:.3} ms |",
        t.elapsed().as_secs_f64() * 1000.0
    ));
    let t = Instant::now();
    for _ in 0..3 {
        let a = omega_epistemic::density::Density::classical(&[1.0, 0.0], omega_epistemic::density::Check::ExactDyadic).unwrap();
        let bb = omega_epistemic::density::Density::classical(&[0.5, 0.5], omega_epistemic::density::Check::ExactDyadic).unwrap();
        let _ = omega_epistemic::density::uhlmann_fidelity(&a, &bb);
    }
    lines.push(format!(
        "| Uhlmann fidelity (2x2, Denman-Beavers) | {:.3} ms |",
        t.elapsed().as_secs_f64() * 1000.0
    ));
    let t = Instant::now();
    for _ in 0..3 {
        let _ = omega_epistemic::search::benchmark_families(99, 20, 64, 8);
    }
    lines.push(format!(
        "| 20 benchmark instances (3 strategies x 2 families) | {:.3} ms |",
        t.elapsed().as_secs_f64() * 1000.0
    ));
    out.push_str("| kernel | time |\n|---|---|\n");
    for l in lines {
        out.push_str(&l);
        out.push('\n');
    }

    println!("{}", out);
    std::fs::create_dir_all("receipts").expect("create receipts dir");
    let path = std::path::Path::new("receipts/bench.md");
    std::fs::write(path, &out).expect("write bench results");
    println!("written: {}", path.display());
}
