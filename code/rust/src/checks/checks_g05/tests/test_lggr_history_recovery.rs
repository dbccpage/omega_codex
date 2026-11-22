//! C06-C10: real Lean replay, source/canonical runtime parity and original fixtures.
use codex_check_common::recorded_path;
use codex_check_common::{repo_root, sha256_hex};
use omega_codex_kernels::spine::succession::lggr_history as target;
use serde_json::{json, Value};
use std::{
    env, fs,
    path::Path,
    process::{Command, Output},
    time::{SystemTime, UNIX_EPOCH},
};
pub type Q = num_rational::BigRational;
pub fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
#[allow(dead_code)]
#[rustfmt::skip]
#[path="../../../../../../dag/derivations/09_information/lggr_collision_recovery/source/rust/canon.rs"]
mod canon;
#[allow(dead_code)]
#[rustfmt::skip]
#[path="../../../../../../dag/derivations/09_information/lggr_collision_recovery/source/rust/streaming.rs"]
mod streaming;
#[allow(dead_code)]
#[rustfmt::skip]
#[path="../../../../../../dag/derivations/08_succession/lggr_history_recovery/source/rust/history.rs"]
mod source;
const DIR: &str = "dag/derivations/08_succession/lggr_history_recovery";
const LEAN_DIR: &str = "lean4/DerivationSources/08_succession/lggr_history_recovery";
const INPUTS_SHA: &str = "871e6ab10d574dc40fff7d74ee67c0835d277bd4cd57ac06d93f87cf9aacec57";
fn verify_inputs() {
    let root = repo_root();
    let raw = fs::read_to_string(root.join("operations/cicd/receipts/derivation_source_layout/lggr_history_recovery_inputs.json"))
        .unwrap()
        .replace("\r\n", "\n");
    assert_eq!(sha256_hex(raw.as_bytes()), INPUTS_SHA, "manifest binding");
    let pins: serde_json::Value = serde_json::from_str(&raw).unwrap();
    for p in pins["files"].as_array().unwrap() {
        let b = fs::read(recorded_path(&root, p["path"].as_str().unwrap())).unwrap();
        let b = if p["raw"] == true {
            b
        } else {
            String::from_utf8(b)
                .unwrap()
                .replace("\r\n", "\n")
                .into_bytes()
        };
        assert_eq!(
            sha256_hex(&b),
            p["sha256"].as_str().unwrap(),
            "{}",
            p["path"]
        );
    }
}

fn histories() -> Vec<Vec<i64>> {
    let mut out = vec![vec![]];
    let mut level = vec![vec![]];
    for _ in 0..5 {
        let mut next = vec![];
        for h in &level {
            for v in -2..=2 {
                let mut g = h.clone();
                g.push(v);
                next.push(g);
            }
        }
        out.extend(next.clone());
        level = next;
    }
    out
}
fn comparison_table() -> String {
    let mut rows = String::new();
    let mut id = 0;
    for h in histories() {
        for b in -1..=4 {
            let s = target::summarize(&h, b, b).unwrap();
            assert_eq!((s.sum, s.displacement), source::telescope(&h));
            assert_eq!(s.sum, s.displacement);
            assert_eq!(s.local, source::local_steps_ok(&h, b));
            assert_eq!(s.endpoint, source::endpoint_ok(&h, b));
            assert_eq!(s.prefix, source::every_prefix_ok(&h, b));
            assert_eq!(s.first_violation, source::first_prefix_violation(&h, b));
            assert_eq!(s.signed, source::signed_report(&h));
            assert_eq!(s.unsigned, source::unsigned_report(&h));
            assert!(!s.prefix || s.endpoint);
            assert_eq!(s.prefix, s.first_violation.is_none());
            // Independent widened arithmetic avoids trusting both i64 implementations.
            let base = h.first().copied().unwrap_or(0) as i128;
            let first = h.iter().position(|&x| (x as i128 - base).abs() > b as i128);
            assert_eq!(s.first_violation, first);
            let mut monitor = target::PrefixMonitor::new(b);
            let mut src = streaming::PrefixMonitor::new(b);
            let mut alerts = vec![];
            for (i, &d) in s.signed.iter().enumerate() {
                let alert = monitor.step(d).unwrap();
                assert_eq!(alert, src.step(d));
                assert_eq!(monitor.cumulative(), src.cumulative);
                assert_eq!(monitor.steps(), src.steps);
                assert_eq!(monitor.first_alert(), src.first_alert);
                let expected = h[1..=i + 1]
                    .iter()
                    .position(|&x| (x as i128 - base).abs() > b as i128)
                    .map(|j| j + 1);
                assert_eq!(monitor.first_alert(), expected);
                alerts.push(alert);
            }
            if b >= 0 {
                assert_eq!(monitor.first_alert(), s.first_violation);
            }
            for z in -2..=2 {
                let mut extended = h.clone();
                extended.push(z);
                let e = target::summarize(&extended, b, b).unwrap();
                assert!(s.prefix || !e.prefix);
                if let Some(i) = s.first_violation {
                    assert_eq!(e.first_violation, Some(i));
                }
            }
            let mut fields = vec![
                id.to_string(),
                h.len().to_string(),
                b.to_string(),
                b.to_string(),
            ];
            fields.extend(h.iter().map(ToString::to_string));
            fields.extend([
                s.sum.to_string(),
                s.displacement.to_string(),
                s.local.to_string(),
                s.endpoint.to_string(),
                s.prefix.to_string(),
                s.first_violation
                    .map(|i| i as i64)
                    .unwrap_or(-1)
                    .to_string(),
            ]);
            fields.extend(s.signed.iter().map(ToString::to_string));
            fields.extend(s.unsigned.iter().map(ToString::to_string));
            fields.extend(alerts.iter().map(ToString::to_string));
            rows.push_str(&fields.join(" "));
            rows.push('\n');
            id += 1;
        }
    }
    assert_eq!(id, 23436);
    println!("HISTORY_CASES {id} EXTENSION_CHECKS {}", id * 5);
    rows
}
fn fixture(name: &str) -> Value {
    serde_json::from_slice(
        &fs::read(repo_root().join(DIR).join("source/examples").join(name)).unwrap(),
    )
    .unwrap()
}
#[test]
fn source_runtime_fixtures_and_boundaries() {
    verify_inputs();
    comparison_table();
    // Independent parameters must not be conflated by a wrapper around DER-208.
    for (step, total) in [(3, 1), (1, 3)] {
        let separate = target::summarize(&[0, 2], step, total).unwrap();
        assert_eq!(separate.local, source::local_steps_ok(&[0, 2], step));
        assert_eq!(separate.endpoint, source::endpoint_ok(&[0, 2], total));
        assert_eq!(separate.prefix, source::every_prefix_ok(&[0, 2], total));
        assert_ne!(separate.local, separate.endpoint);
    }
    let bad = fixture("bad_history.json");
    let mut h = vec![bad["baseline"]["value"].as_i64().unwrap()];
    for w in bad["witnesses"].as_array().unwrap() {
        assert_eq!(w["source"]["value"].as_i64().unwrap(), *h.last().unwrap());
        h.push(w["target"]["value"].as_i64().unwrap());
    }
    assert_eq!(h, vec![0, 1, 2]);
    let s = target::summarize(
        &h,
        bad["policy"]["max_step"].as_i64().unwrap(),
        bad["policy"]["max_total"].as_i64().unwrap(),
    )
    .unwrap();
    assert!(s.local && !s.endpoint && !s.prefix);
    assert_eq!(s.first_violation, Some(2));
    let audit = source::audit(&bad);
    assert_eq!(audit.status, "OBSTRUCTION_DETECTED");
    assert_eq!(audit.signed_total, Some(s.sum));
    assert_eq!(audit.endpoint_verdict, Some(s.endpoint));
    assert_eq!(audit.every_prefix_verdict, Some(s.prefix));
    assert_eq!(audit.findings.len(), 1);
    assert_eq!(audit.findings[0].code, "PROTECTED_QUERY_FALSE");
    assert!(audit.obligations.is_empty());
    let unsigned = fixture("report_collision.json");
    let signed = fixture("refined_reports.json");
    for (i, h) in [vec![0, 1, 0], vec![0, 1, 2]].iter().enumerate() {
        let s = target::summarize(h, 1, 1).unwrap();
        let row = &unsigned["rows"][i];
        let refined = &signed["rows"][i];
        assert_eq!(
            row["report"],
            json!(s
                .unsigned
                .iter()
                .map(|v| json!([v, true, true]))
                .collect::<Vec<_>>())
        );
        assert_eq!(row["query"], json!(s.endpoint));
        assert_eq!(refined["report"], json!(s.signed));
        assert_eq!(refined["query"], json!(s.endpoint));
        assert_eq!(row["state_id"], refined["state_id"]);
    }
    assert_eq!(unsigned["rows"][0]["report"], unsigned["rows"][1]["report"]);
    assert_ne!(signed["rows"][0]["report"], signed["rows"][1]["report"]);
    // Boundary controls defeat endpoint-only, local-only, unsigned-sufficiency,
    // and unlatching monitors. They are discriminating examples, not mutation runs.
    let excursion = target::summarize(&[0, 1, 2, 1], 1, 1).unwrap();
    assert!(excursion.local && excursion.endpoint && !excursion.prefix);
    let mut monitor = target::PrefixMonitor::new(1);
    assert!(!monitor.step(1).unwrap());
    assert!(monitor.step(1).unwrap());
    assert!(monitor.step(-1).unwrap());
    assert_eq!(monitor.first_alert(), Some(2));
    let mut negative = target::PrefixMonitor::new(-1);
    assert_eq!(negative.first_alert(), None);
    assert_eq!(
        target::summarize(&[7], 0, -1).unwrap().first_violation,
        Some(0)
    );
    assert!(negative.step(0).unwrap());
    assert_eq!(negative.first_alert(), Some(1));
    use target::HistoryError::ArithmeticOverflow;
    for h in [
        vec![i64::MIN, i64::MAX],
        vec![0, i64::MIN],
        vec![i64::MIN, -1, 0],
    ] {
        assert_eq!(target::summarize(&h, 1, 1), Err(ArithmeticOverflow));
    }
    assert!(
        target::summarize(&[i64::MAX, i64::MAX], 0, 0)
            .unwrap()
            .prefix
    );
    let mut m = target::PrefixMonitor::new(i64::MAX);
    assert!(!m.step(i64::MAX).unwrap());
    let saved = m.clone();
    assert_eq!(m.step(1), Err(ArithmeticOverflow));
    assert_eq!(m, saved);
    let mut m = target::PrefixMonitor::new(0);
    let saved = m.clone();
    assert_eq!(m.step(i64::MIN), Err(ArithmeticOverflow));
    assert_eq!(m, saved);
    println!("ORIGINAL_FIXTURES 3 OVERFLOW_REFUSALS 5 NEGATIVE_BASELINE_BOUNDARY verified");
}
fn text(out: Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
    .replace("\r\n", "\n")
}
fn success(out: Output, label: &str) -> String {
    let ok = out.status.success();
    let s = text(out);
    assert!(ok, "{label}: {s}");
    s
}
fn lean(root: &Path, scratch: &Path, args: &[&str]) -> Output {
    Command::new("lean")
        .args(args)
        .current_dir(root)
        .env(
            "LEAN_PATH",
            env::join_paths([scratch, &root.join(".lake/build/lib/lean")]).unwrap(),
        )
        .output()
        .unwrap()
}

#[test]
fn native_history_proofs_oracle_and_mutants() {
    if env::var("OMEGA_TEST_LEAN_MUTATIONS").as_deref() != Ok("1") {
        eprintln!("skipped: set OMEGA_TEST_LEAN_MUTATIONS=1");
        return;
    }
    verify_inputs();
    let root = repo_root();
    let scratch = root.join(".lake/lggr_history_recovery").join(format!(
        "{}-{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir_all(&scratch).unwrap();
    success(
        Command::new("lake")
            .args(["build", "WitnessedDifference.PrefixEndpointAdmissibility"])
            .current_dir(&root)
            .output()
            .unwrap(),
        "canonical dependencies",
    );
    let srcdir = "lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4";
    for (dir, module) in [
        (srcdir, "LggrVII"),
        (srcdir, "LggrVIII"),
        (LEAN_DIR, "HistoryRecovery"),
    ] {
        let src = format!("{dir}/{module}.lean");
        let obj = scratch.join(format!("{module}.olean"));
        let out = success(
            lean(
                &root,
                &scratch,
                &["-R", dir, "-o", obj.to_str().unwrap(), &src],
            ),
            module,
        );
        assert!(!out.contains("sorryAx") && !out.contains("Classical.choice"));
        if module == "HistoryRecovery" {
            for name in [
                "recover_telescoping",
                "recover_two_step",
                "recover_three_step",
                "recover_local_not_endpoint",
                "recover_prefix_implies_endpoint",
                "recover_prefix_strict",
                "recover_tuple_prefix_strict",
                "recover_stream_collision",
                "recover_signed_separation",
                "recover_breach_persistence",
            ] {
                assert!(
                    out.lines()
                        .any(|l| l == format!(
                            "'LggrHistoryRecovery.{name}' depends on axioms: [propext, Quot.sound]"
                        )),
                    "{name}: {out}"
                );
            }
            assert!(out.contains(
                "'LggrHistoryRecovery.recover_tuple_collision' does not depend on any axioms"
            ));
        }
        fs::write(scratch.join(format!("{module}.txt")), &out).unwrap();
        println!("{out}");
    }
    let types = success(
        lean(&root, &scratch, &[&format!("{LEAN_DIR}/Statements.lean")]),
        "actual statements",
    );
    fs::write(scratch.join("statements.txt"), &types).unwrap();
    let table = comparison_table();
    let path = scratch.join("comparison.tsv");
    fs::write(&path, &table).unwrap();
    let oracle = format!("{LEAN_DIR}/Oracle.lean");
    let out = success(
        lean(&root, &scratch, &["--run", &oracle, path.to_str().unwrap()]),
        "native oracle",
    );
    assert!(out.contains("HISTORY_VERIFIED 23436"));
    fs::write(scratch.join("oracle.txt"), &out).unwrap();
    println!("{out}");
    let proof = fs::read_to_string(root.join(LEAN_DIR).join("HistoryRecovery.lean")).unwrap();
    for (name, before, after) in [
        (
            "wrong_telescope_sign",
            "LggrVIII.endpointState x xs-x",
            "LggrVIII.endpointState x xs+x",
        ),
        (
            "local_implies_endpoint",
            "∧ ¬ LggrVII.EndpointBounded 1 0 2",
            "∧ LggrVII.EndpointBounded 1 0 2",
        ),
        (
            "endpoint_implies_prefix",
            "∧ ¬ LggrVIII.PrefixBounded 1 [0,1,2,1]",
            "∧ LggrVIII.PrefixBounded 1 [0,1,2,1]",
        ),
        (
            "endpoint_breach_persists",
            ": ¬ LggrVIII.PrefixBounded B (H++H')",
            ": ¬ LggrVIII.EndpointBounded B (H++H')",
        ),
    ] {
        assert!(proof.contains(before));
        let p = scratch.join(format!("{name}.lean"));
        fs::write(&p, proof.replace(before, after)).unwrap();
        let out = lean(&root, &scratch, &[p.to_str().unwrap()]);
        let failed = !out.status.success();
        let diag = text(out);
        let lower = diag.to_lowercase();
        assert!(
            failed
                && diag.contains("error:")
                && !lower.contains("unknown identifier")
                && !lower.contains("unknown module")
                && !lower.contains("unexpected token"),
            "{name}: {diag}"
        );
        fs::write(scratch.join(format!("{name}.txt")), diag).unwrap();
        println!("REJECTED {name}");
    }
    let mut rows: Vec<_> = table.lines().map(str::to_string).collect();
    let mut first: Vec<_> = rows[0].split_whitespace().map(str::to_string).collect();
    assert_eq!(first[8], "true");
    first[8] = "false".into();
    rows[0] = first.join(" ");
    let corrupt = scratch.join("corrupt.tsv");
    fs::write(&corrupt, rows.join("\n") + "\n").unwrap();
    let out = lean(
        &root,
        &scratch,
        &["--run", &oracle, corrupt.to_str().unwrap()],
    );
    let failed = !out.status.success();
    let diag = text(out);
    assert!(failed && diag.contains("history mismatch"), "{diag}");
    fs::write(scratch.join("corrupt.txt"), diag).unwrap();
    println!(
        "REJECTED corrupt_prefix_verdict\nSCRATCH {}",
        scratch.display()
    );
}
