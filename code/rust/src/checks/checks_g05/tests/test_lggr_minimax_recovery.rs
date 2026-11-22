//! DER-219 transport: actual proof replay, exact oracles and source-runtime parity.
use codex_check_common::recorded_path;
use codex_check_common::{repo_root, sha256_hex};
use num_rational::BigRational as Q;
use num_traits::{Signed, ToPrimitive, Zero};
use omega_codex_kernels::spine::information::lggr_minimax as target;
use std::{
    env, fs,
    path::Path,
    process::{Command, Output},
    time::{SystemTime, UNIX_EPOCH},
};
#[allow(dead_code)]
#[rustfmt::skip]
#[path = "../../../../../../dag/derivations/09_information/lggr_minimax_recovery/source/rust/minimax.rs"]
mod source;
const LEAN_DIR: &str = "lean4/DerivationSources/09_information/lggr_minimax_recovery";
const INPUTS_SHA: &str = "07db915c67b6f8fb589a45b62c8ff5a23781f4b7906fdca80c812ae1b1a86a7b";
fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}
fn fraction(v: &Q) -> String {
    format!("{}/{}", v.numer(), v.denom())
}
fn verify_inputs() {
    let root = repo_root();
    let raw = fs::read_to_string(root.join("operations/cicd/receipts/derivation_source_layout/lggr_minimax_recovery_inputs.json"))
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
fn tables() -> Vec<Vec<(i64, Q)>> {
    let mut out = vec![];
    for n in 0..=3u32 {
        for p in 0..(1u32 << n) {
            for f in 0..5u32.pow(n) {
                let t: Vec<_> = (0..n)
                    .map(|i| {
                        (
                            ((p >> i) & 1) as i64,
                            q((f / 5u32.pow(i) % 5) as i64 - 2, 1),
                        )
                    })
                    .collect();
                out.push(t.clone());
                if n == 3 {
                    out.push(
                        t.into_iter()
                            .enumerate()
                            .map(|(i, (r, v))| (r, v / q([2, 3, 5][i], 1)))
                            .collect(),
                    );
                }
            }
        }
    }
    // Repeated occurrences, translated labels and degenerate fibres are covered
    // by the separate boundary test; this table uses reports 0 and 1 for Lean.
    let denominator: num_bigint::BigInt = num_bigint::BigInt::from(1u8) << 100;
    out.push(vec![
        (0, Q::new(1.into(), denominator.clone())),
        (0, Q::new(3.into(), denominator)),
    ]);
    out.push(vec![
        (0, q(-1, 2)),
        (0, q(5, 3)),
        (1, q(2, 7)),
        (0, q(-1, 2)),
    ]);
    out
}
fn worst(table: &[(i64, Q)], g: impl Fn(i64) -> Q) -> Q {
    table
        .iter()
        .map(|(p, f)| (f - g(*p)).abs())
        .max()
        .unwrap_or_else(Q::zero)
}
fn comparison_table() -> String {
    let mut lines = String::new();
    let mut predictions = 0;
    let choices = [q(-3, 1), q(-1, 2), q(0, 1), q(1, 3), q(3, 1)];
    for (id, t) in tables().into_iter().enumerate() {
        let got = target::rational_minimax(&t).unwrap();
        // Independent pairwise diameter; no reuse of the extrema implementation.
        let w = t
            .iter()
            .flat_map(|(p, a)| {
                t.iter()
                    .filter(move |(r, _)| r == p)
                    .map(move |(_, b)| (b - a).abs())
            })
            .max()
            .unwrap_or_else(Q::zero);
        assert_eq!(got.width, w);
        assert_eq!(got.radius, &w / q(2, 1));
        assert_eq!(got.midpoint_error, got.radius);
        assert_eq!(worst(&t, |p| got.midpoint[&p].clone()), got.radius);
        let scaled: Vec<_> = t
            .iter()
            .map(|(p, f)| {
                (
                    *p,
                    (f * Q::from_integer(got.scale.clone()))
                        .to_integer()
                        .to_i64()
                        .unwrap(),
                )
            })
            .collect();
        assert_eq!(
            q(source::doubled_floor(&scaled), 1) / Q::from_integer(got.scale.clone()),
            got.width
        );
        assert_eq!(
            source::midpoint_doubled_error(&scaled),
            source::doubled_floor(&scaled)
        );
        for a in &choices {
            for b in &choices {
                assert!(worst(&t, |p| if p == 0 { a.clone() } else { b.clone() }) >= got.radius);
                predictions += 1;
            }
        }
        for a in -3..=3 {
            for b in -3..=3 {
                let expected = worst(
                    &scaled
                        .iter()
                        .map(|(p, f)| (*p, q(*f, 1)))
                        .collect::<Vec<_>>(),
                    |p| q(if p == 0 { a } else { b }, 1),
                ) * q(2, 1);
                assert_eq!(
                    q(
                        source::worst_doubled_error(&scaled, |p| if p == 0 { a } else { b }),
                        1
                    ),
                    expected
                );
            }
        }
        let g0 = &choices[id % choices.len()];
        let g1 = &choices[(id + 2) % choices.len()];
        let ge = worst(&t, |p| if p == 0 { g0.clone() } else { g1.clone() });
        let mut fields = vec![id.to_string(), t.len().to_string()];
        for (p, v) in &t {
            fields.push(p.to_string());
            fields.push(fraction(v));
        }
        for v in [g0, g1, &got.width, &got.radius, &ge] {
            fields.push(fraction(v));
        }
        for (p, _) in &t {
            fields.push(fraction(&got.midpoint[p]));
        }
        lines.push_str(&fields.join(" "));
        lines.push('\n');
    }
    println!("TABLES {} RATIONAL_DECODERS {predictions}", tables().len());
    lines
}
#[test]
fn runtime_correspondence_and_boundaries() {
    verify_inputs();
    comparison_table();
    for a in -5i64..=5 {
        for b in a..=5 {
            let (mid, r) = target::integer_two_point(a, b).unwrap();
            let best = (a - 3..=b + 3)
                .map(|z| (a - z).abs().max((b - z).abs()))
                .min()
                .unwrap();
            assert_eq!(r, best as u64);
            assert_eq!((a - mid).abs().max((b - mid).abs()), best);
        }
    }
    assert_eq!(target::integer_two_point(0, 1), Some((0, 1)));
    assert_eq!(target::integer_two_point(-2, -1), Some((-2, 1)));
    assert_eq!(
        target::integer_two_point(i64::MIN, i64::MAX),
        Some((-1, 1u64 << 63))
    );
    assert_eq!(target::integer_two_point(1, 0), None);
    use target::MinimaxError::*;
    assert_eq!(
        target::rational_minimax(&[(0, Q::from_integer(num_bigint::BigInt::from(1u8) << 70))]),
        Err(ScaledTargetOutsideI64)
    );
    assert_eq!(
        target::rational_minimax(&[(0, q(i64::MIN, 1)), (0, q(i64::MAX, 1))]),
        Err(WidthOverflow)
    );
    assert_eq!(
        target::rational_minimax(&[(0, q(i64::MAX, 1))]),
        Err(MidpointOverflow)
    );
    assert_eq!(
        target::rational_minimax(&[(0, q(-1, 1)), (0, q(i64::MAX / 2 + 1, 1))]),
        Err(ErrorOverflow)
    );
    assert_eq!(
        target::rational_minimax(&[(0, q(i64::MIN, 1)), (0, q(-1, 1))]),
        Err(MidpointOverflow)
    );
    let t = vec![
        (-9, q(-1, 2)),
        (-9, q(5, 3)),
        (i64::MAX, q(2, 7)),
        (-9, q(-1, 2)),
    ];
    let got = target::rational_minimax(&t).unwrap();
    assert_eq!(got.radius, q(13, 12));
    assert_eq!(got.midpoint[&-9], q(7, 12));
    assert_eq!(got.midpoint[&i64::MAX], q(2, 7));
    assert!(!got.midpoint.contains_key(&0));
    // Semantic controls: all three shortcuts produce false results on this fibre.
    let t = vec![(0, q(0, 1)), (0, q(1, 1))];
    let got = target::rational_minimax(&t).unwrap();
    assert_ne!(got.radius, q(0, 1)); // integer truncation cannot give rational radius
    assert!(worst(&t, |_| q(0, 1)) > got.radius); // lower endpoint is not a midpoint
    let state_aware_error = t.iter().map(|(_, f)| (f - f).abs()).max().unwrap();
    assert!(state_aware_error < got.radius); // report-only is essential
    println!("INTEGER_CASES 66 OVERFLOW_REFUSALS 5 SEMANTIC_CONTROLS 3");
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
fn native_proofs_source_bridges_and_rational_oracle() {
    if env::var("OMEGA_TEST_LEAN_MUTATIONS").as_deref() != Ok("1") {
        eprintln!("skipped: set OMEGA_TEST_LEAN_MUTATIONS=1");
        return;
    }
    verify_inputs();
    let root = repo_root();
    let scratch = root.join(".lake/lggr_minimax_recovery").join(format!(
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
            .args([
                "build",
                "WitnessedDifference.DecoderMinimax",
                "WitnessedDifference.ConstructiveRationalHost",
                "WitnessedDifference.LocalCalculus",
            ])
            .current_dir(&root)
            .output()
            .unwrap(),
        "canonical dependencies",
    );
    let source_dir = "dag/derivations/09_information/lggr_collision_recovery/source/lean4";
    for (dir, module) in [
        (source_dir, "LggrVII"),
        (source_dir, "LggrVIII"),
        (LEAN_DIR, "MinimaxRecovery"),
        (LEAN_DIR, "SourceBridge"),
    ] {
        let src = format!("{dir}/{module}.lean");
        let obj = scratch.join(format!("{module}.olean"));
        let output = success(
            lean(
                &root,
                &scratch,
                &["-R", dir, "-o", obj.to_str().unwrap(), &src],
            ),
            module,
        );
        assert!(
            !output.contains("sorryAx") && !output.contains("Classical.choice"),
            "{module}: {output}"
        );
        if module == "MinimaxRecovery" {
            for name in [
                "rational_scale",
                "finite_common_scale",
                "integer_pair_floor",
                "integer_optimum_is_ceiling",
                "minimax_of_scale",
                "rational_minimax",
                "odd_sum_integer_gap",
                "integer_decoder_bound",
            ] {
                assert!(
                    output.lines().any(|l| l
                        == format!(
                            "'LggrMinimaxRecovery.{name}' depends on axioms: [propext, Quot.sound]"
                        )),
                    "{name}: {output}"
                );
            }
        }
        if module == "SourceBridge" {
            for name in [
                "source_two_point",
                "even_midpoint_attains",
                "source_streaming",
            ] {
                assert!(
                    output.lines().any(|l| l
                        == format!(
                            "'LggrMinimaxRecovery.{name}' depends on axioms: [propext, Quot.sound]"
                        )),
                    "missing axiom report {name}"
                );
            }
        }
        fs::write(scratch.join(format!("{module}.txt")), &output).unwrap();
        println!("{output}");
    }
    let table = comparison_table();
    let path = scratch.join("comparison.tsv");
    fs::write(&path, &table).unwrap();
    let oracle = format!("{LEAN_DIR}/Oracle.lean");
    let output = success(
        lean(&root, &scratch, &["--run", &oracle, path.to_str().unwrap()]),
        "oracle",
    );
    assert!(output.contains("RATIONAL_MINIMAX_VERIFIED 2113"));
    fs::write(scratch.join("oracle.txt"), &output).unwrap();
    println!("{output}");
    let src = fs::read_to_string(root.join(LEAN_DIR).join("MinimaxRecovery.lean")).unwrap();
    for (name, before, after) in [
        ("integer_floor_for_ceiling", "(b-a+1)/2", "(b-a)/2"),
        (
            "quarter_radius",
            "attains : ErrorBound p f hs g (half w)",
            "attains : ErrorBound p f hs g (half (half w))",
        ),
        (
            "double_lower_bound",
            "ErrorBound p f hs g' e → half w ≤ e",
            "ErrorBound p f hs g' e → w ≤ e",
        ),
        (
            "midpoint_sign",
            "half (a+b)+half (b-a) = b",
            "half (a-b)+half (b-a) = b",
        ),
    ] {
        assert!(src.contains(before));
        let mutant = scratch.join(format!("{name}.lean"));
        fs::write(&mutant, src.replace(before, after)).unwrap();
        let out = lean(&root, &scratch, &[mutant.to_str().unwrap()]);
        let failed = !out.status.success();
        let diagnostic = text(out);
        let lower = diagnostic.to_lowercase();
        assert!(
            failed
                && diagnostic.contains("error:")
                && !lower.contains("unknown identifier")
                && !lower.contains("unknown module")
                && !lower.contains("unexpected token"),
            "{name}: {diagnostic}"
        );
        fs::write(scratch.join(format!("{name}.txt")), diagnostic).unwrap();
        println!("REJECTED {name}");
    }
    let mut rows: Vec<_> = table.lines().map(str::to_string).collect();
    let mut first: Vec<_> = rows[0].split_whitespace().map(str::to_string).collect();
    first[4] = "1/1".into();
    rows[0] = first.join(" ");
    let corrupt = scratch.join("corrupt.tsv");
    fs::write(&corrupt, rows.join("\n") + "\n").unwrap();
    let out = lean(
        &root,
        &scratch,
        &["--run", &oracle, corrupt.to_str().unwrap()],
    );
    let failed = !out.status.success();
    let diagnostic = text(out);
    assert!(failed && diagnostic.contains("maximal gap"));
    fs::write(scratch.join("corrupt.txt"), diagnostic).unwrap();
    println!(
        "REJECTED corrupt_maximal_gap\nSCRATCH {}",
        scratch.display()
    );
}
