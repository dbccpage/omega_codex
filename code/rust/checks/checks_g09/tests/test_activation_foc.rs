//! DER-9126: original helper compatibility and an unconditional software-IEEE oracle.
use codex_check_common::recorded_path;
use checks_g09::activation_foc::{
    activation_density_foc, activation_density_foc_with_tolerance as evaluate, DEFAULT_TOLERANCE,
};
use codex_check_common::{repo_root, sha256_hex};
use serde_json::Value;
use std::{fs, process::Command};

const DIR: &str = "dag/derivations/09_information/der_9126/helper_port/";
const LEAN_DIR: &str = "lean4/DerivationSources/N09Information/Der9126/HelperPort/";

fn specification() -> Value {
    serde_json::from_slice(
        &fs::read(repo_root().join(format!("{DIR}case_specification.json"))).unwrap(),
    )
    .unwrap()
}
fn bits(v: &Value) -> u64 {
    v.as_str().unwrap().parse().unwrap()
}
fn cases() -> Vec<[u64; 5]> {
    let s = specification();
    let mut out: Vec<[u64; 5]> = s["named"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| std::array::from_fn(|i| bits(&r["bits"][i])))
        .collect();
    assert_eq!(out.len(), 14);
    let baseline = out[0];
    for slot in 0..5 {
        for p in s["probes"].as_array().unwrap() {
            let mut row = baseline;
            row[slot] = bits(p);
            out.push(row);
        }
    }
    let grid: Vec<_> = s["grid"].as_array().unwrap().iter().map(bits).collect();
    for &d in &grid {
        for &cp in &grid {
            for &dp in &grid {
                for &c in &grid {
                    out.push([d, cp, dp, c, DEFAULT_TOLERANCE.to_bits()]);
                }
            }
        }
    }
    assert_eq!(out.len(), 729);
    out
}
fn decision(xs: [u64; 5]) -> bool {
    let [d, cp, dp, c, t] = xs.map(f64::from_bits);
    evaluate(d, cp, dp, c, t)
}
fn table() -> String {
    cases()
        .into_iter()
        .enumerate()
        .map(|(i, xs)| {
            format!(
                "F2H {i} {} {}\n",
                xs.map(|x| x.to_string()).join(" "),
                u8::from(decision(xs))
            )
        })
        .collect()
}

#[test]
fn published_fixture_and_default_are_preserved() {
    let d = 0.2_f64;
    let c = 0.8_f64;
    let cp = 0.5_f64;
    let dp: f64 = 0.5 * (1.0 - 0.2) / 0.8;
    assert_eq!(DEFAULT_TOLERANCE.to_bits(), 0x3f1a36e2eb1c432d);
    assert_eq!(dp.to_bits(), 0.5_f64.to_bits());
    assert!(activation_density_foc(d, cp, dp, c));
    assert!(!activation_density_foc(d, cp, 10.0, c));
    assert_eq!(
        cases()[0],
        [d, cp, dp, c, DEFAULT_TOLERANCE].map(f64::to_bits)
    );
    assert_eq!(
        cases()[1],
        [d, cp, 10.0, c, DEFAULT_TOLERANCE].map(f64::to_bits)
    );
    for xs in cases() {
        let [d, cp, dp, c, _] = xs.map(f64::from_bits);
        assert_eq!(
            activation_density_foc(d, cp, dp, c),
            evaluate(d, cp, dp, c, DEFAULT_TOLERANCE)
        );
    }
}

#[test]
fn strict_boundaries_nonfinite_and_separate_rounding_remain_literal() {
    let t = DEFAULT_TOLERANCE;
    let below = f64::from_bits(t.to_bits() - 1);
    let above = f64::from_bits(t.to_bits() + 1);
    for sign in [-1.0, 1.0] {
        assert!(evaluate(0.0, sign * below, 0.0, 0.0, t));
        assert!(!evaluate(0.0, sign * t, 0.0, 0.0, t));
        assert!(!evaluate(0.0, sign * above, 0.0, 0.0, t));
    }
    for t in [0.0, -0.0, -DEFAULT_TOLERANCE, f64::NAN, f64::NEG_INFINITY] {
        assert!(!evaluate(0.0, 0.0, 0.0, 0.0, t));
    }
    assert!(evaluate(0.0, 1.0, 0.0, 0.0, f64::INFINITY));
    assert!(!evaluate(0.0, f64::INFINITY, 0.0, 0.0, f64::INFINITY));
    for slot in 0..5 {
        let mut x = [0.2, 0.5, 0.5, 0.8, DEFAULT_TOLERANCE];
        x[slot] = f64::NAN;
        assert!(!evaluate(x[0], x[1], x[2], x[3], x[4]));
    }
    // The source has no [0,1] admission guard.
    assert!(evaluate(-1.0, 1.0, 2.0, 1.0, t));
    // Exact cancellation can be lost to overflow; this is not a real equality test.
    assert!(!evaluate(-1.0, f64::MAX, f64::MAX, 2.0, t));
    // A fused multiply-add changes this source decision.
    let [d, cp, dp, c, t] = cases()[13].map(f64::from_bits);
    assert!(evaluate(d, cp, dp, c, t));
    assert!(cp.mul_add(1.0 - d, -(c * dp)).abs() >= t);
}

#[test]
fn eight_semantic_alternatives_have_counterexamples() {
    type Alternative = (&'static str, fn([f64; 5]) -> bool);
    let alternatives: [Alternative; 8] = [
        ("nonstrict", |[d, cp, dp, c, t]| {
            (cp * (1.0 - d) - c * dp).abs() <= t
        }),
        ("missing_abs", |[d, cp, dp, c, t]| {
            cp * (1.0 - d) - c * dp < t
        }),
        ("plus_cost", |[d, cp, dp, c, t]| {
            (cp * (1.0 - d) + c * dp).abs() < t
        }),
        ("missing_capability", |[d, cp, dp, _, t]| {
            (cp * (1.0 - d) - dp).abs() < t
        }),
        ("fused", |[d, cp, dp, c, t]| {
            cp.mul_add(1.0 - d, -(c * dp)).abs() < t
        }),
        ("exact_only", |[d, cp, dp, c, t]| {
            cp * (1.0 - d) == c * dp && t > 0.0
        }),
        ("finite_guard", |x| {
            x.iter().all(|v| v.is_finite()) && evaluate(x[0], x[1], x[2], x[3], x[4])
        }),
        ("changed_tolerance", |[d, cp, dp, c, _]| {
            (cp * (1.0 - d) - c * dp).abs() < 1e-3
        }),
    ];
    for (name, alternative) in alternatives {
        assert!(
            cases()
                .iter()
                .any(|&x| decision(x) != alternative(x.map(f64::from_bits))),
            "{name}"
        );
    }
}

#[test]
fn actual_lean_software_model_and_table_corruptions() {
    let root = repo_root();
    let build = Command::new("lake")
        .args(["build", "WitnessedDifference.ActivationScore"])
        .current_dir(&root)
        .output()
        .expect("pinned lake");
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let work = root
        .join(".lake")
        .join(format!("f2-helper-{}.tsv", std::process::id()));
    let run = |text: &str| {
        fs::write(&work, text).unwrap();
        let out = Command::new("lake")
            .args(["env", "lean", "--run"])
            .arg(format!("{LEAN_DIR}HelperOracle.lean"))
            .arg(&work)
            .current_dir(&root)
            .output()
            .unwrap();
        (
            out.status.success(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            ),
        )
    };
    let good = table();
    let result = run(&good);
    assert!(result.0, "{}", result.1);
    assert_eq!(
        result.1.trim(),
        "F2 HELPER VERIFIED: 729 software binary64 decisions; 3 exact rational source values"
    );
    let rows: Vec<_> = good.lines().map(str::to_owned).collect();
    let mut corruptions = Vec::new();
    // Identity, index, each of five input bit strings and the Boolean verdict.
    for column in 0..8 {
        let mut changed = rows.clone();
        let mut fields: Vec<_> = changed[0].split(' ').map(str::to_owned).collect();
        fields[column] = if column == 7 {
            "0".into()
        } else {
            "999".into()
        };
        changed[0] = fields.join(" ");
        corruptions.push(changed.join("\n") + "\n");
    }
    corruptions.push(rows[..728].join("\n") + "\n");
    let mut swapped = rows.clone();
    swapped.swap(0, 1);
    corruptions.push(swapped.join("\n") + "\n");
    let mut duplicated = rows.clone();
    duplicated[1] = duplicated[0].clone();
    corruptions.push(duplicated.join("\n") + "\n");
    corruptions.push(good.trim_end().to_owned());
    corruptions.push(good.clone() + "\n");
    corruptions.push(good.replacen("F2H 0 ", "F2H 00 ", 1));
    corruptions.push(good.replacen(" 1\n", " true\n", 1));
    assert_eq!(corruptions.len(), 15);
    for (i, bad) in corruptions.iter().enumerate() {
        let result = run(bad);
        assert!(
            !result.0 && result.1.contains("f2-helper:"),
            "corruption {i}: {}",
            result.1
        );
    }
    fs::write(&work, &good).unwrap();
    let fixture = root.join(format!("{DIR}comparison.tsv"));
    if std::env::var("OMEGA_F2_HELPER_RECORD").as_deref() == Ok("1") {
        assert!(
            !fixture.exists(),
            "refuse to replace prior fixture evidence"
        );
        fs::write(&fixture, &good).unwrap();
    }
    assert_eq!(fs::read_to_string(fixture).unwrap(), good);
}

#[test]
fn source_and_check_inputs_match_custody() {
    let root = repo_root();
    let custody: Value =
        serde_json::from_slice(&fs::read(root.join("anomalon/omega_engine/operations/operations/cicd/receipts/hypothesis_h_review/lggr_relocation/activation_foc_source_custody.json")).unwrap())
            .unwrap();
    for item in custody["inputs"].as_array().unwrap() {
        let p = item["path"].as_str().unwrap();
        assert_eq!(
            sha256_hex(&fs::read(recorded_path(&root, p)).unwrap()),
            item["sha256"].as_str().unwrap(),
            "{p}"
        );
    }
    assert_eq!(custody["complete_f2_import"], false);
    assert_eq!(custody["lggr_deletion_eligible"], false);
    let source = fs::read_to_string(root.join(custody["source_helper"].as_str().unwrap())).unwrap();
    for fragment in [
        "tol: float = 1e-4",
        "lhs = cost_deriv * (1.0 - d_val)",
        "rhs = cost_val * defect_deriv",
        "return abs(lhs - rhs) < tol",
    ] {
        assert!(
            source.contains(fragment),
            "missing source operation: {fragment}"
        );
    }
}
