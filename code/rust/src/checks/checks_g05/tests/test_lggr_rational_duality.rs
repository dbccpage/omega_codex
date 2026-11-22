//! C14: source/canonical runtime parity plus actual constructed-Q Lean execution.
use codex_check_common::recorded_path;
use codex_check_common::{repo_root, sha256_hex};
use num_traits::{Signed, Zero};
use omega_codex_kernels::po::lggr_l1 as target;
use std::{
    env, fs,
    path::Path,
    process::{Command, Output},
    time::{SystemTime, UNIX_EPOCH},
};
#[allow(dead_code)]
#[path = "../../../../../../dag/derivations/09_information/lggr_rational_duality/source/rust/linear.rs"]
mod source;
pub type Q = num_rational::BigRational;
pub fn q_from_json(v: &serde_json::Value) -> Result<Q, String> {
    use num_bigint::BigInt;
    use std::str::FromStr;
    match v {
        serde_json::Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                Ok(Q::from_integer(BigInt::from(i)))
            } else if let Some(u) = n.as_u64() {
                Ok(Q::from_integer(BigInt::from(u)))
            } else {
                Err(format!(
                    "non-integer JSON number {n}; use a rational string"
                ))
            }
        }
        serde_json::Value::String(s) => {
            let s = s.trim();
            if let Some((a, b)) = s.split_once('/') {
                let a = BigInt::from_str(a.trim()).map_err(|e| e.to_string())?;
                let b = BigInt::from_str(b.trim()).map_err(|e| e.to_string())?;
                if b == BigInt::from(0) {
                    return Err("zero denominator".into());
                }
                Ok(Q::new(a, b))
            } else {
                Ok(Q::from_integer(
                    BigInt::from_str(s).map_err(|e| e.to_string())?,
                ))
            }
        }
        _ => Err(format!("not an exact rational: {v}")),
    }
}

/// Integer shorthand for tests and kernels.
pub fn q(i: i64) -> Q {
    Q::from_integer(num_bigint::BigInt::from(i))
}
const LEAN_DIR: &str = "lean4/DerivationSources/09_information/lggr_rational_duality";
const INPUTS_SHA: &str = "a8983ffe1f3a2c119132a89105f7e17b406efd962af8f762ae25848e79ab697b";
fn verify_inputs() {
    let root = repo_root();
    let raw = fs::read_to_string(root.join("operations/cicd/receipts/derivation_source_layout/lggr_rational_duality_inputs.json"))
        .unwrap()
        .replace("\r\n", "\n");
    assert_eq!(
        sha256_hex(raw.as_bytes()),
        INPUTS_SHA,
        "bound source manifest"
    );
    let pins: serde_json::Value = serde_json::from_str(&raw).unwrap();
    for f in pins["files"].as_array().unwrap() {
        let p = f["path"].as_str().unwrap();
        let b = fs::read(recorded_path(&root, p)).unwrap();
        let b = if f["raw"] == true {
            b
        } else {
            String::from_utf8(b)
                .unwrap()
                .replace("\r\n", "\n")
                .into_bytes()
        };
        assert_eq!(sha256_hex(&b), f["sha256"].as_str().unwrap(), "{p}");
    }
}
fn rat(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}
struct Case {
    d: Vec<Vec<Q>>,
    h: Vec<Q>,
    w: Vec<Q>,
    x: Vec<Q>,
    z: Vec<Q>,
}
fn cases() -> Vec<Case> {
    let mut out = Vec::new();
    for a in -1..=1 {
        for b in -1..=1 {
            for t in -2i64..=2 {
                for margin in [0, 1] {
                    for h0 in -1..=1 {
                        for h1 in -1..=1 {
                            for choice in 0..3 {
                                for mode in 0..3 {
                                    let d = vec![
                                        vec![rat(a, 2), rat(b, 3)],
                                        vec![rat(a, 1), rat(2 * b, 3)],
                                    ];
                                    let h = vec![rat(h0, 2), rat(h1, 3)];
                                    let x = match choice {
                                        0 => vec![q(0), q(0)],
                                        1 => vec![rat(1, 3), rat(-1, 2)],
                                        _ => vec![q(2), q(-1)],
                                    };
                                    let mut w = vec![
                                        rat(t.abs(), 1) + rat(margin, 4),
                                        rat(t.abs(), 2) + rat(margin, 4),
                                    ];
                                    let mut z = vec![q(t), rat(-t, 2)];
                                    if mode == 1 {
                                        z[0] += rat(1, 7);
                                    }
                                    if mode == 2 {
                                        w[0] = rat(1, 8);
                                    }
                                    out.push(Case { d, h, w, x, z });
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    out.push(Case {
        d: vec![],
        h: vec![],
        w: vec![],
        x: vec![],
        z: vec![],
    });
    out.push(Case {
        d: vec![vec![], vec![]],
        h: vec![q(1), q(-1)],
        w: vec![q(1), q(1)],
        x: vec![],
        z: vec![q(1), q(-1)],
    });
    out.push(Case {
        d: vec![vec![rat(2, 3)]],
        h: vec![q(1)],
        w: vec![rat(3, 2)],
        x: vec![rat(3, 2)],
        z: vec![q(0)],
    });
    out.push(Case {
        d: vec![
            vec![q(-1), q(1), q(0)],
            vec![q(0), q(-1), q(1)],
            vec![q(-1), q(0), q(1)],
        ],
        h: vec![q(1); 3],
        w: vec![q(1); 3],
        x: vec![q(0), q(1), q(2)],
        z: vec![q(1), q(1), q(-1)],
    });
    out
}
fn fraction(v: &Q) -> String {
    format!("{}/{}", v.numer(), v.denom())
}
fn comparison_table() -> String {
    let mut text = String::new();
    let (mut valid_count, mut invalid_count, mut optimal_count, mut refusal_count) = (0, 0, 0, 0);
    for (id, c) in cases().into_iter().enumerate() {
        let m = c.d.len();
        let n = c.d.first().map_or(0, Vec::len);
        let mut upper = q(0);
        let mut lower = q(0);
        let mut valid = true;
        for i in 0..m {
            let mut predicted = q(0);
            for j in 0..n {
                predicted += &c.d[i][j] * &c.x[j];
            }
            upper += &c.w[i] * (&c.h[i] - predicted).abs();
            lower += &c.z[i] * &c.h[i];
            valid &= c.z[i].abs() <= c.w[i];
        }
        for j in 0..n {
            let mut column = q(0);
            for i in 0..m {
                column += &c.z[i] * &c.d[i][j];
            }
            valid &= column.is_zero();
        }
        let admissible = m > 0 && n > 0 && c.w.iter().all(|v| v.is_positive());
        let optimal = valid && lower == upper;
        let positive = valid && lower.is_positive();
        match (
            source::verify_l1(&c.d, &c.h, &c.w, &c.x, &c.z),
            target::verify_l1(&c.d, &c.h, &c.w, &c.x, &c.z),
        ) {
            (Ok(s), Ok(t)) => {
                assert!(admissible);
                assert_eq!(s.upper, upper);
                assert_eq!(t.upper, upper);
                assert_eq!(s.lower, valid.then_some(lower.clone()));
                assert_eq!(t.lower, s.lower);
                assert_eq!(s.repair_impossible, positive);
                assert_eq!(t.repair_impossible, positive);
                let status = if optimal {
                    "OptimalityVerified"
                } else if valid {
                    "LowerBoundVerified"
                } else {
                    "InvalidCertificate"
                };
                assert_eq!(format!("{:?}", s.status), status);
                assert_eq!(format!("{:?}", t.status), status);
            }
            (Err(s), Err(t)) => {
                assert!(!admissible);
                assert_eq!(s, t);
                refusal_count += 1;
            }
            _ => panic!("source/target admission disagreement"),
        }
        if valid {
            assert!(lower <= upper);
            valid_count += 1;
        } else {
            invalid_count += 1;
        }
        if optimal {
            optimal_count += 1;
        }
        text.push_str(&format!("{id} {m} {n}"));
        for v in
            c.d.iter()
                .flatten()
                .chain(&c.h)
                .chain(&c.w)
                .chain(&c.x)
                .chain(&c.z)
                .chain([&lower, &upper])
        {
            text.push(' ');
            text.push_str(&fraction(v));
        }
        text.push_str(&format!(" {valid} {positive} {optimal} {admissible}\n"));
    }
    assert_eq!(text.lines().count(), 7294);
    assert!(valid_count > 0 && invalid_count > 0 && optimal_count > 0 && refusal_count > 0);
    println!("RATIONAL_CASES 7294 valid={valid_count} invalid={invalid_count} zero_gap={optimal_count} refused={refusal_count} SHA256 {}",sha256_hex(text.as_bytes()));
    text
}
#[test]
fn runtime_parity_and_refusals() {
    verify_inputs();
    comparison_table();
    let bads = [
        Case {
            d: vec![vec![q(1)], vec![]],
            h: vec![q(1); 2],
            w: vec![q(1); 2],
            x: vec![q(1)],
            z: vec![q(0); 2],
        },
        Case {
            d: vec![vec![q(1)]],
            h: vec![],
            w: vec![q(1)],
            x: vec![q(0)],
            z: vec![q(0)],
        },
        Case {
            d: vec![vec![q(1)]],
            h: vec![q(1)],
            w: vec![q(-1)],
            x: vec![q(0)],
            z: vec![q(0)],
        },
    ];
    for c in bads {
        let a = source::verify_l1(&c.d, &c.h, &c.w, &c.x, &c.z).unwrap_err();
        let b = target::verify_l1(&c.d, &c.h, &c.w, &c.x, &c.z).unwrap_err();
        assert_eq!(a, b);
    }
    // Each feasibility hypothesis is necessary: accepting either witness would certify a false lower bound.
    for (d, x, z) in [(q(0), q(0), q(2)), (q(1), q(1), q(1))] {
        let matrix = vec![vec![d]];
        let h = vec![q(1)];
        let w = vec![q(1)];
        let potential = vec![x];
        let dual = vec![z.clone()];
        let checked = target::verify_l1(&matrix, &h, &w, &potential, &dual).unwrap();
        let original = source::verify_l1(&matrix, &h, &w, &potential, &dual).unwrap();
        assert_eq!(checked.status, target::L1Status::InvalidCertificate);
        assert_eq!(original.status, source::L1Status::InvalidCertificate);
        assert!(checked.upper < z);
        assert!(checked.lower.is_none());
    }
    println!("REJECTED_RUNTIME missing_box missing_annihilation");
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
fn native_rational_proof_and_comparison() {
    if env::var("OMEGA_TEST_LEAN_MUTATIONS").as_deref() != Ok("1") {
        eprintln!("skipped: set OMEGA_TEST_LEAN_MUTATIONS=1 for native rational proof and oracle");
        return;
    }
    verify_inputs();
    let root = repo_root();
    let scratch = root.join(".lake/lggr_rational_duality").join(format!(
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
                "WitnessedDifference.PathSum",
                "WitnessedDifference.LocalCalculus",
                "WitnessedDifference.ConstructiveRationalHost",
            ])
            .current_dir(&root)
            .output()
            .unwrap(),
        "canonical dependencies",
    );
    let src = root.join(LEAN_DIR).join("RationalDuality.lean");
    let obj = scratch.join("RationalDuality.olean");
    let proof = success(
        lean(
            &root,
            &scratch,
            &[
                "-R",
                LEAN_DIR,
                "-o",
                obj.to_str().unwrap(),
                src.to_str().unwrap(),
            ],
        ),
        "proof",
    );
    fs::write(scratch.join("proof.txt"), &proof).unwrap();
    let expected = [
        ("sum_mono", "[propext]"),
        ("term_bound", "[propext, Quot.sound]"),
        ("transpose_pairing", "[]"),
        ("matrix_annihilation", "[]"),
        ("weak_duality", "[propext, Quot.sound]"),
        ("zero_gap_optimal", "[propext, Quot.sound]"),
        ("positive_dual_obstructs_repair", "[propext]"),
        ("rational_weak_duality", "[propext, Quot.sound]"),
    ];
    for (name, axioms) in expected {
        let line = if axioms == "[]" {
            format!("'LggrRationalDuality.{name}' does not depend on any axioms")
        } else {
            format!("'LggrRationalDuality.{name}' depends on axioms: {axioms}")
        };
        assert!(proof.lines().any(|l| l == line), "{name}: {proof}");
    }
    assert!(!proof.contains("sorryAx"));
    println!("{proof}");
    let table = comparison_table();
    let table_path = scratch.join("comparison.tsv");
    fs::write(&table_path, &table).unwrap();
    let oracle = format!("{LEAN_DIR}/Oracle.lean");
    let run = success(
        lean(
            &root,
            &scratch,
            &["--run", &oracle, table_path.to_str().unwrap()],
        ),
        "oracle",
    );
    fs::write(scratch.join("oracle.txt"), &run).unwrap();
    assert!(run.contains("RATIONAL_DUALITY_VERIFIED 7294"));
    println!("{run}");
    let source_text = fs::read_to_string(&src).unwrap();
    for (name, before, after) in [
        (
            "residual_sign",
            "weight e*mag (h e-matvec vs D x e)",
            "weight e*mag (h e+matvec vs D x e)",
        ),
        (
            "term_box_weakened",
            "(box : mag z ≤ weight)",
            "(box : mag z ≤ weight+1)",
        ),
        (
            "zero_gap_weakened",
            "xstar = dot es z h)",
            "xstar = dot es z h+1)",
        ),
        (
            "nonpositive_obstruction",
            "(positive : 0 < dot es z h)",
            "(positive : 0 ≤ dot es z h)",
        ),
    ] {
        assert_eq!(source_text.matches(before).count(), 1);
        let p = scratch.join(format!("{name}.lean"));
        fs::write(&p, source_text.replacen(before, after, 1)).unwrap();
        let r = lean(&root, &scratch, &[p.to_str().unwrap()]);
        let failed = !r.status.success();
        let diagnostic = text(r);
        fs::write(scratch.join(format!("{name}.txt")), &diagnostic).unwrap();
        let low = diagnostic.to_lowercase();
        assert!(
            failed
                && diagnostic.contains("error:")
                && !low.contains("unknown identifier")
                && !low.contains("unknown module")
                && !low.contains("unexpected token"),
            "{name}: {diagnostic}"
        );
        println!("REJECTED {name}");
    }
    let mut parts: Vec<_> = table.lines().map(str::to_string).collect();
    let k = parts.len() - 1;
    let mut tokens: Vec<_> = parts[k].split_whitespace().map(str::to_string).collect();
    let at = tokens.len() - 6;
    tokens[at] = "99/1".into();
    parts[k] = tokens.join(" ");
    let corrupt = scratch.join("corrupt.tsv");
    fs::write(&corrupt, parts.join("\n") + "\n").unwrap();
    let result = lean(
        &root,
        &scratch,
        &["--run", &oracle, corrupt.to_str().unwrap()],
    );
    let failed = !result.status.success();
    let diagnostic = text(result);
    fs::write(scratch.join("corrupt.txt"), &diagnostic).unwrap();
    assert!(failed && diagnostic.contains("dual value"));
    println!("REJECTED corrupted_exact_dual_value");
    println!("SCRATCH {}", scratch.display());
}
