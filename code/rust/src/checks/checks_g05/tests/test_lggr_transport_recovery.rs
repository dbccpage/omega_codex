//! C19/C20: reuse canonical rational matrix operations and byte-preserved source.
use codex_check_common::recorded_path;
use codex_check_common::{repo_root, sha256_hex};
use num_traits::{One, Zero};
use omega_codex_kernels::{spine::succession::prefix_endpoint, wdp::linalg};
use serde_json::Value;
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
// Test-only admission of integer fixtures. No claim to recover the full JSON CLI.
pub fn q_from_json(v: &Value) -> Result<Q, String> {
    v.as_i64()
        .map(q)
        .ok_or_else(|| "integer fixture required".into())
}
#[allow(dead_code)]
#[rustfmt::skip]
#[path="../../../../../../dag/derivations/06_wdp/lggr_transport_recovery/source/rust/linear.rs"]
mod linear;
#[allow(dead_code)]
#[rustfmt::skip]
#[path="../../../../../../dag/derivations/06_wdp/lggr_transport_recovery/source/rust/transport.rs"]
mod source;
use linear::Matrix;
const DIR: &str = "dag/derivations/06_wdp/lggr_transport_recovery";
const LEAN_DIR: &str = "lean4/DerivationSources/06_wdp/lggr_transport_recovery";
const INPUTS_SHA: &str = "d5d3c1444852432e8e5b8cd4980e953d888f64279ecf1bf5163eb502b44a858b";

fn verify_inputs() {
    let root = repo_root();
    let raw = fs::read_to_string(root.join("operations/cicd/receipts/derivation_source_layout/lggr_transport_recovery_inputs.json"))
        .unwrap()
        .replace("\r\n", "\n");
    assert_eq!(sha256_hex(raw.as_bytes()), INPUTS_SHA, "manifest binding");
    let pins: Value = serde_json::from_str(&raw).unwrap();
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
fn shape(a: &Matrix) -> Option<(usize, usize)> {
    let cols = a.first()?.len();
    (cols > 0 && a.iter().all(|r| r.len() == cols)).then_some((a.len(), cols))
}
fn identity(n: usize) -> Matrix {
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| if i == j { Q::one() } else { Q::zero() })
                .collect()
        })
        .collect()
}
// Verification adapter only. All multiplication and rank use existing Omega kernels.
fn canonical(
    ds: &Matrix,
    dt: &Matrix,
    f0: &Matrix,
    f1: &Matrix,
    g: Option<(&Matrix, &Matrix)>,
) -> &'static str {
    let (Some((ms, ns)), Some((mt, nt))) = (shape(ds), shape(dt)) else {
        return "invalid";
    };
    if shape(f0) != Some((nt, ns)) || shape(f1) != Some((mt, ms)) {
        return "invalid";
    }
    if let Some((g0, g1)) = g {
        if shape(g0) != Some((ns, nt)) || shape(g1) != Some((ms, mt)) {
            return "invalid";
        }
    }
    if linalg::matmul(f1, ds) != linalg::matmul(dt, f0) {
        return "invalid";
    }
    let Some((g0, g1)) = g else {
        return "commuting";
    };
    if linalg::matmul(g1, dt) == linalg::matmul(ds, g0)
        && linalg::matmul(g0, f0) == identity(ns)
        && linalg::matmul(g1, f1) == identity(ms)
    {
        "retraction"
    } else {
        "rejected"
    }
}
fn source_status(s: source::TransportStatus) -> &'static str {
    use source::TransportStatus::*;
    match s {
        InvalidTransport => "invalid",
        CommutingTransportVerified => "commuting",
        RetractionVerified => "retraction",
        RetractionRejected => "rejected",
    }
}
fn parity(
    ds: &Matrix,
    dt: &Matrix,
    f0: &Matrix,
    f1: &Matrix,
    g: Option<(&Matrix, &Matrix)>,
) -> &'static str {
    let s = canonical(ds, dt, f0, f1, g);
    assert_eq!(
        s,
        source_status(source::verify_transport(ds, dt, f0, f1, g))
    );
    s
}
fn scalar(v: Q) -> Matrix {
    vec![vec![v]]
}
fn table() -> String {
    let mut rows = String::new();
    let mut count = 0;
    for a in -1..=1 {
        for b in -1..=1 {
            for c in -1..=1 {
                for d in -1..=1 {
                    for e in -1..=1 {
                        for f in -1..=1 {
                            let m = [a, b, c, d, e, f].map(|n| scalar(q(n)));
                            for has_g in [false, true] {
                                let g = has_g.then_some((&m[4], &m[5]));
                                let s = parity(&m[0], &m[1], &m[2], &m[3], g);
                                rows.push_str(&format!("S {a} {b} {c} {d} {e} {f} {has_g} {s}\n"));
                                count += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    for a in -2..=2 {
        for b in -2..=2 {
            for c in -2..=2 {
                let exact = prefix_endpoint::tri_exact((a, b, c));
                let image = prefix_endpoint::chord_drop((a, b, c));
                let ds = vec![
                    vec![q(-1), q(1), q(0)],
                    vec![q(0), q(-1), q(1)],
                    vec![q(-1), q(0), q(1)],
                ];
                assert_eq!(
                    exact,
                    linear::solve_exact(&ds, &[q(a), q(b), q(c)])
                        .unwrap()
                        .is_some()
                );
                rows.push_str(&format!("T {a} {b} {c} {exact} {} {}\n", image.0, image.1));
                count += 1;
            }
        }
    }
    assert_eq!(count, 1583);
    rows
}
fn fixture(name: &str) -> Value {
    serde_json::from_slice(
        &fs::read(repo_root().join(DIR).join("source/examples").join(name)).unwrap(),
    )
    .unwrap()
}
fn matrices(v: &Value) -> [Matrix; 4] {
    ["D_source", "D_target", "F0", "F1"].map(|k| linear::matrix_from_json(&v[k]).unwrap())
}

#[test]
fn original_fixtures_rationals_and_refusals() {
    verify_inputs();
    table();
    let v = fixture("faithful_transport.json");
    let [ds, dt, f0, f1] = matrices(&v);
    let g0 = linear::matrix_from_json(&v["G0"]).unwrap();
    let g1 = linear::matrix_from_json(&v["G1"]).unwrap();
    assert_eq!(parity(&ds, &dt, &f0, &f1, Some((&g0, &g1))), "retraction");
    let v = fixture("lossy_transport.json");
    let [ls, lt, l0, l1] = matrices(&v);
    assert_eq!(v["require_reflection"], true);
    assert_eq!(parity(&ls, &lt, &l0, &l1, None), "commuting");
    assert!(!source::admits_left_inverse(&l1).unwrap());
    assert!(linalg::rank(&l1) < l1[0].len());
    // The published lossy JSON is a zero projection, not the separate chord drop.
    let drop = vec![vec![q(1), q(0), q(0)], vec![q(0), q(1), q(0)]];
    let chain = ds[..2].to_vec();
    assert_eq!(parity(&ds, &chain, &identity(3), &drop, None), "commuting");
    assert!(!source::admits_left_inverse(&drop).unwrap());
    assert_eq!(linalg::rank(&drop), 2);
    assert!(linear::solve_exact(&ds, &[q(1), q(1), q(2)])
        .unwrap()
        .is_some());
    assert!(linear::solve_exact(&ds, &[q(1), q(1), q(1)])
        .unwrap()
        .is_none());
    for h in [[1, 1, 1], [1, 1, 2]] {
        let col: Matrix = h.iter().map(|&x| vec![q(x)]).collect();
        assert_eq!(linalg::matmul(&drop, &col), vec![vec![q(1)], vec![q(1)]]);
    }
    // All coefficients are genuinely rational, including negative denominators.
    let mut rational_cases = 0;
    for a in -1..=1 {
        for b in -1..=1 {
            for c in -1..=1 {
                for d in -1..=1 {
                    for e in -1..=1 {
                        for f in -1..=1 {
                            let m = [a, b, c, d, e, f].map(|n| scalar(Q::new(n.into(), 2.into())));
                            for has_g in [false, true] {
                                parity(&m[0], &m[1], &m[2], &m[3], has_g.then_some((&m[4], &m[5])));
                                rational_cases += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    // Rational conjugation: F0=F1=t, G0=G1=1/t, Ds=Dt=s.
    for n in [-3, -1, 1, 3] {
        for den in [-5, 2] {
            let t = Q::new(n.into(), den.into());
            let inv = t.recip();
            let s = scalar(Q::new(7.into(), 3.into()));
            assert_eq!(
                parity(
                    &s,
                    &s,
                    &scalar(t.clone()),
                    &scalar(t),
                    Some((&scalar(inv.clone()), &scalar(inv)))
                ),
                "retraction"
            );
        }
    }
    // Rectangular non-square split inclusion; explicit target repairs pull back.
    let ds = scalar(q(2));
    let dt = identity(2);
    let f0 = vec![vec![q(2)], vec![q(0)]];
    let f1 = vec![vec![q(1)], vec![q(0)]];
    let g0 = vec![vec![Q::new(1.into(), 2.into()), q(0)]];
    let g1 = vec![vec![q(1), q(0)]];
    assert_eq!(parity(&ds, &dt, &f0, &f1, Some((&g0, &g1))), "retraction");
    for h in -3..=3 {
        let y = vec![vec![q(h)], vec![q(0)]];
        assert_eq!(linalg::matmul(&ds, &linalg::matmul(&g0, &y)), scalar(q(h)));
    }
    // Rank parity on rational rectangular matrices, including singular ones.
    let mut rank_cases = 0;
    for (rows, cols) in [(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2)] {
        for mut code in 0..3usize.pow((rows * cols) as u32) {
            let mut m = vec![vec![q(0); cols]; rows];
            for row in &mut m {
                for value in row {
                    *value = Q::new(((code % 3) as i64 - 1).into(), 2.into());
                    code /= 3;
                }
            }
            assert_eq!(linalg::rank(&m), linear::rank(&m).unwrap());
            assert_eq!(
                linalg::rank(&m) == cols,
                source::admits_left_inverse(&m).unwrap()
            );
            rank_cases += 1;
        }
    }
    assert_eq!(rank_cases, 1560);
    // Isolate each missing law on valid-shape data.
    let z = scalar(q(0));
    let one = scalar(q(1));
    let two = scalar(q(2));
    assert_eq!(
        parity(&one, &one, &one, &two, Some((&one, &one))),
        "invalid"
    );
    let embed = vec![vec![q(1)], vec![q(0)]];
    let back = vec![vec![q(1), q(1)]];
    let target = vec![vec![q(0), q(0)], vec![q(0), q(1)]];
    assert_eq!(linalg::matmul(&back, &embed), one);
    assert_eq!(linalg::matmul(&embed, &z), linalg::matmul(&target, &embed));
    assert_ne!(linalg::matmul(&back, &target), linalg::matmul(&z, &back));
    assert_eq!(
        parity(&z, &target, &embed, &embed, Some((&back, &back))),
        "rejected"
    );
    assert_eq!(parity(&z, &z, &one, &one, Some((&z, &one))), "rejected");
    assert_eq!(parity(&z, &z, &one, &one, Some((&one, &z))), "rejected");
    let bads = [
        vec![],
        vec![vec![]],
        vec![vec![q(0)], vec![q(0), q(1)]],
        identity(2),
    ];
    let mut invalid = 0;
    for bad in &bads {
        for at in 0..6 {
            let mut m = vec![one.clone(); 6];
            m[at] = bad.clone();
            assert_eq!(
                parity(&m[0], &m[1], &m[2], &m[3], Some((&m[4], &m[5]))),
                "invalid"
            );
            invalid += 1;
        }
    }
    assert_eq!(rational_cases, 1458);
    assert_eq!(invalid, 24);
    println!("TRANSPORT_CASES 1458 TRIANGLE_CASES 125 RATIONAL_CASES {rational_cases} RANK_CASES {rank_cases} ORIGINAL_FIXTURES 2 SHAPE_REFUSALS {invalid} LAW_REFUSALS 4 RECTANGULAR_REPAIRS 7");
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
fn native_transport_proofs_oracle_and_mutants() {
    if env::var("OMEGA_TEST_LEAN_MUTATIONS").as_deref() != Ok("1") {
        eprintln!("skipped: set OMEGA_TEST_LEAN_MUTATIONS=1");
        return;
    }
    verify_inputs();
    let root = repo_root();
    let scratch = root.join(".lake/lggr_transport_recovery").join(format!(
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
                "WitnessedDifference.CochainTransport",
                "WitnessedDifference.PrefixEndpointAdmissibility",
            ])
            .current_dir(&root)
            .output()
            .unwrap(),
        "canonical dependencies",
    );
    let srcdir = "lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4";
    for (dir, module) in [
        (srcdir, "LggrVII"),
        (srcdir, "LggrVIII"),
        (LEAN_DIR, "TransportRecovery"),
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
        if module == "TransportRecovery" {
            for (name, ax) in [
                ("recover_retraction", "does not depend on any axioms"),
                ("recover_streaming", "does not depend on any axioms"),
                ("recover_noninjective", "depends on axioms: [propext]"),
                (
                    "recover_exactness_collision",
                    "depends on axioms: [propext, Quot.sound]",
                ),
                ("noninjective_can_reflect", "depends on axioms: [propext]"),
            ] {
                assert!(
                    out.lines()
                        .any(|l| l == format!("'LggrTransportRecovery.{name}' {ax}")),
                    "{out}"
                );
            }
        }
        fs::write(scratch.join(format!("{module}.txt")), &out).unwrap();
        println!("{out}");
    }
    let types = success(
        lean(&root, &scratch, &[&format!("{LEAN_DIR}/Statements.lean")]),
        "actual statements",
    );
    fs::write(scratch.join("statements.txt"), types).unwrap();
    let table = table();
    let path = scratch.join("comparison.tsv");
    fs::write(&path, &table).unwrap();
    let oracle = format!("{LEAN_DIR}/Oracle.lean");
    let out = success(
        lean(&root, &scratch, &["--run", &oracle, path.to_str().unwrap()]),
        "native oracle",
    );
    assert!(out.contains("TRANSPORT_VERIFIED 1583"));
    fs::write(scratch.join("oracle.txt"), &out).unwrap();
    println!("{out}");
    let proof = fs::read_to_string(root.join(LEAN_DIR).join("TransportRecovery.lean")).unwrap();
    for (name, before, after) in [
        (
            "remove_left_inverse",
            "(retract : ∀ h, G1 (F1 h) = h)",
            "(retract : True)",
        ),
        (
            "remove_backward_square",
            "(square : ∀ y, G1 (Dt y) = Ds (G0 y))",
            "(square : True)",
        ),
        (
            "exact_chord_is_obstructed",
            "triangleD0 x0 x1 x2 = (1,1,1)",
            "triangleD0 x0 x1 x2 = (1,1,2)",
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
            "{diag}"
        );
        fs::write(scratch.join(format!("{name}.txt")), diag).unwrap();
        println!("REJECTED {name}");
    }
    let corrupt = scratch.join("corrupt.tsv");
    // First row has a commuting square and no G; change its verdict to reflection.
    assert!(table.lines().next().unwrap().ends_with("commuting"));
    fs::write(&corrupt, table.replacen("commuting", "retraction", 1)).unwrap();
    let out = lean(
        &root,
        &scratch,
        &["--run", &oracle, corrupt.to_str().unwrap()],
    );
    let failed = !out.status.success();
    let diag = text(out);
    assert!(failed && diag.contains("transport mismatch"), "{diag}");
    fs::write(scratch.join("corrupt.txt"), diag).unwrap();
    println!(
        "REJECTED corrupt_reflection_verdict\nSCRATCH {}",
        scratch.display()
    );
}
