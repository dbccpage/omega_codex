//! C15-C18: canonical exact LP/certificates, unchanged LGGR and native Lean.
use codex_check_common::recorded_path;
use codex_check_common::{repo_root, sha256_hex};
use num_traits::{Signed, Zero};
use omega_codex_kernels::{
    po::lggr_l1,
    wdp::{
        cochains::{d0_matrix, d1_matrix, FiniteComplex},
        obstruction::{self, DiagnosticClass},
    },
};
use serde_json::Value;
use std::{
    env, fs,
    path::Path,
    process::{Command, Output},
    sync::OnceLock,
    time::{SystemTime, UNIX_EPOCH},
};
pub type Q = num_rational::BigRational;
pub fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}
pub fn q_from_json(v: &Value) -> Result<Q, String> {
    v.as_i64()
        .map(q)
        .ok_or_else(|| "integer fixture required".into())
}
#[allow(dead_code)]
#[rustfmt::skip]
#[path="../../../../../../dag/derivations/09_information/lggr_rational_duality/source/rust/linear.rs"]
mod source;
#[allow(dead_code)]
#[rustfmt::skip]
#[path="../../../../../../dag/derivations/09_information/lggr_collision_recovery/source/rust/canon.rs"]
mod canon;
#[allow(dead_code)]
#[rustfmt::skip]
#[path="../../../../../../dag/derivations/09_information/lggr_collision_recovery/source/rust/streaming.rs"]
mod streaming;
const DIR: &str = "dag/derivations/06_wdp/lggr_cochain_recovery";
const LEAN_DIR: &str = "lean4/DerivationSources/06_wdp/lggr_cochain_recovery";
const INPUTS_SHA: &str = "2ac983ac8da38b8682ba6b05fbd8dc4ccf531350d0b30f5cdc84176af0a101f8";
fn verify_inputs() {
    let root = repo_root();
    let raw = fs::read_to_string(root.join("operations/cicd/receipts/derivation_source_layout/lggr_cochain_recovery_inputs.json"))
        .unwrap()
        .replace("\r\n", "\n");
    assert_eq!(
        sha256_hex(raw.as_bytes()),
        INPUTS_SHA,
        "input manifest binding"
    );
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
fn fraction(v: &Q) -> String {
    format!("{}/{}", v.numer(), v.denom())
}
fn matrix(v: &Value) -> source::Matrix {
    source::matrix_from_json(v).unwrap()
}
fn vector(v: &Value) -> Vec<Q> {
    source::vector_from_json(v).unwrap()
}
fn fixture(name: &str) -> Value {
    serde_json::from_slice(
        &fs::read(repo_root().join(DIR).join("source/examples").join(name)).unwrap(),
    )
    .unwrap()
}
fn peel(edges: &[(i64, i64)]) -> Option<Vec<usize>> {
    let mut remaining: Vec<usize> = (0..edges.len()).collect();
    let mut order = vec![];
    while !remaining.is_empty() {
        let at = remaining.iter().position(|&i| {
            let (a, b) = edges[i];
            a != b
                && [a, b].iter().any(|v| {
                    remaining
                        .iter()
                        .filter(|&&j| edges[j].0 == *v || edges[j].1 == *v)
                        .count()
                        == 1
                })
        })?;
        order.push(remaining.remove(at));
    }
    Some(order)
}
fn certificate(c: &FiniteComplex, h: &[Q], w: &[Q]) -> obstruction::QuotientCertificate {
    let cert = obstruction::exact_quotient_l1(c, h, Some(w)).unwrap();
    obstruction::verify_quotient_certificate(&cert).unwrap();
    if !c.edges.is_empty() {
        let d = d0_matrix(c).unwrap();
        let original = source::verify_l1(&d, h, w, &cert.potential, &cert.dual).unwrap();
        let canonical = lggr_l1::verify_l1(&d, h, w, &cert.potential, &cert.dual).unwrap();
        assert_eq!(original.status, source::L1Status::OptimalityVerified);
        assert_eq!(canonical.status, lggr_l1::L1Status::OptimalityVerified);
        assert_eq!(original.upper, cert.value);
        assert_eq!(canonical.upper, cert.value);
    }
    cert
}
fn build_corpus() -> String {
    let mut rows = String::new();
    let mut id = 0;
    let mut cycles = 0;
    let mut forests = 0;
    for n in 1..=5usize {
        for mask in 0..(1usize << n) {
            for profile in 0..6usize {
                for weights in 0..3usize {
                    let forward: Vec<bool> = (0..n).map(|i| mask & (1 << i) != 0).collect();
                    let edges: Vec<(i64, i64)> = (0..n)
                        .map(|i| {
                            let a = i as i64;
                            let b = ((i + 1) % n) as i64;
                            if forward[i] {
                                (a, b)
                            } else {
                                (b, a)
                            }
                        })
                        .collect();
                    let h: Vec<Q> = (0..n)
                        .map(|i| {
                            Q::new(
                                (((i + 1) * (profile + 1)) as i64 % 7 - 3).into(),
                                ((profile % 3 + 1) as i64).into(),
                            )
                        })
                        .collect();
                    let w: Vec<Q> = (0..n)
                        .map(|i| match weights {
                            0 => q(1),
                            1 => Q::new(((i + 1) as i64).into(), 3.into()),
                            _ => Q::new(((n - i) as i64).into(), 2.into()),
                        })
                        .collect();
                    let c = FiniteComplex::new((0..n as i64).collect(), edges.clone());
                    let cert = certificate(&c, &h, &w);
                    let hol: Q = h
                        .iter()
                        .zip(&forward)
                        .map(|(x, &f)| if f { x.clone() } else { -x })
                        .sum();
                    let j = (0..n).min_by(|&a, &b| w[a].cmp(&w[b])).unwrap();
                    let formula = &w[j] * hol.abs();
                    assert_eq!(cert.value, formula);
                    let mut monitor = streaming::CochainMonitor::default();
                    let mut report = None;
                    for i in 0..n {
                        let (a, b) = edges[i];
                        let r = monitor.add_edge(
                            &a.to_string(),
                            &b.to_string(),
                            h[i].clone(),
                            w[i].clone(),
                        );
                        if i + 1 < n {
                            assert!(r.is_none())
                        } else {
                            report = r
                        }
                    }
                    let report = report.unwrap();
                    assert_eq!(monitor.cycles.len(), 1);
                    assert_eq!(
                        report.defect,
                        if forward[n - 1] { hol.clone() } else { -&hol }
                    );
                    assert_eq!(report.l1_distance, formula);
                    assert_eq!(monitor.dual_value(&report.dual), Some(formula.clone()));
                    let dual: Vec<Q> = (0..n)
                        .map(|i| report.dual.get(&i).cloned().unwrap_or_else(|| q(0)))
                        .collect();
                    let d = d0_matrix(&c).unwrap();
                    assert_eq!(
                        lggr_l1::verify_l1(&d, &h, &w, &cert.potential, &dual)
                            .unwrap()
                            .status,
                        lggr_l1::L1Status::OptimalityVerified
                    );
                    let alt: Vec<Q> = (0..n)
                        .map(|v| Q::new((v as i64 - 2).into(), 3.into()))
                        .collect();
                    let alt_check = lggr_l1::verify_l1(&d, &h, &w, &alt, &dual).unwrap();
                    assert!(alt_check.upper >= formula);
                    let mut fields = vec![
                        "C".into(),
                        id.to_string(),
                        n.to_string(),
                        j.to_string(),
                        forward.iter().map(|&f| if f { '1' } else { '0' }).collect(),
                    ];
                    for vals in [&w, &h, &cert.potential, &dual, &alt] {
                        fields.extend(vals.iter().map(fraction));
                    }
                    fields.extend([
                        fraction(&hol),
                        fraction(&formula),
                        fraction(&alt_check.upper),
                        fraction(&report.defect),
                    ]);
                    rows.push_str(&fields.join(" "));
                    rows.push('\n');
                    id += 1;
                    cycles += 1;
                }
            }
        }
    }
    let all = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    for graph in 0..64usize {
        let edges: Vec<_> = all
            .iter()
            .enumerate()
            .filter(|(i, _)| graph & (1 << i) != 0)
            .map(|(_, e)| *e)
            .collect();
        let Some(order) = peel(&edges) else { continue };
        let m = edges.len();
        for mask in 0..(1usize << m) {
            for profile in 0..3usize {
                let edges: Vec<_> = edges
                    .iter()
                    .enumerate()
                    .map(|(i, &(a, b))| if mask & (1 << i) != 0 { (a, b) } else { (b, a) })
                    .collect();
                let h: Vec<Q> = (0..m)
                    .map(|i| {
                        Q::new(
                            (((i + 1) * (profile + 2)) as i64 - 3).into(),
                            ((profile + 1) as i64).into(),
                        )
                    })
                    .collect();
                let c = FiniteComplex::new((0..4).collect(), edges.clone());
                let w = vec![q(1); m];
                let cert = certificate(&c, &h, &w);
                assert!(cert.value.is_zero());
                assert!(cert.residual.iter().all(Zero::is_zero));
                let mut monitor = streaming::CochainMonitor::default();
                for (i, &(a, b)) in edges.iter().enumerate() {
                    assert!(monitor
                        .add_edge(&a.to_string(), &b.to_string(), h[i].clone(), q(1))
                        .is_none());
                }
                assert!(monitor.cycles.is_empty());
                if m > 0 {
                    assert!(source::solve_exact(&d0_matrix(&c).unwrap(), &h)
                        .unwrap()
                        .is_some());
                }
                let mut fields = vec!["F".into(), id.to_string(), "4".into(), m.to_string()];
                for &(a, b) in &edges {
                    fields.extend([a.to_string(), b.to_string()]);
                }
                fields.extend(h.iter().map(fraction));
                fields.extend(cert.potential.iter().map(fraction));
                fields.extend(order.iter().map(ToString::to_string));
                rows.push_str(&fields.join(" "));
                rows.push('\n');
                id += 1;
                forests += 1;
            }
        }
    }
    assert_eq!((cycles, forests, id), (1116, 603, 1719));
    println!("COCHAIN_CORPUS {cycles} cycles {forests} forests {id} rows");
    rows
}
static CORPUS: OnceLock<String> = OnceLock::new();
fn corpus() -> &'static str {
    CORPUS.get_or_init(build_corpus)
}

#[test]
fn original_fixtures_certificates_and_scope_boundaries() {
    verify_inputs();
    corpus();
    let v = fixture("triangle_l1.json");
    let d = matrix(&v["D"]);
    let h = vector(&v["h"]);
    let w = vector(&v["weights"]);
    let p = vector(&v["potential"]);
    let z = vector(&v["dual"]);
    assert_eq!(lggr_l1::verify_l1(&d, &h, &w, &p, &z).unwrap().upper, q(1));
    assert_eq!(
        source::verify_l1(&d, &h, &w, &p, &z).unwrap().status,
        source::L1Status::OptimalityVerified
    );
    let triangle = FiniteComplex::new(vec![0, 1, 2], vec![(0, 1), (1, 2), (0, 2)]);
    assert_eq!(
        lggr_l1::verify_l1(&d, &h, &w, &p, &z).unwrap().status,
        lggr_l1::L1Status::OptimalityVerified
    );
    // Exact source C17 cookbook and mixed-orientation monitor inputs.
    for (entries, expected, edges, claims, weights) in [
        (
            vec![
                ("Agent_A", "Agent_B", 1, 1),
                ("Agent_B", "Agent_C", 1, 1),
                ("Agent_C", "Agent_A", 1, 1),
            ],
            3,
            vec![(0, 1), (1, 2), (2, 0)],
            vec![q(1), q(1), q(1)],
            vec![q(1); 3],
        ),
        (
            vec![("a", "b", 2, 5), ("c", "b", 1, 2), ("a", "c", 4, 3)],
            6,
            vec![(0, 1), (2, 1), (0, 2)],
            vec![q(2), q(1), q(4)],
            vec![q(5), q(2), q(3)],
        ),
    ] {
        let mut monitor = streaming::CochainMonitor::default();
        for (i, (a, b, h, w)) in entries.into_iter().enumerate() {
            let r = monitor.add_edge(a, b, q(h), q(w));
            if i < 2 {
                assert!(r.is_none())
            } else {
                let r = r.unwrap();
                assert_eq!(r.defect, q(3));
                assert_eq!(r.l1_distance, q(expected));
                assert_eq!(monitor.dual_value(&r.dual), Some(q(expected)));
            }
        }
        assert_eq!(
            certificate(&FiniteComplex::new(vec![0, 1, 2], edges), &claims, &weights).value,
            q(expected)
        );
    }
    for (name, filled, expected, source_expected) in [
        (
            "triangle_filled.json",
            true,
            DiagnosticClass::ActiveClosureFailure,
            source::CochainStatus::ClosureFailure,
        ),
        (
            "budget_exact_cochain.json",
            true,
            DiagnosticClass::ExactClass,
            source::CochainStatus::Exact,
        ),
        (
            "triangle_unfilled.json",
            false,
            DiagnosticClass::ClosedResidual,
            source::CochainStatus::ClosedNonexact,
        ),
    ] {
        let v = fixture(name);
        let d0 = matrix(&v["D0"]);
        let d1 = matrix(&v["D1"]);
        let h = vector(&v["h"]);
        let c = if filled {
            triangle.clone().with_faces(vec![(0, 1, 2)])
        } else {
            triangle.clone()
        };
        assert_eq!(d0_matrix(&c).unwrap(), d0);
        assert_eq!(d1_matrix(&c).unwrap(), d1);
        let sig = obstruction::compute_obstruction_signature(&c, &h, None).unwrap();
        obstruction::verify_quotient_certificate(&sig.certificate).unwrap();
        assert_eq!(sig.diagnostic_class, expected);
        assert_eq!(
            source::classify_cochain(&d0, &h, &d1).unwrap().0,
            source_expected
        );
    }
    let hole = FiniteComplex::new(
        vec![0, 1, 2, 3],
        vec![(0, 1), (1, 2), (0, 2), (2, 3), (0, 3)],
    )
    .with_faces(vec![(0, 1, 2)]);
    let h = [q(0), q(0), q(0), q(1), q(0)];
    let sig = obstruction::compute_obstruction_signature(&hole, &h, None).unwrap();
    obstruction::verify_quotient_certificate(&sig.certificate).unwrap();
    assert_eq!(sig.diagnostic_class, DiagnosticClass::ClosedResidual);
    assert!(sig.gamma2.is_zero());
    assert_eq!(sig.phi1, q(1));
    let tree = FiniteComplex::new(vec![0, 1, 2, 3], vec![(0, 1), (1, 2), (3, 1)]);
    let th = [q(5), q(-2), q(7)];
    let mut tree_monitor = streaming::CochainMonitor::default();
    for (i, &(a, b)) in tree.edges.iter().enumerate() {
        assert!(tree_monitor
            .add_edge(&a.to_string(), &b.to_string(), th[i].clone(), q(1))
            .is_none());
    }
    assert!(tree_monitor.cycles.is_empty());
    assert!(certificate(&tree, &th, &vec![q(1); 3]).value.is_zero());
    // Two fundamental cycles can share the same paid edge: their minima do not add.
    let shared = FiniteComplex::new(
        vec![0, 1, 2, 3],
        vec![(0, 1), (1, 2), (1, 3), (0, 2), (0, 3)],
    );
    let hh = [q(1), q(0), q(0), q(0), q(0)];
    let ww = vec![q(1); 5];
    let cert = certificate(&shared, &hh, &ww);
    let mut monitor = streaming::CochainMonitor::default();
    for (i, &(a, b)) in shared.edges.iter().enumerate() {
        monitor.add_edge(&a.to_string(), &b.to_string(), hh[i].clone(), q(1));
    }
    assert_eq!(monitor.cycles.len(), 2);
    let sum: Q = monitor.cycles.iter().map(|r| r.l1_distance.clone()).sum();
    assert_eq!(sum, q(2));
    assert_eq!(cert.value, q(1));
    let combined: Vec<Q> = (0..5)
        .map(|e| {
            monitor
                .cycles
                .iter()
                .map(|r| r.dual.get(&e).cloned().unwrap_or_else(|| q(0)))
                .sum()
        })
        .collect();
    assert_eq!(
        lggr_l1::verify_l1(
            &d0_matrix(&shared).unwrap(),
            &hh,
            &ww,
            &cert.potential,
            &combined
        )
        .unwrap()
        .status,
        lggr_l1::L1Status::InvalidCertificate
    );
    for bad in [q(0), q(-1)] {
        assert!(
            obstruction::exact_quotient_l1(&triangle, &h[..3], Some(&[bad, q(1), q(1)])).is_err()
        );
    }
    assert!(peel(&[(0, 0)]).is_none());
    assert!(peel(&[(0, 1), (1, 0)]).is_none());
    assert!(peel(&[(0, 1), (1, 2), (2, 0)]).is_none());
    println!("ORIGINAL_JSON 4 SOURCE_FOUR_VERTEX_HOLE 1 SOURCE_TREE 1 OVERLAPPING_CYCLE_BOUNDARY verified NONPOSITIVE_REFUSALS 2 NONFORESTS 3");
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
fn native_cochain_proofs_oracle_and_mutants() {
    if env::var("OMEGA_TEST_LEAN_MUTATIONS").as_deref() != Ok("1") {
        eprintln!("skipped: set OMEGA_TEST_LEAN_MUTATIONS=1");
        return;
    }
    verify_inputs();
    let root = repo_root();
    let scratch = root.join(".lake/lggr_cochain_recovery").join(format!(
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
                "WitnessedDifference.CycleL1Minimum",
                "WitnessedDifference.DetectorCarrierCollapse",
                "WitnessedDifference.PrefixEndpointAdmissibility",
                "WitnessedDifference.DecoderMinimax",
                "WitnessedDifference.ConstructiveRationalHost",
                "WitnessedDifference.LocalCalculus",
                "WitnessedDifference.PathSum",
            ])
            .current_dir(&root)
            .output()
            .unwrap(),
        "canonical dependencies",
    );
    let src = "lean4/DerivationSources/09_information/lggr_collision_recovery/source/lean4";
    let mut audited = 0;
    for (dir, module, names) in [
        (src, "LggrVII", vec![]),
        (src, "LggrVIII", vec![]),
        (
            "lean4/DerivationSources/09_information/lggr_rational_duality",
            "RationalDuality",
            vec![],
        ),
        (
            "lean4/DerivationSources/09_information/lggr_minimax_recovery",
            "MinimaxRecovery",
            vec![],
        ),
        (
            LEAN_DIR,
            "RationalCycle",
            vec![
                "rational_lower_bound",
                "rational_attained",
                "rational_cycle_minimum",
                "oriented_cycle_minimum",
                "nonzero_circulation_obstructs",
            ],
        ),
        (
            LEAN_DIR,
            "RationalForest",
            vec!["rational_forest_exact", "peelB_iff"],
        ),
        (
            LEAN_DIR,
            "CochainRecovery",
            vec![
                "recover_triangle_optimality",
                "recover_filled_triangle",
                "recover_cycle_obstruction",
                "recover_closed_nonexact",
                "recover_unfilled_triangle",
                "recover_open_chain",
            ],
        ),
    ] {
        let source = format!("{dir}/{module}.lean");
        let obj = scratch.join(format!("{module}.olean"));
        let out = success(
            lean(
                &root,
                &scratch,
                &["-R", dir, "-o", obj.to_str().unwrap(), &source],
            ),
            module,
        );
        assert!(!out.contains("sorryAx") && !out.contains("Classical.choice"));
        let ns = format!("Lggr{module}");
        for name in names {
            assert!(out.lines().any(|l|l==format!("'{ns}.{name}' depends on axioms: [propext, Quot.sound]")),"{out}");
            audited += 1;
        }
        fs::write(scratch.join(format!("{module}.txt")), &out).unwrap();
    }
    assert_eq!(audited, 13);
    let types = success(
        lean(&root, &scratch, &[&format!("{LEAN_DIR}/Statements.lean")]),
        "actual theorem types",
    );
    fs::write(scratch.join("statements.txt"), types).unwrap();
    let table = corpus();
    let path = scratch.join("comparison.tsv");
    fs::write(&path, table).unwrap();
    let oracle = format!("{LEAN_DIR}/Oracle.lean");
    let out = success(
        lean(&root, &scratch, &["--run", &oracle, path.to_str().unwrap()]),
        "native rational cochains",
    );
    assert!(out.contains("COCHAIN_VERIFIED 1116 cycles 603 forests"));
    fs::write(scratch.join("oracle.txt"), &out).unwrap();
    println!("{out}");
    for (module, name, before, after) in [
        (
            "RationalCycle",
            "drop_minimum_weight",
            "(hmin : ∀ e, e<k → w j≤w e)",
            "(hmin : True)",
        ),
        (
            "RationalCycle",
            "allow_negative_weight",
            "(h0 : 0≤w j)",
            "(h0 : True)",
        ),
        (
            "RationalCycle",
            "reverse_bound",
            "w j*mag (hol k c)≤cost k w c u",
            "cost k w c u≤w j*mag (hol k c)",
        ),
        (
            "RationalCycle",
            "ignore_orientation",
            "if forward e then c e else -c e",
            "if forward e then c e else c e",
        ),
        (
            "RationalForest",
            "drop_forest_structure",
            "(h : DetectorCarrierCollapse.Peel (shape es))",
            "(h : True)",
        ),
        (
            "CochainRecovery",
            "zero_hole_is_nonexact",
            "x3-x2=1 ∧ x3-x0=0",
            "x3-x2=0 ∧ x3-x0=0",
        ),
    ] {
        let proof = fs::read_to_string(root.join(LEAN_DIR).join(format!("{module}.lean"))).unwrap();
        assert!(proof.contains(before), "missing {before}");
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
    let mut lines: Vec<String> = table.lines().map(str::to_string).collect();
    let mut row: Vec<String> = lines[0].split_whitespace().map(str::to_string).collect();
    let n: usize = row[2].parse().unwrap();
    row[5 + 5 * n + 1] = "999/1".into();
    lines[0] = row.join(" ");
    let bad = scratch.join("corrupt_cycle.tsv");
    fs::write(&bad, lines.join("\n") + "\n").unwrap();
    let out = lean(&root, &scratch, &["--run", &oracle, bad.to_str().unwrap()]);
    let failed = !out.status.success();
    let diag = text(out);
    assert!(failed && diag.contains("cycle optimum"), "{diag}");
    fs::write(scratch.join("corrupt_cycle.txt"), diag).unwrap();
    let mut lines: Vec<String> = table.lines().map(str::to_string).collect();
    let at = lines
        .iter()
        .position(|s| {
            let f: Vec<_> = s.split_whitespace().collect();
            f[0] == "F" && f[3] == "2"
        })
        .unwrap();
    let mut row: Vec<String> = lines[at].split_whitespace().map(str::to_string).collect();
    let last = row.len() - 1;
    row[last] = row[last - 1].clone();
    lines[at] = row.join(" ");
    let bad = scratch.join("corrupt_forest.tsv");
    fs::write(&bad, lines.join("\n") + "\n").unwrap();
    let out = lean(&root, &scratch, &["--run", &oracle, bad.to_str().unwrap()]);
    let failed = !out.status.success();
    let diag = text(out);
    assert!(failed && diag.contains("forest permutation"), "{diag}");
    fs::write(scratch.join("corrupt_forest.txt"), diag).unwrap();
    println!(
        "AXIOM_AUDITS {audited} PROOF_MUTANTS_REJECTED 6 CORRUPT_TABLES_REJECTED 2\nSCRATCH {}",
        scratch.display()
    );
}
