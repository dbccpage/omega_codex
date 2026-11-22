//! Source-bound F3 numeric port: original NumPy capture, independent Lean software arithmetic.
use codex_check_common::recorded_path;
use checks_g09::activation_density::*;
use codex_check_common::{repo_root, sha256_hex};
use serde_json::Value;
use std::{fs, process::Command};
const DIR: &str = "dag/derivations/09_information/der_9127/numerical_port/";
const LEAN_DIR: &str = "lean4/DerivationSources/09_information/der_9127/numerical_port/";
fn read(p: &str) -> Vec<u8> {
    fs::read(recorded_path(&repo_root(), format!("{DIR}{p}"))).unwrap()
}
fn spec() -> Value {
    serde_json::from_slice(&read("corpus.json")).unwrap()
}
fn b(v: &Value) -> u64 {
    v.as_str().unwrap().parse().unwrap()
}
fn params(v: &Value) -> Parameters {
    let a: Vec<f64> = v["bits"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| f64::from_bits(b(v)))
        .collect();
    Parameters {
        c_base: a[0],
        gamma_c: a[1],
        d_base: a[2],
        kappa: a[3],
        gamma_d: a[4],
    }
}
fn close(a: f64, b: f64) -> bool {
    if a.is_nan() || b.is_nan() {
        a.is_nan() && b.is_nan()
    } else if !a.is_finite() || !b.is_finite() {
        a == b
    } else {
        (a - b).abs() <= 32.0 * f64::EPSILON * a.abs().max(b.abs()).max(1.0)
    }
}
fn check_reference(raw: &[u8]) -> Result<(usize, f64), String> {
    let s = spec();
    let models = s["models"].as_array().unwrap();
    let mut alpha = activation_grid().to_vec();
    for key in ["probes", "source_test_points"] {
        alpha.extend(
            s[key]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| f64::from_bits(b(v))),
        );
    }
    if raw.len() != models.len() * alpha.len() * 32 {
        return Err("coverage/length".into());
    }
    let mut differing = 0;
    let mut worst = 0.0_f64;
    for (m, model) in models.iter().enumerate() {
        for (i, &a) in alpha.iter().enumerate() {
            let row = &raw[(m * alpha.len() + i) * 32..][..32];
            let fields: [u64; 4] = std::array::from_fn(|j| {
                u64::from_le_bytes(row[j * 8..j * 8 + 8].try_into().unwrap())
            });
            if fields[0] != a.to_bits() {
                return Err(format!("input/order {m}/{i}"));
            }
            let p = point(a, params(model));
            for (j, value) in [p.capability, p.defect, p.score].into_iter().enumerate() {
                let reference = f64::from_bits(fields[j + 1]);
                if !close(value, reference) {
                    return Err(format!("numeric {m}/{i}/{j}: {value:?} != {reference:?}"));
                }
                if value.to_bits() != reference.to_bits() {
                    differing += 1;
                }
                if value.is_finite() && reference.is_finite() {
                    worst = worst.max(
                        (value - reference).abs()
                            / f64::EPSILON
                            / value.abs().max(reference.abs()).max(1.0),
                    );
                }
            }
        }
    }
    Ok((differing, worst))
}
#[test]
fn published_five_points_interior_and_endpoint_fixtures() {
    let p = Parameters::default();
    let a = [0.0, 0.25, 0.5, 0.75, 1.0];
    let (c, d, s) = activation_density_curve(&a, p);
    assert_eq!((c.len(), d.len(), s.len()), (5, 5, 5));
    for i in 0..5 {
        assert!((0.0..=1.0).contains(&c[i]));
        assert!((0.0..=1.0).contains(&d[i]));
        assert!((0.0..=1.0).contains(&s[i]));
        assert_eq!(s[i], c[i] * (1.0 - d[i]));
    }
    let (alpha, score) = find_optimal_activation_density(p);
    assert_eq!(alpha, 0.25);
    assert!(0.1 < alpha && alpha < 0.9);
    assert!(0.0 < score && score < 1.0);
    assert!(score >= point(0.01, p).score && score >= point(0.99, p).score);
    let p = Parameters { kappa: 0.01, ..p };
    assert_eq!(find_optimal_activation_density(p), (1.0, 0.99));
    assert_eq!(activation_density_curve(&[], p), (vec![], vec![], vec![]));
}
#[test]
fn grid_ties_clipping_nan_and_unrestricted_parameters() {
    let g = activation_grid();
    assert_eq!(g.len(), 1001);
    assert_eq!(g[0], 0.0);
    assert_eq!(g[1000], 1.0);
    assert!(g.windows(2).all(|a| a[0] < a[1]));
    assert!(
        g.iter()
            .enumerate()
            .any(|(i, &x)| x.to_bits() != ((i as f64) / 1000.0).to_bits()),
        "division mutant must differ"
    );
    assert_eq!(first_argmax(&[]), None);
    assert_eq!(first_argmax(&[2., 3., 3., 1.]), Some(1));
    assert_eq!(first_argmax(&[0., -0.]), Some(0));
    assert_eq!(
        first_argmax(&[f64::NEG_INFINITY, f64::NEG_INFINITY]),
        Some(0)
    );
    assert_eq!(first_argmax(&[1., f64::NAN, 9., f64::NAN]), Some(1));
    assert_eq!(first_argmax(&[f64::NAN, 1.]), Some(0));
    let p = Parameters::default();
    assert_eq!(point(0., Parameters { c_base: -2., ..p }).capability, -2.);
    assert_eq!(point(2., Parameters { gamma_c: 1., ..p }).capability, 1.5);
    assert_eq!(point(1., Parameters { d_base: 2., ..p }).defect, 1.);
    assert_eq!(point(1., Parameters { d_base: -2., ..p }).defect, 0.);
    assert!(point(
        0.,
        Parameters {
            kappa: f64::INFINITY,
            ..p
        }
    )
    .defect
    .is_nan());
    assert!(point(-1., p).capability.is_nan());
    assert_eq!(point(0., Parameters { gamma_c: 0., ..p }).capability, 1.);
    assert!(point(0., Parameters { gamma_c: -1., ..p })
        .capability
        .is_infinite());
    assert_eq!(
        find_optimal_activation_density(Parameters {
            d_base: 1.,
            kappa: 0.,
            ..p
        }),
        (0., 0.)
    );
    assert_eq!(point(0.25, p).score, 0.675);
    assert_ne!(
        point(0.25, p).score,
        point(0.25, p).capability * point(0.25, p).defect
    );
}
#[test]
fn original_numpy_reference_and_exact_grid_choices() {
    let raw = read("numpy_reference.bin");
    let (different, worst) = check_reference(&raw).unwrap();
    let meta: Value = serde_json::from_slice(&read("numpy_reference.json")).unwrap();
    assert_eq!(meta["reference_sha256"], sha256_hex(&raw));
    assert_eq!(meta["corpus_sha256"], sha256_hex(&read("corpus.json")));
    let s = spec();
    let models = s["models"].as_array().unwrap();
    assert_eq!(models.len(), 16);
    assert_eq!(meta["rows"], 16336);
    for (i, m) in models.iter().enumerate() {
        let (a, score) = find_optimal_activation_density(params(m));
        let reference = &meta["maxima"][i];
        assert_eq!(reference["name"], m["name"]);
        assert_eq!(a.to_bits(), b(&reference["alpha_bits"]));
        assert_eq!(
            activation_grid()[reference["index"].as_u64().unwrap() as usize].to_bits(),
            a.to_bits()
        );
        assert!(close(score, f64::from_bits(b(&reference["score_bits"]))));
    }
    println!("NUMPY COMPARISON: 16336 rows; 16 exact grid choices; {different} differing value bit patterns; maximum normalized finite error {worst} epsilon units");
}
#[test]
fn reference_corruptions_are_rejected_semantically() {
    let raw = read("numpy_reference.bin");
    assert!(check_reference(&raw).is_ok());
    let mut bads = vec![raw[..raw.len() - 1].to_vec(), {
        let mut b = raw.clone();
        b.push(0);
        b
    }];
    for field in 0..4 {
        let mut b = raw.clone();
        b[field * 8..field * 8 + 8].copy_from_slice(&12345_f64.to_bits().to_le_bytes());
        bads.push(b);
    }
    let mut swapped = raw.clone();
    swapped[..32].copy_from_slice(&raw[32..64]);
    swapped[32..64].copy_from_slice(&raw[..32]);
    bads.push(swapped);
    let mut dup = raw.clone();
    dup[32..64].copy_from_slice(&raw[..32]);
    bads.push(dup);
    assert_eq!(bads.len(), 8);
    for (i, b) in bads.iter().enumerate() {
        assert!(check_reference(b).is_err(), "corruption {i}");
    }
}
fn model_table() -> String {
    let s = spec();
    let mut rows = String::new();
    for m in [0, 3, 13] {
        let p = params(&s["models"][m]);
        for (i, a) in activation_grid().into_iter().enumerate() {
            let q = point(a, p);
            rows += &format!(
                "N {m} {i} {} {} {} {}\n",
                a.to_bits(),
                q.capability.to_bits(),
                q.defect.to_bits(),
                q.score.to_bits()
            );
        }
    }
    rows
}
#[test]
fn lean_software_arithmetic_and_corruption_controls() {
    let root = repo_root();
    let build = Command::new("lake")
        .args(["build", "WitnessedDifference.SingleCrossing"])
        .current_dir(&root)
        .output()
        .expect("pinned lake");
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let table = model_table();
    let work = root.join(format!(".lake/f3-numeric-{}.tsv", std::process::id()));
    let run = |s: &str| {
        fs::write(&work, s).unwrap();
        let o = Command::new("lake")
            .args(["env", "lean", "--run"])
            .arg(format!("{LEAN_DIR}NumericOracle.lean"))
            .arg(&work)
            .current_dir(&root)
            .output()
            .unwrap();
        (
            o.status.success(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            ),
        )
    };
    let r = run(&table);
    assert!(r.0, "{}", r.1);
    assert!(r.1.contains("F3 NUMERIC VERIFIED: 3003 grid rows"));
    println!("{}", r.1.trim());
    let lines: Vec<_> = table.lines().map(str::to_owned).collect();
    let mut bads = vec![
        table.trim_end().to_owned(),
        table.clone() + "\n",
        lines[..3002].join("\n") + "\n",
    ];
    for field in 0..7 {
        let mut l = lines.clone();
        let mut f: Vec<_> = l[0].split(' ').map(str::to_owned).collect();
        f[field] = if field < 3 {
            "999".into()
        } else {
            12345_f64.to_bits().to_string()
        };
        l[0] = f.join(" ");
        bads.push(l.join("\n") + "\n");
    }
    let mut l = lines.clone();
    l.swap(0, 1);
    bads.push(l.join("\n") + "\n");
    let mut l = lines.clone();
    l[1] = l[0].clone();
    bads.push(l.join("\n") + "\n");
    bads.push(table.replacen("N 0 0 ", "N 0 00 ", 1));
    assert_eq!(bads.len(), 13);
    for (i, b) in bads.iter().enumerate() {
        let r = run(b);
        assert!(
            !r.0 && r.1.contains("f3-numeric:"),
            "corruption {i}: {}",
            r.1
        );
    }
    if std::env::var("OMEGA_F3_NUMERIC_RECORD").as_deref() == Ok("1") {
        let p = root.join(format!("{DIR}lean_comparison.tsv"));
        assert!(!p.exists());
        fs::write(p, &table).unwrap();
    }
    assert_eq!(
        String::from_utf8(read("lean_comparison.tsv")).unwrap(),
        table
    );
}
#[test]
fn source_custody_and_honest_scope() {
    let c: Value = serde_json::from_slice(&read("source_custody.json")).unwrap();
    for item in c["inputs"].as_array().unwrap() {
        assert_eq!(
            sha256_hex(&fs::read(recorded_path(&repo_root(), item["path"].as_str().unwrap())).unwrap()),
            item["sha256"].as_str().unwrap(),
            "{}",
            item["path"]
        );
    }
    assert_eq!(c["complete_f3_import"], false);
    assert_eq!(c["lggr_deletion_eligible"], false);
    assert_eq!(c["all_input_numpy_bitwise_equivalence"], false);
}
