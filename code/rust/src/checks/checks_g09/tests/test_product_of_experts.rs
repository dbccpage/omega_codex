use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation};
use checks_g09::product_of_experts::{normalized_product_of_experts as normalize, PoeError};
use codex_check_common::{repo_root, sha256_hex};
use serde_json::Value;
use std::{fs, process::Command};
const DIR: &str = "dag/derivations/09_information/der_9128/evidence/";
const LEAN_DIR: &str = "lean4/DerivationSources/09_information/der_9128/evidence/";
fn fraction(n: u64, d: u64) -> String {
    assert!(d > 0);
    let (mut a, mut b) = (n, d);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    format!("{}/{}", n / a, d / a)
}
fn close(a: f64, b: f64) -> bool {
    a.is_finite() && b.is_finite() && (a - b).abs() <= 1e-13
}
fn census() -> (String, usize) {
    let mut out = String::new();
    let mut supported = 0;
    for n in 1_u32..=3 {
        for k in 1_u32..=3 {
            for index in 0..3_u64.pow(n * k) {
                let mut rest = index;
                let digits: Vec<u64> = (0..n * k)
                    .map(|_| {
                        let d = rest % 3;
                        rest /= 3;
                        d
                    })
                    .collect();
                let rows: Vec<Vec<f64>> = digits
                    .chunks(k as usize)
                    .map(|r| r.iter().map(|&x| x as f64 / 2.).collect())
                    .collect();
                let numerators: Vec<u64> = digits
                    .chunks(k as usize)
                    .map(|r| r.iter().product())
                    .collect();
                let total: u64 = numerators.iter().sum();
                let denom = 2_u64.pow(k);
                assert_eq!(total > 0, digits.chunks(k as usize).any(|r| r.iter().all(|&x| x > 0)));
                let result = normalize(&rows);
                let norms = if total == 0 {
                    assert_eq!(result, Err(PoeError::EmptyJointSupport));
                    "NONE".to_owned()
                } else {
                    supported += 1;
                    let ps = result.unwrap();
                    assert_eq!(ps.len(), n as usize);
                    assert!(close(ps.iter().sum(), 1.));
                    for (&p, &v) in ps.iter().zip(&numerators) {
                        assert!(close(p, v as f64 / total as f64));
                        if v == 0 {
                            assert_eq!(p, 0.);
                        }
                    }
                    numerators
                        .iter()
                        .map(|&v| fraction(v, total))
                        .collect::<Vec<_>>()
                        .join(",")
                };
                out += &format!(
                    "P {n} {k} {index} {} {} {} {norms}\n",
                    digits.iter().map(u64::to_string).collect::<String>(),
                    numerators
                        .iter()
                        .map(|&v| fraction(v, denom))
                        .collect::<Vec<_>>()
                        .join(","),
                    fraction(total, denom)
                );
            }
        }
    }
    assert_eq!(out.lines().count(), 21297);
    assert_eq!(supported, 13900);
    (out, supported)
}
#[test]
fn original_fixtures_and_underflow_protection() {
    for (input, expected) in [
        (vec![vec![0.8, 0.5], vec![0.2, 0.5]], vec![0.8, 0.2]),
        (
            vec![vec![0.6, 0.4], vec![0.9, 0.], vec![0.3, 0.8]],
            vec![0.5, 0., 0.5],
        ),
        (vec![vec![0.5; 1100]; 2], vec![0.5, 0.5]),
        (vec![vec![2., 3.], vec![1., 1.]], vec![6. / 7., 1. / 7.]),
        (vec![vec![1e308; 20]; 2], vec![0.5, 0.5]),
    ] {
        let got = normalize(&input).unwrap();
        for (a, b) in got.into_iter().zip(expected) {
            assert!(close(a, b));
        }
    }
    assert_eq!(vec![0.5_f64; 1100].iter().product::<f64>(), 0.);
    assert_eq!(
        normalize(&[vec![0., 1.], vec![1., 0.]]),
        Err(PoeError::EmptyJointSupport)
    );
    let got = normalize(&[vec![1., 1.], vec![1e-300, 1e-300]]).unwrap();
    assert_eq!(got, vec![1., 0.]); // floating tail underflow, not exact support loss
}
#[test]
fn source_input_contracts_validate_after_hard_zero() {
    assert_eq!(normalize(&[]), Err(PoeError::EmptyCandidates));
    assert_eq!(normalize(&[vec![]]), Err(PoeError::EmptyExperts));
    assert_eq!(
        normalize(&[vec![1., 1.], vec![1.]]),
        Err(PoeError::Ragged {
            candidate: 1,
            expected: 2,
            actual: 1
        })
    );
    for bad in [-1., f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        for row in [vec![0., bad], vec![bad, 0.]] {
            assert!(matches!(
                normalize(&[row]),
                Err(PoeError::InvalidScore { .. })
            ));
        }
    }
    assert_eq!(
        normalize(&[vec![-0., 1.]]),
        Err(PoeError::EmptyJointSupport)
    );
    assert_eq!(normalize(&[vec![f64::from_bits(1)]]).unwrap(), vec![1.]);
    assert_eq!(
        normalize(&[vec![0., f64::NAN], vec![1.]]),
        Err(PoeError::InvalidScore {
            candidate: 0,
            expert: 1
        })
    );
}
#[test]
fn exact_rational_census_and_actual_lean() {
    let root = repo_root();
    let build = Command::new("lake")
        .args(["build", "WitnessedDifference.ProductOfExperts"])
        .current_dir(&root)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let (text, supported) = census();
    println!("F4 RUST CENSUS: 21297 matrices; {supported} positive-support cases");
    let work = root.join(format!(".lake/f4-poe-{}.tsv", std::process::id()));
    let run = |t: &str| {
        fs::write(&work, t).unwrap();
        let r = Command::new("lake")
            .args(["env", "lean", "--run"])
            .arg(format!("{LEAN_DIR}PoeOracle.lean"))
            .arg(&work)
            .current_dir(&root)
            .output()
            .unwrap();
        (
            r.status.success(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&r.stdout),
                String::from_utf8_lossy(&r.stderr)
            ),
        )
    };
    let r = run(&text);
    assert!(r.0, "{}", r.1);
    assert!(r.1.contains("F4 POE VERIFIED: 21297 exact matrices"));
    println!("{}", r.1.trim());
    let rows: Vec<_> = text.lines().map(str::to_owned).collect();
    let mut bads = vec![
        text.trim_end().to_string(),
        text.clone() + "\n",
        rows[..21296].join("\n") + "\n",
    ];
    for field in 0..8 {
        let mut r = rows.clone();
        let mut fs: Vec<_> = r[0].split(' ').map(str::to_owned).collect();
        fs[field] = "99".into();
        r[0] = fs.join(" ");
        bads.push(r.join("\n") + "\n");
    }
    let mut swap = rows.clone();
    swap.swap(0, 1);
    bads.push(swap.join("\n") + "\n");
    let mut dup = rows.clone();
    dup[1] = dup[0].clone();
    bads.push(dup.join("\n") + "\n");
    bads.push(text.replacen("P 1 1 0 ", "P 1 1 00 ", 1));
    bads.push(text.replacen("0/1", "0/2", 1));
    bads.push(text.replacen("0/1", "0/0", 1));
    assert_eq!(bads.len(), 16);
    for (i, b) in bads.iter().enumerate() {
        let r = run(b);
        assert!(!r.0 && r.1.contains("f4-poe:"), "corruption {i}: {}", r.1);
    }
    let fixture = root.join(format!("{DIR}comparison.tsv"));
    if std::env::var("OMEGA_F4_RECORD").as_deref() == Ok("1") {
        assert!(!fixture.exists());
        fs::write(&fixture, &text).unwrap();
    }
    assert_eq!(fs::read_to_string(fixture).unwrap(), text);
}
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.ProductOfExperts"),
    timeout: true,
    ..Harness::new(
        "lean4/WitnessedDifference/ProductOfExperts.lean",
        "PoeMutant.lean",
    )
};
const MUTANTS: &[Mutation] = &[
    (
        "empty_product",
        "| [] => 1 | x::xs => x*product xs",
        "| [] => 0 | x::xs => x*product xs",
    ),
    (
        "sum_products",
        "| x::xs => x*product xs",
        "| x::xs => x+product xs",
    ),
    (
        "strict_support",
        "∃ r, r∈rows ∧ ∀ x, x∈r → 0<x",
        "∃ r, r∈rows ∧ ∀ x, x∈r → 0≤x",
    ),
    (
        "weak_denominator",
        "0<denominator rows ↔ CommonSupport rows",
        "0≤denominator rows ↔ CommonSupport rows",
    ),
    (
        "unbounded_distribution",
        "product r/denominator rows≤1 := by",
        "product r/denominator rows≤0 := by",
    ),
    (
        "wrong_total",
        "total ((masses rows).map (fun x => x/denominator rows))=1 := by",
        "total ((masses rows).map (fun x => x/denominator rows))=0 := by",
    ),
    (
        "wrong_veto",
        "product r/denominator rows=0 := by",
        "product r/denominator rows=1 := by",
    ),
    (
        "weak_gibbs",
        "weight (a+b)=weight a*weight b",
        "weight (a+b)=weight a+weight b",
    ),
    (
        "candidate_constants",
        "product (experts.map coeff)*g.weight (energySum (experts.map (energy x))) := by",
        "g.weight (energySum (experts.map (energy x))) := by",
    ),
    (
        "wrong_fixture",
        "normalize sourceFixture=some [4/5,1/5]",
        "normalize sourceFixture=some [1/2,1/2]",
    ),
    (
        "invalid_fallback",
        "normalize disjoint=none",
        "normalize disjoint=some [1/2,1/2]",
    ),
    (
        "different_empty_experts",
        "normalize ([[],[]] : List (List Q))=some [1/2,1/2]",
        "normalize ([[],[]] : List (List Q))=none",
    ),
];
#[test]
fn false_lean_variants_rejected_after_successful_control() {
    let original = H.original();
    let good = H.compile(&original);
    assert!(good.ok(), "{}", good.out);
    for (name, from, to) in MUTANTS {
        assert_eq!(original.matches(from).count(), 1, "{name}");
        let bad = H.compile(&original.replacen(from, to, 1));
        assert!(!bad.ok(), "survived {name}");
        assert!(bad.code.is_some(), "inconclusive {name}");
    }
    println!("F4 LEAN MUTATIONS: 12 false variants rejected");
}
#[test]
fn custody_keeps_publication_and_open_exponential_obligation() {
    let c: Value = serde_json::from_slice(
        &fs::read(repo_root().join(format!("{DIR}source_custody.json"))).unwrap(),
    )
    .unwrap();
    for x in c["inputs"].as_array().unwrap() {
        assert_eq!(
            sha256_hex(&fs::read(recorded_path(&repo_root(), x["path"].as_str().unwrap())).unwrap()),
            x["sha256"].as_str().unwrap()
        );
    }
    assert_eq!(c["complete_f4_import"], false);
    assert_eq!(c["lggr_deletion_eligible"], false);
    assert_eq!(c["constructed_real_exponential"], false);
}
