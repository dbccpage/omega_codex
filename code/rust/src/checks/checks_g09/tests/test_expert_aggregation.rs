use codex_check_common::recorded_path;
use checks_g09::expert_aggregation::{
    mixture_of_experts_pass as vote, product_of_experts_pass as hard, AggregationError as Error,
    VerdictInput as V,
};
use checks_g09::lean_mutation::{Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
use serde_json::Value;
use std::{fs, process::Command};
const DIR: &str = "dag/derivations/09_information/der_9129/evidence/";
const LEAN_DIR: &str = "lean4/DerivationSources/09_information/der_9129/evidence/";
fn bits(xs: &[i128]) -> Vec<V> {
    xs.iter().copied().map(V::Integer).collect()
}
fn fraction(n: u64, d: u64) -> String {
    assert!(d > 0);
    let (mut a, mut b) = (n, d);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    format!("{}/{}", n / a, d / a)
}
fn census() -> String {
    let mut out = String::new();
    let mut supported = 0;
    let mut disagreement = 0;
    for n in 1_u32..=4 {
        for mask in 0..2_u64.pow(n) {
            for ix in 0..3_u64.pow(n) {
                let bs: Vec<u64> = (0..n).map(|j| (mask >> j) & 1).collect();
                let ws: Vec<u64> = (0..n).map(|j| ix / 3_u64.pow(j) % 3).collect();
                let denominator: u64 = ws.iter().sum();
                let numerator: u64 = bs.iter().zip(&ws).map(|(b, w)| b * w).sum();
                let hard_expected = bs.iter().all(|&b| b == 1);
                let inputs: Vec<V> = bs.iter().map(|&b| V::Integer(b as i128)).collect();
                let weights: Vec<f64> = ws.iter().map(|&w| w as f64).collect();
                assert_eq!(hard(&inputs).unwrap(), hard_expected);
                for ti in 0..=4_u64 {
                    // Independent exact integer inequality, no floating oracle.
                    let vote_expected = denominator > 0 && 4 * numerator >= ti * denominator;
                    let got = vote(&inputs, &weights, ti as f64 / 4.).unwrap();
                    assert_eq!(
                        got, vote_expected,
                        "n={n} mask={mask} weights={ix} threshold={ti}"
                    );
                    if denominator > 0 {
                        supported += 1;
                        assert!(!hard_expected || got);
                        // Both truth labels, so opposite FA/FR bounds are checked.
                        for truth in [false, true] {
                            assert!(u8::from(hard_expected && !truth) <= u8::from(got && !truth));
                            assert!(u8::from(!got && truth) <= u8::from(!hard_expected && truth));
                        }
                    }
                    if hard_expected != got {
                        disagreement += 1;
                    }
                    out += &format!(
                        "E {n} {mask} {ix} {ti} {} {} {} {} {} {} {}\n",
                        bs.iter().map(u64::to_string).collect::<String>(),
                        ws.iter().map(u64::to_string).collect::<String>(),
                        fraction(numerator, 1),
                        fraction(denominator, 1),
                        if denominator == 0 {
                            "NONE".into()
                        } else {
                            fraction(numerator, denominator)
                        },
                        u8::from(hard_expected),
                        u8::from(got)
                    );
                }
            }
        }
    }
    assert_eq!(out.lines().count(), 7770);
    assert_eq!(supported, 7620);
    assert!(disagreement > 0);
    out
}
#[test]
fn published_examples_and_opposite_error_pressures() {
    for (v, expected) in [
        (vec![1, 1, 1], true),
        (vec![1, 0, 1], false),
        (vec![0, 0, 0], false),
        (vec![], true),
    ] {
        assert_eq!(hard(&bits(&v)), Ok(expected));
    }
    for (v, w, t, expected) in [
        (vec![1, 1, 0], vec![1., 1., 1.], 0.5, true),
        (vec![1, 0, 0], vec![1., 1., 1.], 0.5, false),
        (vec![1, 0, 0], vec![0.8, 0.1, 0.1], 0.5, true),
        (vec![0, 1, 1], vec![0.8, 0.1, 0.1], 0.5, false),
        (vec![1, 1], vec![0., 0.], 0., false),
        (vec![1, 1], vec![1e308, 1e308], 0.5, true),
        (vec![0, 1], vec![1e308, 1e308], 0.5, true),
        (vec![0, 1], vec![1e308, 1e308], 0.5000001, false),
        (vec![1, 0], vec![1., 0.], 1., true),
        (vec![0, 0], vec![1., 1.], 0., true),
        (vec![1], vec![f64::from_bits(1)], 1., true),
        (vec![1], vec![-0.], 0., false),
    ] {
        assert_eq!(vote(&bits(&v), &w, t), Ok(expected));
    }
    let reports = bits(&[1, 0, 0]);
    let h = hard(&reports).unwrap();
    let m = vote(&reports, &[0.8, 0.1, 0.1], 0.5).unwrap();
    assert!(!h && m);
    // Same reports: hard is correct for a negative truth, mixture for positive.
    assert_eq!((h != false, m != false), (false, true));
    assert_eq!((h != true, m != true), (true, false));
    assert_eq!(hard(&[V::Bool(true), V::Integer(1)]), Ok(true));
}
#[test]
fn exact_source_input_types_and_validation_order() {
    for (v, expected) in [
        (V::Integer(2), Error::VerdictValue { index: 1 }),
        (V::Integer(-1), Error::VerdictValue { index: 1 }),
        (V::Float(0.), Error::VerdictType { index: 1 }),
        (V::Float(1.), Error::VerdictType { index: 1 }),
        (V::Float(0.5), Error::VerdictType { index: 1 }),
        (V::Float(f64::NAN), Error::VerdictType { index: 1 }),
        (V::Float(f64::INFINITY), Error::VerdictType { index: 1 }),
        (V::Other, Error::VerdictType { index: 1 }),
    ] {
        assert_eq!(hard(&[V::Integer(0), v]), Err(expected.clone()));
        assert_eq!(vote(&[V::Integer(0), v], &[0., 0.], 0.), Err(expected));
    }
    assert_eq!(vote(&[], &[1.], f64::NAN), Err(Error::LengthMismatch));
    assert_eq!(vote(&[], &[], f64::NAN), Err(Error::EmptyEnsemble));
    for t in [-1., 1.00001, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(
            vote(&[V::Float(1.)], &[-1.], t),
            Err(Error::InvalidThreshold)
        );
    }
    assert_eq!(
        vote(&[V::Integer(2)], &[-1.], 0.5),
        Err(Error::VerdictValue { index: 0 })
    );
    for w in [-1., f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(
            vote(&bits(&[0, 1]), &[0., w], 0.),
            Err(Error::InvalidWeight { index: 1 })
        );
    }
    assert_eq!(
        vote(&[V::Integer(2), V::Integer(0)], &[1., 1.], 0.5),
        Err(Error::VerdictValue { index: 0 })
    );
}
#[test]
fn exact_census_matches_actual_lean_and_rejects_corruption() {
    let root = repo_root();
    let build = Command::new("lake")
        .args(["build", "WitnessedDifference.ExpertAggregation"])
        .current_dir(&root)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let text = census();
    let work = root.join(format!(".lake/f5-experts-{}.tsv", std::process::id()));
    let run = |t: &str| {
        fs::write(&work, t).unwrap();
        let r = Command::new("lake")
            .args(["env", "lean", "--run"])
            .arg(format!("{LEAN_DIR}ExpertOracle.lean"))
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
    assert!(r
        .1
        .contains("F5 EXPERTS VERIFIED: 7770 exact cases; 7620 positive-total cases"));
    println!("{}", r.1.trim());
    let rows: Vec<_> = text.lines().map(str::to_owned).collect();
    let mut bads = vec![
        text.trim_end().to_string(),
        text.clone() + "\n",
        rows[..7769].join("\n") + "\n",
    ];
    for field in 0..12 {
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
    bads.push(text.replacen("0/1", "0/2", 1));
    bads.push(text.replacen("0/1", "0/0", 1));
    bads.push(text.replacen("E 1 0 0 0", "E 01 0 0 0", 1));
    assert_eq!(bads.len(), 20);
    for (i, b) in bads.iter().enumerate() {
        let r = run(b);
        assert!(
            !r.0 && r.1.contains("f5-experts:"),
            "corruption {i}: {}",
            r.1
        );
    }
    println!("F5 TABLE MUTATIONS: 20 corruptions rejected");
    let fixture = root.join(format!("{DIR}comparison.tsv"));
    if std::env::var("OMEGA_F5_RECORD").as_deref() == Ok("1") {
        assert!(!fixture.exists());
        fs::write(&fixture, &text).unwrap();
    }
    assert_eq!(fs::read_to_string(fixture).unwrap(), text);
}
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.ExpertAggregation"),
    timeout: true,
    ..Harness::new(
        "lean4/WitnessedDifference/ExpertAggregation.lean",
        "ExpertMutant.lean",
    )
};
const MUTANTS: &[Mutation] = &[
    ("disjunction", "xs.all Prod.fst", "xs.any Prod.fst"),
    (
        "reversed_mass",
        "total (xs.map (fun p => if p.1 then p.2 else 0))",
        "total (xs.map (fun p => if p.1 then 0 else p.2))",
    ),
    (
        "strict_threshold",
        "decide (theta≤score xs)",
        "decide (theta<score xs)",
    ),
    (
        "zero_total_accepts",
        "then decide (theta≤score xs) else false",
        "then decide (theta≤score xs) else true",
    ),
    ("wrong_score_bound", "score xs≤1 := by", "score xs≤0 := by"),
    ("wrong_all_accept", "score xs=1 := by", "score xs=0 := by"),
    (
        "false_accept_counts",
        "predicted x && !truth x",
        "predicted x && truth x",
    ),
    (
        "false_reject_counts",
        "truth x && !predicted x",
        "truth x && predicted x",
    ),
    (
        "wrong_source_case",
        "hard sourceAsymmetric=false ∧ vote (1/2) sourceAsymmetric=true",
        "hard sourceAsymmetric=true ∧ vote (1/2) sourceAsymmetric=true",
    ),
    (
        "zero_weight_veto",
        "vote (1:Q) [(true,1),(false,0)]=true",
        "vote (1:Q) [(true,1),(false,0)]=false",
    ),
];
#[test]
fn false_lean_variants_rejected_after_successful_control() {
    H.assert_table_well_formed(MUTANTS);
    let original = H.original();
    let good = H.compile(&original);
    assert!(good.ok(), "{}", good.out);
    for (name, from, to) in MUTANTS {
        let bad = H.compile(&original.replacen(from, to, 1));
        assert!(!bad.ok(), "survived {name}");
        assert!(bad.code.is_some(), "inconclusive {name}");
    }
    println!("F5 LEAN MUTATIONS: 10 false variants rejected");
}
#[test]
fn custody_retains_positioning_and_source_boundary() {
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
    assert_eq!(c["source_claim_status"], "Positioning");
    assert_eq!(c["empirical_dominance_claim"], false);
    assert_eq!(c["normalized_distribution_ranking_theorem"], false);
    assert_eq!(c["lggr_deletion_eligible"], false);
}
