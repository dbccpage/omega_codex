//! Scoped F2 interval proofs, exact extension comparisons and hypothesis controls.
//! Run with --include-ignored --test-threads=1 to execute the Lean checks.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{run_captured, Harness, Mutation, TempDir};
use codex_check_common::{repo_root, sha256_hex};
use std::{process::Command, time::Duration};

const DIR: &str = "dag/derivations/09_information/f2_interval_domain";
const H: Harness = Harness {
    prebuild: Some("WitnessedDifference.ActivationScore"),
    timeout: true,
    ..Harness::new(
        "lean4/WitnessedDifference/F2/IntervalDomain.lean",
        "IntervalDomainMutant.lean",
    )
};
const MUTANTS: &[Mutation] = &[
    ("nonpunctured", "x.val ≠ a.val → mag", "True → mag"),
    ("zero_radius", "∃ d, 0 < d ∧ ∀ x", "∃ d, 0 ≤ d ∧ ∀ x"),
    (
        "wrong_interval",
        "0 ≤ x ∧ x ≤ 1\ninstance",
        "0 ≤ x ∧ x ≤ 2\ninstance",
    ),
    (
        "left_boundary_allowed",
        "(ha : 0 < a.val) (ha1 : a.val < 1) (hd :",
        "(ha : 0 ≤ a.val) (ha1 : a.val < 1) (hd :",
    ),
    (
        "right_boundary_allowed",
        "(ha : 0 < a.val) (ha1 : a.val < 1) (hd :",
        "(ha : 0 < a.val) (ha1 : a.val ≤ 1) (hd :",
    ),
    (
        "wrong_score_sign",
        "HasUnitDerivAt (score C D) a (c*(1-D a)-C a*d)",
        "HasUnitDerivAt (score C D) a (c*(1-D a)+C a*d)",
    ),
    (
        "outside_extension_used_inside",
        "then f ⟨x,hx⟩ else 0",
        "then 0 else 0",
    ),
    (
        "cusp_differentiable",
        "theorem cusp_unit_no_derivative : ¬ ∃ v : Q,",
        "theorem cusp_unit_no_derivative : ∃ v : Q,",
    ),
];

fn read(name: &str) -> String {
    std::fs::read_to_string(recorded_path(&repo_root(), std::path::Path::new(DIR).join(name)))
        .unwrap()
        .replace("\r\n", "\n")
}

#[test]
fn source_custody_and_anchors() {
    H.assert_table_well_formed(MUTANTS);
    let m: serde_json::Value = serde_json::from_str(&read("sources.json")).unwrap();
    for i in m["inputs"].as_array().unwrap() {
        let p = i["path"].as_str().unwrap();
        let bytes = std::fs::read(recorded_path(&repo_root(), p)).unwrap();
        assert_eq!(sha256_hex(&bytes), i["sha256"].as_str().unwrap(), "{p}");
    }
    assert_eq!(m["complete_f2_import"], false);
    assert_eq!(m["lggr_deletion_eligible"], false);
    assert_eq!(m["registered_der_node"], serde_json::Value::Null);
}

#[test]
#[ignore = "executes Lean and checks every theorem's actual axiom dependencies"]
fn proof_receipt() {
    let mut text = H.original();
    let names: Vec<_> = text
        .lines()
        .filter_map(|l| l.strip_prefix("theorem "))
        .map(|l| l.split_whitespace().next().unwrap().to_owned())
        .collect();
    assert_eq!(names.len(), 24);
    for n in &names {
        text.push_str(&format!("\n#print axioms F2IntervalDomain.{n}\n"));
    }
    let result = H.compile(&text);
    assert!(result.ok(), "{}", result.out);
    assert_eq!(result.out.replace("\r\n", "\n"), read("axioms.txt"));
    for line in result.out.lines() {
        if let Some((_, axioms)) = line.split_once(" depends on axioms: [") {
            let axioms = axioms.strip_suffix(']').expect("closed axiom list");
            for axiom in axioms.split(',').map(str::trim) {
                assert!(
                    matches!(axiom, "propext" | "Quot.sound"),
                    "unapproved axiom: {axiom}"
                );
            }
        } else {
            assert!(
                line.ends_with(" does not depend on any axioms"),
                "unexpected report: {line}"
            );
        }
    }
}

#[test]
#[ignore = "compiles the original and eight false definition/statement variants"]
fn statement_mutations() {
    H.assert_table_well_formed(MUTANTS);
    let original = H.original();
    let good = H.compile(&original);
    assert!(good.ok(), "{}", good.out);
    for (label, old, new) in MUTANTS {
        let bad = H.compile(&original.replacen(old, new, 1));
        assert!(bad.code.is_some(), "{label}: inconclusive process failure");
        assert!(
            !bad.ok() && bad.out.contains("error"),
            "{label}: {}",
            bad.out
        );
    }
}

// Independent bounded exact arithmetic: fixed fixture inputs only; checked products.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q(i128, i128);
impl Q {
    fn new(mut n: i128, mut d: i128) -> Self {
        assert_ne!(d, 0);
        if d < 0 {
            n = n.checked_neg().unwrap();
            d = d.checked_neg().unwrap();
        }
        let (mut a, mut b) = (n.checked_abs().unwrap(), d);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        Self(n / a, d / a)
    }
    fn add(self, q: Self) -> Self {
        Self::new(
            self.0
                .checked_mul(q.1)
                .unwrap()
                .checked_add(q.0.checked_mul(self.1).unwrap())
                .unwrap(),
            self.1.checked_mul(q.1).unwrap(),
        )
    }
    fn sub(self, q: Self) -> Self {
        self.add(Self(q.0.checked_neg().unwrap(), q.1))
    }
    fn mul(self, q: Self) -> Self {
        Self::new(
            self.0.checked_mul(q.0).unwrap(),
            self.1.checked_mul(q.1).unwrap(),
        )
    }
    fn div(self, q: Self) -> Self {
        assert_ne!(q.0, 0);
        Self::new(
            self.0.checked_mul(q.1).unwrap(),
            self.1.checked_mul(q.0).unwrap(),
        )
    }
    fn abs(self) -> Self {
        Self(self.0.checked_abs().unwrap(), self.1)
    }
    fn lt(self, q: Self) -> bool {
        self.0.checked_mul(q.1).unwrap() < q.0.checked_mul(self.1).unwrap()
    }
    fn unit(self) -> bool {
        self.0 >= 0 && self.0 <= self.1
    }
    fn text(self) -> String {
        format!("{}/{}", self.0, self.1)
    }
}
const ZERO: Q = Q(0, 1);
const ONE: Q = Q(1, 1);
fn poly(x: Q) -> Q {
    x.mul(ONE.sub(x))
}
fn ext_id(x: Q) -> Q {
    if x.unit() {
        x
    } else {
        ZERO
    }
}
fn ext_score(x: Q) -> Q {
    if x.unit() {
        poly(x)
    } else {
        ZERO
    }
}
fn ext_capability(x: Q) -> Q {
    if x.unit() {
        x.mul(x).add(ONE)
    } else {
        ZERO
    }
}
fn dq(f: fn(Q) -> Q, a: Q, h: Q) -> Q {
    f(a.add(h)).sub(f(a)).div(h)
}

fn table() -> String {
    let mut rows = Vec::new();
    for (i, a) in [ZERO, Q(1, 4), Q(1, 2), Q(3, 4), ONE]
        .into_iter()
        .enumerate()
    {
        for (j, h) in [
            Q(-2, 1),
            Q(-1, 2),
            Q(-1, 8),
            Q(-1, 16),
            Q(1, 16),
            Q(1, 8),
            Q(1, 2),
            Q(2, 1),
        ]
        .into_iter()
        .enumerate()
        {
            let x = a.add(h);
            let safe = ZERO.lt(a) && a.lt(ONE) && h.abs().lt(a) && h.abs().lt(ONE.sub(a));
            if safe {
                assert_eq!(dq(ext_id, a, h), ONE);
                assert_eq!(dq(ext_score, a, h), dq(poly, a, h));
            }
            let qs = [
                x,
                ext_id(x),
                x.abs(),
                ext_capability(x),
                ext_score(x),
                poly(x),
                dq(ext_id, a, h),
                dq(|x| x, a, h),
                dq(Q::abs, a, h),
                dq(ext_score, a, h),
                dq(poly, a, h),
                if safe { ONE } else { ZERO },
            ];
            rows.push(format!(
                "I {i} {j} {}",
                qs.into_iter().map(Q::text).collect::<Vec<_>>().join(" ")
            ));
        }
    }
    rows.join("\n") + "\n"
}

#[test]
fn exact_controls() {
    assert_eq!(table().lines().count(), 40);
    assert_eq!(dq(Q::abs, ZERO, Q(1, 16)), ONE);
    assert_eq!(dq(Q::abs, ZERO, Q(-1, 16)), Q(-1, 1));
    assert_eq!(dq(|x| x, ZERO, Q(-1, 16)), ONE);
    assert_eq!(ext_score(Q(1, 2)), Q(1, 4));
    assert_eq!(ext_capability(ZERO), ONE);
    assert_eq!(ext_capability(ONE), Q(2, 1));
    assert_ne!(ext_score(Q(2, 1)), poly(Q(2, 1)));
    assert_ne!(ext_id(Q(-1, 1)), Q(-1, 1));
}

#[test]
#[ignore = "runs the actual Lean extension definitions against exact Rust arithmetic"]
fn executable_agreement_and_corruptions() {
    let compiled = H.compile(&H.original());
    assert!(compiled.ok(), "{}", compiled.out);
    let dir = TempDir::new("f2-interval-oracle");
    let source = dir.0.join("IntervalOracle.lean");
    let input = dir.0.join("comparison.tsv");
    std::fs::write(
        &source,
        format!("{}\n{}", H.original(), read("OracleSuffix.lean")),
    )
    .unwrap();
    let run = |text: &str| {
        std::fs::write(&input, text).unwrap();
        let mut cmd = Command::new("lake");
        cmd.args(["env", "lean", "--run"])
            .arg(&source)
            .arg(&input)
            .current_dir(repo_root());
        run_captured(cmd, Some(Duration::from_secs(120)))
    };
    let good = table();
    let r = run(&good);
    assert!(r.ok(), "{}", r.out);
    assert_eq!(
        r.out.trim(),
        "F2 INTERVAL VERIFIED: 40 rows; interior, boundary, outside and both increment signs"
    );
    assert_eq!(good, read("comparison.tsv"));
    let rows: Vec<_> = good.lines().map(str::to_owned).collect();
    let mut bads = Vec::new();
    for col in 0..15 {
        let mut rs = rows.clone();
        let mut fs: Vec<_> = rs[0].split(' ').map(str::to_owned).collect();
        fs[col] = "999/1".into();
        rs[0] = fs.join(" ");
        bads.push(rs.join("\n") + "\n");
    }
    bads.push(rows[..39].join("\n") + "\n");
    bads.push(good.trim_end().to_owned());
    let mut rs = rows.clone();
    rs.swap(0, 1);
    bads.push(rs.join("\n") + "\n");
    let mut rs = rows.clone();
    rs[1] = rs[0].clone();
    bads.push(rs.join("\n") + "\n");
    assert_eq!(bads.len(), 19);
    for bad in bads {
        let r = run(&bad);
        assert!(r.code.is_some(), "inconclusive oracle failure");
        assert!(!r.ok() && r.out.contains("f2-interval:"), "{}", r.out);
    }
}
