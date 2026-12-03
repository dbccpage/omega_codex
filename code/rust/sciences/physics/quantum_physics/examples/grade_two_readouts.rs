//! Exact fixture replay for OWE-4456, 4691, 4706, 6349, 6350 and 6365.
use engine_homology::finite_cliques::cliques;
use engine_number_theory::rational::{ri, rq, Rational};
use engine_quantum_physics::stochastic_unitary_boundary::{two_state_embedding, TwoStateEmbedding};
use engine_solvers::finite_geometry as rays;
use engine_quantum_physics::sector_conditioning::condition_weights;
use linear_algebra::backend::basic_matrix::BasicMatrix;
use linear_algebra::exact_field::{elimination as elim, matrix as mx};
use num_traits::{One, Signed};
use serde::Deserialize;

type Matrix = BasicMatrix<Rational>;
macro_rules! fixture {
    ($name:literal) => {
        include_str!(concat!(
            "../../../../../../dag/derivations/integration/grade2_agent4/fixtures/",
            $name
        ))
    };
}

#[derive(Deserialize)]
struct Case {
    local_dims: Vec<usize>,
    terms: Vec<Term>,
}
#[derive(Deserialize)]
struct Term {
    support: [usize; 2],
    matrix: Vec<Vec<[String; 2]>>,
    weight: String,
}

fn projectors(input: &str) -> Vec<Matrix> {
    let case: Case = serde_json::from_str(input).unwrap();
    assert_eq!(case.local_dims, [2, 2, 2]);
    case.terms
        .iter()
        .map(|t| {
            let [a, b] = t.support;
            assert!(a < b && b < 3);
            assert_eq!(t.weight, "1");
            let spectator_mask = 1 << (a + b - 1);
            let local = |x: usize| 2 * ((x >> (2 - a)) & 1) + ((x >> (2 - b)) & 1);
            let p = mx::from_fn(8, 8, |i, j| {
                let [real, imag] = &t.matrix[local(i)][local(j)];
                assert_eq!(imag, "0");
                if (i ^ j) & spectator_mask == 0 {
                    real.parse().unwrap()
                } else {
                    ri(0)
                }
            })
            .unwrap();
            assert_eq!(mx::multiply(&p, &p).unwrap(), p);
            assert_eq!(mx::transpose(&p).unwrap(), p);
            p
        })
        .collect()
}

fn stack(terms: &[Matrix], indices: &[usize]) -> Matrix {
    mx::from_fn(8 * indices.len(), 8, |r, c| {
        terms[indices[r / 8]].get(r % 8, c).unwrap()
    })
    .unwrap()
}

fn projectors_and_kernels() {
    let terms = projectors(fixture!("poison_02_pairwise_satisfiable_frustrated.json"));
    let example = projectors(fixture!("example_03_triplet_triangle_frustrated.json"));
    for t in &terms {
        assert_eq!(elim::rank(t).unwrap(), 6);
        assert_eq!(elim::kernel_basis(t).unwrap().len(), 2);
        assert!(example.contains(t));
    }
    assert_eq!(example.len(), 3);
    for selected in [&[0, 1][..], &[0, 2], &[1, 2], &[0, 1, 2]] {
        let s = stack(&terms, selected);
        assert_eq!(elim::rank(&s).unwrap(), 8);
        let st = mx::transpose(&s).unwrap();
        let gram = mx::multiply(&st, &s).unwrap();
        let left = mx::multiply(&elim::inverse(&gram).unwrap(), &st).unwrap();
        let m = if selected.len() == 2 { 6 } else { 9 };
        let ml = mx::scale(&left, &ri(m)).unwrap();
        assert!(ml.as_slice().iter().all(Rational::is_integer));
        if selected.len() == 2 {
            assert!(ml.as_slice().iter().all(|a| a.abs() <= ri(5)));
        }
        assert_eq!(
            mx::multiply(&ml, &mx::scale(&s, &ri(2)).unwrap()).unwrap(),
            mx::scale(&mx::identity(8).unwrap(), &ri(2 * m)).unwrap()
        );
    }
    let s = stack(
        &projectors(fixture!("poison_01_entangled_only_kernel.json")),
        &[0, 1, 2, 3],
    );
    let basis = elim::kernel_basis(&s).unwrap();
    let products: Vec<Vec<_>> = [2, 4]
        .iter()
        .map(|&j| (0..8).map(|i| ri(i64::from(i == j))).collect())
        .collect();
    assert_eq!(basis, products);
}

fn custody_ledger() {
    let ledger = include_str!("../../../../../../dag/derivations/tfqm/derivations/10_finite_qm_core/sources/finite_quantum_mechanics_claim_ledger.md");
    let mut ids = std::collections::BTreeSet::new();
    for line in ledger.lines() {
        let Some(row) = line.strip_prefix("| ") else {
            continue;
        };
        let Some((id, rest)) = row.split_once(" | ") else {
            continue;
        };
        if id.starts_with(|c: char| c.is_ascii_digit()) && rest.contains(" | UNTYPED | ") {
            assert!(ids.insert(id), "duplicate claim {id}");
        }
    }
    assert_eq!(ids.len(), 48);
}

fn observer_ranks() {
    let source: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../../../atlas/archive/001_witnessed_difference_programme/code/observer_completion/observer_completion_certificates.json"
    )).unwrap();
    for (name, expected) in [
        ("three_patch", (15, 12, 12)),
        ("coupled_lggr_v", (2, 2, 2)),
        ("coupled_projection", (2, 2, 2)),
    ] {
        let case = source["cases"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["name"] == name)
            .unwrap();
        let read = |key: &str| -> Matrix {
            let m = &case[key];
            mx::from_fn(
                m["rows"].as_u64().unwrap() as usize,
                m["cols"].as_u64().unwrap() as usize,
                |i, j| m["data"][i][j].as_str().unwrap().parse().unwrap(),
            )
            .unwrap()
        };
        let q = read("Q");
        let d = read("d0");
        let b = elim::rank(&d).unwrap();
        let r = elim::rank(&q).unwrap();
        let qr = elim::rank(&mx::multiply(&q, &d).unwrap()).unwrap();
        assert_eq!((b, r, qr), expected);
        assert_eq!(
            (b - qr, q.cols() - r),
            if name == "three_patch" {
                (3, 6)
            } else {
                (0, 2)
            }
        );
    }
}

fn ray_census() {
    let c = rays::cabello();
    assert_eq!((c.rays, c.orthogonal_pairs, c.frames), (18, 63, 9));
    let graph = rays::adjacent(&rays::cabello_rays()).unwrap();
    assert_eq!(
        rays::coloring_count_small(&graph, &cliques(&graph, 4).unwrap()).unwrap(),
        0
    );
    let p = rays::peres();
    assert_eq!((p.rays, p.orthogonal_pairs, p.frames), (33, 72, 16));
    let e = rays::e8().configuration;
    assert_eq!((e.rays, e.frames), (120, 2025));
    assert_eq!(e.ray_frame_degrees, vec![135; 120]);
}

fn stochastic_witnesses() {
    let event = [true, true, false];
    let mix = |w: &[Rational]| {
        let average = (&w[1] + &w[2]) / ri(2);
        vec![w[0].clone(), average.clone(), average]
    };
    let input = [ri(1), ri(0), ri(1)];
    let conditioned = condition_weights(&input, &event).unwrap();
    assert_eq!(
        condition_weights(&conditioned, &event).unwrap(),
        conditioned
    );
    assert_eq!(mix(&conditioned), [ri(1), ri(0), ri(0)]);
    assert_eq!(
        condition_weights(&mix(&input), &event).unwrap(),
        [rq(2, 3), rq(1, 3), ri(0)]
    );
    for (a, b) in [
        (ri(0), ri(0)),
        (rq(1, 4), rq(1, 2)),
        (ri(0), rq(1, 2)),
        (ri(1), ri(0)),
        (ri(1), ri(1)),
    ] {
        let step = vec![vec![ri(1) - &a, a.clone()], vec![b.clone(), ri(1) - &b]];
        let det = ri(1) - a - b;
        match two_state_embedding(&step).unwrap() {
            TwoStateEmbedding::Identity => assert!(det.is_one()),
            TwoStateEmbedding::OnSemigroup {
                generator,
                parameter,
            } => {
                assert!(det.is_positive() && det < ri(1));
                assert_eq!(parameter, det);
                assert_eq!(generator.step(&parameter).unwrap(), step);
            }
            TwoStateEmbedding::NotEmbeddable { determinant } => {
                assert_eq!(det, determinant);
                assert!(!det.is_positive());
            }
        }
    }
}

// Every line of this DRAT trace is a RUP addition. Check it by falsifying
// its literals and propagating unit clauses to contradiction.
fn rup(clauses: &[Vec<i32>], lemma: &[i32]) -> bool {
    let mut values = [0i32; 10];
    for lit in lemma {
        values[lit.unsigned_abs() as usize] = -lit.signum();
    }
    loop {
        let mut changed = false;
        for c in clauses {
            if c.iter()
                .any(|l| values[l.unsigned_abs() as usize] == l.signum())
            {
                continue;
            }
            let mut open = c.iter().filter(|l| values[l.unsigned_abs() as usize] == 0);
            match (open.next(), open.next()) {
                (None, _) => return true,
                (Some(l), None) => {
                    values[l.unsigned_abs() as usize] = l.signum();
                    changed = true;
                }
                _ => {}
            }
        }
        if !changed {
            return false;
        }
    }
}

fn clause(line: &str) -> Vec<i32> {
    let mut c: Vec<i32> = line
        .split_whitespace()
        .map(|s| s.parse().unwrap())
        .collect();
    assert_eq!(c.pop(), Some(0));
    assert!(c.iter().all(|l| (1..=9).contains(&l.unsigned_abs())));
    c
}

fn vdw() {
    let case: serde_json::Value = serde_json::from_str(fixture!("c043_poison_04.json")).unwrap();
    assert_eq!(
        (
            &case["type"],
            &case["r"],
            &case["k"],
            &case["n"],
            &case["fixed"]
        ),
        (
            &"vdw".into(),
            &2.into(),
            &3.into(),
            &9.into(),
            &serde_json::json!([])
        )
    );
    let mut cnf = Vec::new();
    for a in 1..=9 {
        for d in 1..=(9 - a) / 2 {
            cnf.push(vec![-a, -(a + d), -(a + 2 * d)]);
            cnf.push(vec![a, a + d, a + 2 * d]);
        }
    }
    let mut lines = fixture!("w23.cnf").lines();
    assert_eq!(lines.next(), Some("p cnf 9 32"));
    assert_eq!(cnf, lines.map(clause).collect::<Vec<_>>());
    for line in fixture!("w23.drat").lines() {
        let lemma = clause(line);
        assert!(rup(&cnf, &lemma), "invalid RUP addition {line}");
        cnf.push(lemma);
    }
    assert!(cnf.last().unwrap().is_empty());
}

fn main() {
    custody_ledger();
    observer_ranks();
    projectors_and_kernels();
    stochastic_witnesses();
    vdw();
    ray_census();
    println!("projector kernels, stochastic readouts, DRAT and ray counts verified");
}
