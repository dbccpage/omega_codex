//! Retained finite mathematics, source comparison and independent certificates.
use lggr_derivations::{
    finite_geometry as geom,
    graph_repair::{self, Edge},
    linear, q, q_from_json, Q,
};
use num_traits::{Signed, Zero};
use serde_json::Value;

fn oracle() -> Value {
    serde_json::from_str(include_str!(
        "../../../../dag/derivations/lggr/12_python_retirement/source_oracle.json"
    ))
    .unwrap()
}
fn mat(v: &Value) -> linear::Matrix {
    linear::matrix_from_json(v).unwrap()
}
fn vecq(v: &Value) -> Vec<Q> {
    linear::vector_from_json(v).unwrap()
}

// LGGR-C14 and LGGR-C17. Source agreement is supplemented by an independent
// annihilator/dual-bound check and a brute-force primal grid on the small graph.
#[test]
fn retained_global_graph_repair_source_and_certificates() {
    let data = oracle();
    assert_eq!(data["graphs"].as_array().unwrap().len(), 31);
    for row in data["graphs"].as_array().unwrap() {
        let n = row["vertices"].as_u64().unwrap() as usize;
        let edges: Vec<_> = row["edges"]
            .as_array()
            .unwrap()
            .iter()
            .map(|e| Edge {
                from: e[0].as_u64().unwrap() as usize,
                to: e[1].as_u64().unwrap() as usize,
                value: q_from_json(&e[2]).unwrap(),
                weight: q_from_json(&e[3]).unwrap(),
            })
            .collect();
        let result = graph_repair::solve(n, &edges, 100).unwrap();
        assert_eq!(result.cost, q_from_json(&row["cost"]).unwrap());
        assert_eq!(row["certificate_status"], "OPTIMALITY_VERIFIED");
        let mut balance = vec![q(0); n];
        let mut primal = q(0);
        let mut dual = q(0);
        for (e, z) in edges.iter().zip(&result.dual) {
            assert!(z.abs() <= e.weight);
            balance[e.from] -= z;
            balance[e.to] += z;
            primal += &e.weight
                * (&e.value - (&result.potential[e.to] - &result.potential[e.from])).abs();
            dual += z * &e.value;
        }
        assert!(balance.iter().all(Zero::is_zero));
        assert_eq!(primal, dual);
        assert_eq!(primal, result.cost);
        if n == 3 {
            let mut brute: Option<Q> = None;
            for a in -4..=4 {
                for b in -4..=4 {
                    let x = [q(0), q(a), q(b)];
                    let v: Q = edges
                        .iter()
                        .map(|e| &e.weight * (&e.value - (&x[e.to] - &x[e.from])).abs())
                        .sum();
                    brute = Some(brute.map_or(v.clone(), |best| best.min(v)));
                }
            }
            assert_eq!(brute.unwrap(), result.cost);
        }
    }
}

#[test]
fn retained_graph_repair_rejects_invalid_and_uncertified_results() {
    assert_eq!(graph_repair::solve(0, &[], 0).unwrap().cost, q(0));
    let edge = Edge {
        from: 0,
        to: 1,
        value: q(2),
        weight: q(1),
    };
    assert!(graph_repair::solve(2, &[edge.clone()], 0).is_err());
    assert_eq!(
        graph_repair::solve(2, &[edge.clone()], 1).unwrap().cost,
        q(0)
    );
    assert!(graph_repair::solve(1, &[edge.clone()], 100).is_err());
    assert!(graph_repair::solve(
        2,
        &[Edge {
            weight: q(0),
            ..edge
        }],
        100
    )
    .is_err());
    // Parallel opposing edges and self-loops are not merged or cancelled away.
    let edges = [
        Edge {
            from: 0,
            to: 1,
            value: q(1),
            weight: q(1),
        },
        Edge {
            from: 1,
            to: 0,
            value: q(1),
            weight: q(1),
        },
        Edge {
            from: 1,
            to: 1,
            value: q(-3) / q(2),
            weight: q(2) / q(3),
        },
    ];
    assert_eq!(graph_repair::solve(2, &edges, 100).unwrap().cost, q(3));
}

// Existing Hodge inventory claims; these general rational cases do not promote
// the narrower concrete Lean propositions to general theorems.
#[test]
fn retained_hodge_source_and_orthogonal_decomposition() {
    let data = oracle();
    assert_eq!(data["complexes"].as_array().unwrap().len(), 7);
    for row in data["complexes"].as_array().unwrap() {
        let (d0, d1, h) = (mat(&row["d0"]), mat(&row["d1"]), vecq(&row["h"]));
        let got = geom::hodge(&d0, &d1, &h).unwrap();
        assert_eq!(got.exact, vecq(&row["exact"]));
        assert_eq!(got.coexact, vecq(&row["coexact"]));
        assert_eq!(got.harmonic, vecq(&row["harmonic"]));
        for i in 0..h.len() {
            assert_eq!(h[i], &got.exact[i] + &got.coexact[i] + &got.harmonic[i]);
        }
        assert!(geom::dot(&got.exact, &got.coexact).unwrap().is_zero());
        assert!(geom::dot(&got.exact, &got.harmonic).unwrap().is_zero());
        assert!(geom::dot(&got.coexact, &got.harmonic).unwrap().is_zero());
        assert!(linear::matvec(&linear::transpose(&d0), &got.harmonic)
            .unwrap()
            .iter()
            .all(Zero::is_zero));
        if !d1.is_empty() {
            assert!(linear::matvec(&d1, &got.harmonic)
                .unwrap()
                .iter()
                .all(Zero::is_zero));
        }
        assert_eq!(
            geom::dot(&h, &h).unwrap(),
            geom::dot(&got.exact, &got.exact).unwrap()
                + geom::dot(&got.coexact, &got.coexact).unwrap()
                + geom::dot(&got.harmonic, &got.harmonic).unwrap()
        );
        let divergence = linear::matvec(&linear::transpose(&d0), &h).unwrap();
        let mut lap = linear::matvec(&d0, &divergence).unwrap();
        let curl = if d1.is_empty() {
            vec![]
        } else {
            linear::matvec(&d1, &h).unwrap()
        };
        if !d1.is_empty() {
            for (v, u) in lap
                .iter_mut()
                .zip(linear::matvec(&linear::transpose(&d1), &curl).unwrap())
            {
                *v += u;
            }
        }
        assert_eq!(
            geom::dot(&h, &lap).unwrap(),
            geom::dot(&divergence, &divergence).unwrap() + geom::dot(&curl, &curl).unwrap()
        );
    }
    assert!(geom::hodge(&vec![vec![q(1)]], &vec![vec![q(1)]], &[q(1)]).is_err());
    assert!(geom::hodge(&vec![vec![q(1)]], &vec![], &[]).is_err());
    assert!(geom::dot(&[q(1)], &[]).is_err());
}

#[test]
fn retained_realizable_blindspot_source_and_witness() {
    let data = oracle();
    for row in data["soundness"].as_array().unwrap() {
        let (d, qm) = (mat(&row["d"]), mat(&row["q"]));
        let got = geom::soundness(&d, &qm, &(q(7) / q(3))).unwrap();
        assert_eq!(
            got.ambient_blindspot_dimension,
            row["ambient"].as_u64().unwrap() as usize
        );
        assert_eq!(
            got.realizable_blindspot_dimension,
            row["realizable"].as_u64().unwrap() as usize
        );
        if let Some(s) = got.stealth_assignment {
            assert_eq!(s, vecq(&row["stealth"]));
            let defect = linear::matvec(&d, &s).unwrap();
            assert_eq!(defect.iter().map(Signed::abs).sum::<Q>(), q(7) / q(3));
            assert!(linear::matvec(&qm, &defect)
                .unwrap()
                .iter()
                .all(Zero::is_zero));
        } else {
            assert_eq!(got.realizable_blindspot_dimension, 0);
        }
    }
    assert!(geom::soundness(&vec![vec![q(1)]], &vec![vec![q(1)]], &q(0)).is_err());
}

#[test]
fn retained_gram_and_nullspace_census() {
    for a in -1..=1 {
        for b in -1..=1 {
            for c in -1..=1 {
                for d in -1..=1 {
                    let m = vec![vec![q(a), q(b)], vec![q(c), q(d)]];
                    let basis = geom::nullspace(&m).unwrap();
                    assert_eq!(basis.len() + linear::rank(&m).unwrap(), 2);
                    for v in &basis {
                        assert!(linear::matvec(&m, v).unwrap().iter().all(Zero::is_zero));
                    }
                    for x in -1..=1 {
                        for y in -1..=1 {
                            let v = [q(x), q(y)];
                            let (e, g) = geom::gram_energies(&m, &v).unwrap();
                            assert_eq!(e, g);
                            assert_eq!(
                                e.is_zero(),
                                linear::matvec(&m, &v).unwrap().iter().all(Zero::is_zero)
                            );
                        }
                    }
                }
            }
        }
    }
    assert!(geom::nullspace(&vec![]).is_err());
    assert!(geom::gram_energies(&vec![vec![q(1)], vec![]], &[q(1)]).is_err());
}
