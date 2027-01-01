//! Unadmitted rounding proposal: exact finite tests, not a Lean theorem.
//! Related source claim LGGR-P003-C6 motivates the scalar comparison only.
//! Replays the original 300 seeded fresh trees and 50 non-fresh inputs.
use lggr_derivations::{q, q_from_json, Q};
use num_traits::{Signed, Zero};
use serde_json::Value;

fn dot(a: &[Q], b: &[Q]) -> Q {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}
fn rotate(v: &[Q], p: usize, c: usize, cs: &Q, sn: &Q, derivative: bool) -> Vec<Q> {
    let mut w = if derivative {
        vec![q(0); v.len()]
    } else {
        v.to_vec()
    };
    if derivative {
        w[p] = -sn * &v[p] - cs * &v[c];
        w[c] = cs * &v[p] - sn * &v[c];
    } else {
        w[p] = cs * &v[p] - sn * &v[c];
        w[c] = sn * &v[p] + cs * &v[c];
    }
    w
}
fn build(n: usize, steps: &[(usize, usize)], ts: &[Q]) -> (Vec<Q>, Vec<Vec<Q>>, Vec<Q>) {
    assert_eq!(steps.len(), ts.len());
    let trig: Vec<_> = ts
        .iter()
        .map(|t| {
            let d = q(1) + t * t;
            ((q(1) - t * t) / &d, q(2) * t / d)
        })
        .collect();
    let mut initial = vec![q(0); n];
    initial[0] = q(1);
    let mut states = vec![initial];
    for ((p, c), (cs, sn)) in steps.iter().zip(&trig) {
        states.push(rotate(states.last().unwrap(), *p, *c, cs, sn, false));
    }
    let mut cols = Vec::new();
    let mut weights = Vec::new();
    for (k, ((p, c), (cs, sn))) in steps.iter().zip(&trig).enumerate() {
        let mut w = rotate(&states[k], *p, *c, cs, sn, true);
        for ((a, b), (co, si)) in steps[k + 1..].iter().zip(&trig[k + 1..]) {
            w = rotate(&w, *a, *b, co, si, false);
        }
        cols.push(w);
        weights.push(states[k][*p].clone());
    }
    (states.pop().unwrap(), cols, weights)
}
fn corpus() -> Value {
    serde_json::from_str(include_str!(
        "../../../../dag/derivations/lggr/05_observer_floor/tree_fixtures.json"
    ))
    .unwrap()
}
fn input(v: &Value) -> (usize, Vec<(usize, usize)>, Vec<Q>) {
    (
        v["n"].as_u64().unwrap() as usize,
        v["steps"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| {
                (
                    s[0].as_u64().unwrap() as usize,
                    s[1].as_u64().unwrap() as usize,
                )
            })
            .collect(),
        v["ts"]
            .as_array()
            .unwrap()
            .iter()
            .map(|x| q_from_json(x).unwrap())
            .collect(),
    )
}

#[test]
fn rounding_original_fresh_corpus_exact_identities() {
    let data = corpus();
    let rows = data["fresh"].as_array().unwrap();
    assert_eq!(rows.len(), 300);
    let (mut strict, mut equal) = (0, 0);
    for row in rows {
        let (n, steps, ts) = input(row);
        let mut seen = std::collections::BTreeSet::from([0]);
        for (p, c) in &steps {
            assert!(seen.contains(p));
            assert!(seen.insert(*c));
        }
        let (u, cols, a) = build(n, &steps, &ts);
        assert_eq!(dot(&u, &u), q(1));
        for (j, col) in cols.iter().enumerate() {
            assert_eq!(dot(col, col), &a[j] * &a[j]);
            assert!(dot(col, &u).is_zero());
            for other in &cols[j + 1..] {
                assert!(dot(col, other).is_zero());
            }
        }
        let eps: Vec<_> = row["eps"]
            .as_array()
            .unwrap()
            .iter()
            .map(|x| q_from_json(x).unwrap())
            .collect();
        assert_eq!(eps.len(), cols.len());
        let delta: Vec<Q> = (0..n)
            .map(|i| eps.iter().zip(&cols).map(|(e, c)| e * &c[i]).sum())
            .collect();
        let weighted: Vec<_> = a.iter().zip(eps).map(|(a, e)| a * e).collect();
        let quad: Q = weighted.iter().map(|w| w * w).sum();
        let linear: Q = weighted.iter().map(|w| w.abs()).sum();
        assert_eq!(dot(&delta, &delta), quad);
        if weighted.iter().filter(|w| !w.is_zero()).count() <= 1 {
            assert_eq!(quad, &linear * &linear);
            equal += 1;
        } else {
            assert!(quad < &linear * &linear);
            strict += 1;
        }
    }
    assert!(strict > 0 && equal > 0);
}

#[test]
fn rounding_quarter_turn_sharp_gap() {
    for k in [2, 3, 5, 8] {
        let steps: Vec<_> = (1..=k).map(|j| (j - 1, j)).collect();
        let (u, cols, a) = build(k + 1, &steps, &vec![q(1); k]);
        assert_eq!(u[k], q(1));
        assert!(u[..k].iter().all(Zero::is_zero));
        assert_eq!(a, vec![q(1); k]);
        for i in 0..k {
            for j in 0..k {
                assert_eq!(dot(&cols[i], &cols[j]), q((i == j) as i64));
            }
        }
        let delta: Vec<Q> = (0..=k)
            .map(|i| cols.iter().map(|c| &c[i] / q(7)).sum())
            .collect();
        assert_eq!(dot(&delta, &delta), q(k as i64) / q(49));
        assert_eq!(
            (q(k as i64) / q(7)).pow(2) / dot(&delta, &delta),
            q(k as i64)
        );
    }
}

#[test]
fn rounding_nonfresh_negative_controls() {
    let (_, cols, _) = build(2, &[(0, 1), (0, 1)], &[q(1) / q(2), q(1) / q(2)]);
    assert!(!dot(&cols[0], &cols[1]).is_zero());
    let data = corpus();
    let rows = data["nonfresh"].as_array().unwrap();
    assert_eq!(rows.len(), 50);
    let broken = rows
        .iter()
        .filter(|row| {
            let (n, s, t) = input(row);
            let (_, c, _) = build(n, &s, &t);
            (0..c.len()).any(|i| (i + 1..c.len()).any(|j| !dot(&c[i], &c[j]).is_zero()))
        })
        .count();
    assert!(broken > 25);
}
