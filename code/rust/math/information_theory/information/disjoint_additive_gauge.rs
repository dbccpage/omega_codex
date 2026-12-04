//! DER-11040. Gauges that add up over disjoint supports.
//!
//! Lean module mirrored: `WitnessedDifference.DisjointAdditiveGauge`
//! (`fm/lean/Math/WitnessedDifference/DisjointAdditiveGauge.lean`): `Disjoint`, `DisjointAdditive`,
//! `AxisHomogeneous`, `single`, `l1`, `disjoint_additive_is_weighted_l1`,
//! `symmetric_is_multiple_of_l1`, `weighted`, `weighted_has_both_properties`,
//! `weighted_is_not_l1`.
//!
//! Legacy source: new, no legacy Rust source. The statement comes from the Omega Engine
//! synthesis of 2026-11-16 (document 02, section 3), written against the node TFQ-0357.
//!
//! No minimum is claimed. The functions decide the two properties on every vector with entries
//! in `-bound..=bound`, which is a finite check and not the property on all integer vectors.
//!
//! A mechanised mirror on finite instances, not a proof.

/// A gauge on integer vectors of a fixed length.
pub type Gauge = fn(&[i64]) -> i64;

/// Every vector of length `n` with entries in `-bound..=bound`.
pub fn box_vectors(n: usize, bound: i64) -> Vec<Vec<i64>> {
    let mut out = vec![Vec::new()];
    for _ in 0..n {
        let mut next = Vec::new();
        for v in &out {
            for x in -bound..=bound {
                let mut w = v.clone();
                w.push(x);
                next.push(w);
            }
        }
        out = next;
    }
    out
}

/// Lean `Disjoint`.
pub fn disjoint(x: &[i64], y: &[i64]) -> bool {
    x.iter().zip(y).all(|(a, b)| *a == 0 || *b == 0)
}

/// Lean `single`.
pub fn single(n: usize, k: usize, c: i64) -> Vec<i64> {
    (0..n).map(|i| if i == k { c } else { 0 }).collect()
}

/// Lean `DisjointAdditive`, on the box.
pub fn disjoint_additive_on_box(f: Gauge, n: usize, bound: i64) -> bool {
    let vs = box_vectors(n, bound);
    vs.iter().all(|x| {
        vs.iter().all(|y| {
            if !disjoint(x, y) {
                return true;
            }
            let sum: Vec<i64> = x.iter().zip(y).map(|(a, b)| a + b).collect();
            f(&sum) == f(x) + f(y)
        })
    })
}

/// Lean `AxisHomogeneous`, for scalars in `-bound..=bound`.
pub fn axis_homogeneous_on_box(f: Gauge, n: usize, bound: i64) -> bool {
    (0..n).all(|k| (-bound..=bound).all(|c| f(&single(n, k, c)) == c.abs() * f(&single(n, k, 1))))
}

/// The gauge of each unit vector.
pub fn axis_weights(f: Gauge, n: usize) -> Vec<i64> {
    (0..n).map(|k| f(&single(n, k, 1))).collect()
}

/// The weighted L1 value with the given weights.
pub fn weighted_l1(weights: &[i64], x: &[i64]) -> i64 {
    weights.iter().zip(x).map(|(w, a)| w * a.abs()).sum()
}

/// Lean `l1`.
pub fn l1(x: &[i64]) -> i64 {
    x.iter().map(|a| a.abs()).sum()
}

/// Lean `weighted`, extended by weight 5 on a third axis when present.
pub fn weighted_125(x: &[i64]) -> i64 {
    weighted_l1(&[1, 2, 5], x)
}

/// Sum of squares: additive on disjoint supports, not homogeneous of degree one.
pub fn l2_squared(x: &[i64]) -> i64 {
    x.iter().map(|a| a * a).sum()
}

/// Largest absolute entry: homogeneous, not additive on disjoint supports.
pub fn max_abs(x: &[i64]) -> i64 {
    x.iter().map(|a| a.abs()).max().unwrap_or(0)
}

/// Absolute value of the sum of the entries: homogeneous on each axis, not additive.
pub fn abs_of_sum(x: &[i64]) -> i64 {
    x.iter().sum::<i64>().abs()
}
