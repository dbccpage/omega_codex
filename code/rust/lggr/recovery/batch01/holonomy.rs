//! Integer holonomy checks. These do not close a rational-typed claim.

pub fn abs_i64(a: i64) -> i64 {
    if a >= 0 { a } else { -a }
}

pub fn coboundary(values: &[i64]) -> Vec<i64> {
    values.windows(2).map(|w| w[1] - w[0]).collect()
}

pub fn sum(xs: &[i64]) -> i64 {
    xs.iter().sum()
}

/// Closed walk: the vertex values already include the return to the start.
pub fn closed_walk_sums_to_zero(vertices: &[i64]) -> bool {
    vertices.first() == vertices.last() && sum(&coboundary(vertices)) == 0
}

pub fn within_tolerances(weights: &[i64], tolerances: &[i64]) -> bool {
    weights.len() == tolerances.len()
        && weights.iter().zip(tolerances).all(|(w, t)| abs_i64(*w) <= *t)
}
