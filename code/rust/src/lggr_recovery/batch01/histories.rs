//! Independent integer checks for the history rows.

pub fn abs_i64(a: i64) -> u64 {
    a.unsigned_abs()
}

pub fn two_step(x0: i64, x1: i64, x2: i64) -> i128 {
    difference(x1, x0) + difference(x2, x1)
}

pub fn three_step(x0: i64, x1: i64, x2: i64, x3: i64) -> i128 {
    two_step(x0, x1, x2) + difference(x3, x2)
}

fn difference(a: i64, b: i64) -> i128 {
    i128::from(a) - i128::from(b)
}

pub fn telescope(xs: &[i64]) -> Option<i64> {
    let (first, rest) = xs.split_first()?;
    let mut sum = 0i128;
    let mut prev = *first;
    for &x in rest {
        sum += difference(x, prev);
        prev = x;
    }
    sum.try_into().ok()
}

/// `(steps_ok, endpoint_ok)` for budget 1 on `[0, 1, 2]`.
pub fn local_steps_endpoint_flags() -> (bool, bool) {
    let steps = abs_i64(1 - 0) <= 1 && abs_i64(2 - 1) <= 1;
    let endpoint = abs_i64(2 - 0) <= 1;
    (steps, endpoint)
}

pub fn splice_witness_breaches(d1: i64, d2: i64, b: i64) -> bool {
    let (d1, d2, b) = (i128::from(d1), i128::from(d2), i128::from(b));
    b > 0 && d1.abs() <= b && d2.abs() <= b && (d1 + d2).abs() > b
}

pub fn unsigned_report(xs: &[i64]) -> Vec<u64> {
    xs.windows(2).map(|w| w[1].abs_diff(w[0])).collect()
}

pub fn prefix_bounded(b: i64, xs: &[i64]) -> bool {
    let Some(&x0) = xs.first() else { return true };
    xs.iter().all(|x| difference(*x, x0).abs() <= i128::from(b))
}

pub fn endpoint_bounded(b: i64, xs: &[i64]) -> bool {
    let Some(&x0) = xs.first() else { return true };
    difference(*xs.last().unwrap(), x0).abs() <= i128::from(b)
}
