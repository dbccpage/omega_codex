//! Independent integer checks for the history rows.

pub fn abs_i64(a: i64) -> i64 {
    if a >= 0 { a } else { -a }
}

pub fn two_step(x0: i64, x1: i64, x2: i64) -> i64 {
    (x1 - x0) + (x2 - x1)
}

pub fn three_step(x0: i64, x1: i64, x2: i64, x3: i64) -> i64 {
    (x1 - x0) + (x2 - x1) + (x3 - x2)
}

pub fn telescope(xs: &[i64]) -> Option<i64> {
    let (first, rest) = xs.split_first()?;
    let mut sum = 0i64;
    let mut prev = *first;
    for &x in rest {
        sum = sum.checked_add(x.checked_sub(prev)?)?;
        prev = x;
    }
    Some(sum)
}

/// `(steps_ok, endpoint_ok)` for budget 1 on `[0, 1, 2]`.
pub fn local_steps_endpoint_flags() -> (bool, bool) {
    let steps = abs_i64(1 - 0) <= 1 && abs_i64(2 - 1) <= 1;
    let endpoint = abs_i64(2 - 0) <= 1;
    (steps, endpoint)
}

pub fn splice_witness_breaches(d1: i64, d2: i64, b: i64) -> bool {
    b > 0 && abs_i64(d1) <= b && abs_i64(d2) <= b && abs_i64(d1 + d2) > b
}

pub fn unsigned_report(xs: &[i64]) -> Vec<i64> {
    xs.windows(2).map(|w| abs_i64(w[1] - w[0])).collect()
}

pub fn prefix_bounded(b: i64, xs: &[i64]) -> bool {
    let Some(&x0) = xs.first() else { return true };
    xs.iter().all(|x| abs_i64(x - x0) <= b)
}

pub fn endpoint_bounded(b: i64, xs: &[i64]) -> bool {
    let Some(&x0) = xs.first() else { return true };
    abs_i64(*xs.last().unwrap() - x0) <= b
}
