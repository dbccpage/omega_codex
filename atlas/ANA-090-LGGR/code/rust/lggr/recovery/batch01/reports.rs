//! Boolean defect and archived phone-sample checks.

pub fn bint(b: bool) -> i64 {
    if b { 1 } else { 0 }
}

pub fn delta(eg: bool, loc: bool) -> i64 {
    bint(eg) - bint(loc)
}

pub fn delta2(e1: bool, e2: bool, eg: bool) -> i64 {
    bint(eg) - bint(e1) * bint(e2)
}

/// `(e1, e2, eg)` archived triples.
pub const PHONE: [(i64, i64, i64); 5] =
    [(1, 1, 1), (1, 1, 0), (1, 1, 0), (0, 1, 0), (0, 0, 0)];

pub fn phone_totals(samples: &[(i64, i64, i64)]) -> (i64, i64, i64) {
    let global = samples.iter().map(|t| t.2).sum();
    let local = samples.iter().map(|t| t.0 * t.1).sum();
    let defect = samples.iter().map(|t| t.2 - t.0 * t.1).sum();
    (global, local, defect)
}
