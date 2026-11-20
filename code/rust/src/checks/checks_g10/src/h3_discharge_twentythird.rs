//! Twenty-third discharge: least shift sum on one triple.
//!
//! Pin dbccpage/H3V7N5QF at e38945d146faaa2c60dcae96cb6b6c6c5123bf38.
//! The triple is (1, -1, 0), placed at (0, 1), (1, 2), and (2, 0).
//! Task: the least shift sum on this triple.
//! Comparison class: gauges with g(0) = 0 and g(1), g(2) each in -3..=3,
//! the same box as the existing twenty-third check. The Lean file states the
//! bound for each integer pair, not only this box.
//! Cost measure: n plus the sum of absolute shifted excesses, n = 3.
//! Bound: the shift sum on the box is 2, and the cost is 5.
//! The owed carrier translation is not stated here.
//! Record on gauges (0, 0) and (1, 0): the zero shift sum is at most the other,
//! and the cost at (0, 0) is 3 plus that shift sum.
//! Reach on term counts: both zero, or the target positive. A positive count
//! does not reach zero.

pub fn claim_triple() -> (i64, i64, i64) {
    (1, -1, 0)
}

pub fn excess_at(x: u32, y: u32) -> i64 {
    if x == 0 && y == 1 {
        1
    } else if x == 1 && y == 2 {
        -1
    } else {
        0
    }
}

fn gauge(g1: i64, g2: i64, i: u32) -> i64 {
    if i == 0 {
        0
    } else if i == 1 {
        g1
    } else {
        g2
    }
}

fn term(g1: i64, g2: i64, x: u32, y: u32) -> u64 {
    (excess_at(x, y) + gauge(g1, g2, x) - gauge(g1, g2, y)).unsigned_abs()
}

pub fn shift_sum(g1: i64, g2: i64) -> u64 {
    let mut total = 0u64;
    for x in 0..3 {
        for y in 0..3 {
            total += term(g1, g2, x, y);
        }
    }
    total
}

pub fn cost_on(g1: i64, g2: i64) -> u64 {
    3 + shift_sum(g1, g2)
}

pub fn least_shift_box(bound: i64) -> u64 {
    let mut best = u64::MAX;
    for g1 in -bound..=bound {
        for g2 in -bound..=bound {
            best = best.min(shift_sum(g1, g2));
        }
    }
    best
}

pub fn owed_translation_stated() -> bool {
    false
}

pub fn gauge_zero() -> (i64, i64) {
    (0, 0)
}

pub fn gauge_one_zero() -> (i64, i64) {
    (1, 0)
}

pub fn reach23(source: u32, target: u32) -> bool {
    if source == 0 {
        true
    } else {
        target > 0
    }
}

pub fn reach23_criterion(source: u32, target: u32) -> bool {
    (target == 0 && source == 0) || target > 0
}

pub fn record_and_reach() -> bool {
    let (z1, z2) = gauge_zero();
    let (o1, o2) = gauge_one_zero();
    let pairs = [(0u32, 0u32), (0, 2), (2, 3), (2, 0)];
    let agreed = pairs
        .iter()
        .all(|(n, m)| reach23(*n, *m) == reach23_criterion(*n, *m));
    shift_sum(z1, z2) <= shift_sum(o1, o2)
        && shift_sum(0, 0) == 2
        && cost_on(0, 0) == 5
        && cost_on(0, 0) == 3 + shift_sum(0, 0)
        && agreed
        && reach23(0, 0)
        && reach23(0, 2)
        && reach23(2, 3)
        && !reach23(2, 0)
}

pub fn checks() -> bool {
    let (c0, c1, c2) = claim_triple();
    let total = (c0 + c1 + c2).unsigned_abs();
    excess_at(0, 1) == c0
        && excess_at(1, 2) == c1
        && excess_at(2, 0) == c2
        && shift_sum(0, 0) == 2
        && least_shift_box(3) == 2
        && cost_on(0, 0) == 5
        && total == 0
        && shift_sum(0, 0) != total
        && !owed_translation_stated()
        && ( -3..=3 ).all(|g1| (-3..=3).all(|g2| shift_sum(0, 0) <= shift_sum(g1, g2)))
        && record_and_reach()
}

#[cfg(test)]
mod tests {
    #[test]
    fn h3_discharge_twentythird_example() {
        assert!(super::checks());
        assert_eq!(super::cost_on(0, 0), 5);
        assert_eq!(super::least_shift_box(3), 2);
        assert!(!super::owed_translation_stated());
        assert!(super::record_and_reach());
    }
}
