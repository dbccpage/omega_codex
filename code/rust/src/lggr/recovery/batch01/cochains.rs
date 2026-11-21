//! Integer checks for the chain, repair, and two-point fiber rows.
//! A checked fixture does not discharge a stronger geometric theorem.

pub fn abs_i64(a: i64) -> i64 {
    if a >= 0 { a } else { -a }
}

pub fn repair_l1(h1: i64, h2: i64, h3: i64, x0: i64, x1: i64, x2: i64) -> i64 {
    abs_i64(h1 - (x1 - x0)) + abs_i64(h2 - (x2 - x1)) + abs_i64(h3 - (x2 - x0))
}

pub fn chord_circulation(h1: i64, h2: i64, h3: i64) -> i64 {
    h1 + h2 - h3
}

pub fn open_chain_residual(h1: i64, h2: i64) -> i64 {
    abs_i64(h1 - (h1 - 0)) + abs_i64(h2 - ((h1 + h2) - h1))
}

/// `|a-z| + |b-z|` and twice the farther distance from an interior point.
pub fn fiber_costs(a: i64, b: i64, z: i64) -> (i64, i64) {
    let left = abs_i64(a - z);
    let right = abs_i64(b - z);
    let far = left.max(right);
    (left + right, 2 * far)
}
