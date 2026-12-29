//! Independent integer checks for the finite fixtures.

pub fn abs_i64(a: i64) -> i64 {
    if a >= 0 { a } else { -a }
}

pub fn shapley(v0: i64, v1: i64, v2: i64, v12: i64) -> (i64, i64) {
    ((v1 - v0) + (v12 - v2), (v2 - v0) + (v12 - v1))
}

pub fn quorum(e1: i64, e2: i64, e3: i64) -> (i64, i64) {
    let prod = e1 * e2 * e3;
    let maj = if e1 + e2 + e3 >= 2 { 1 } else { 0 };
    (prod, maj)
}

pub fn phone_totals() -> (i64, i64, i64) {
    let rows = [(1i64, 1i64, 1i64), (1, 1, 0), (1, 1, 0), (0, 1, 0), (0, 0, 0)];
    let g: i64 = rows.iter().map(|t| t.2).sum();
    let l: i64 = rows.iter().map(|t| t.0 * t.1).sum();
    let d: i64 = rows.iter().map(|t| t.2 - t.0 * t.1).sum();
    (g, l, d)
}

pub fn x_at(n: u32) -> i64 {
    let mut x = 0i64;
    for k in 0..n {
        x -= (-2i64).pow(k);
    }
    x
}

pub fn repair_l1(h: [i64; 3], x: [i64; 3]) -> i64 {
    abs_i64(h[0] - (x[1] - x[0]))
        + abs_i64(h[1] - (x[2] - x[1]))
        + abs_i64(h[2] - (x[2] - x[0]))
}

pub fn dfa_step(q: u8, tok: u8) -> u8 {
    if tok == 0 { q } else if q == 0 { 1 } else { 2 }
}

pub fn dfa_run(mut q: u8, word: &[u8]) -> u8 {
    for &tok in word {
        q = dfa_step(q, tok);
    }
    q
}

/// Change in L1 cost when weights move by `dw`. The change does not depend on the old weights.
pub fn weighted_increment(_w: [i64; 3], dw: [i64; 3], r: [i64; 3]) -> i64 {
    dw[0] * abs_i64(r[0]) + dw[1] * abs_i64(r[1]) + dw[2] * abs_i64(r[2])
}

pub fn l1_cost(w: [i64; 3], r: [i64; 3]) -> i64 {
    w[0] * abs_i64(r[0]) + w[1] * abs_i64(r[1]) + w[2] * abs_i64(r[2])
}
