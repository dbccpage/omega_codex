//! Map, record, and rename on one integer table.
//! The rank numbers come from the existing walks. This file does not build a second rank.
//! Pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.

use crate::h3_accounts::pair_count;
use crate::h3_close_twentyfifth::{cone_rank, cone_row_count};

pub fn table(x: u32, y: u32) -> i32 {
    match (x, y) {
        (0, 1) => 1,
        (0, 2) => 1,
        (2, 1) => -1,
        (2, 0) => -1,
        _ => 0,
    }
}

pub fn renamed(x: u32, y: u32) -> i32 {
    table(crate::h3_accounts::swap01(x), crate::h3_accounts::swap01(y))
}

pub fn around(e: fn(u32, u32) -> i32, x: u32, y: u32, z: u32) -> i32 {
    e(x, y) + e(y, z) + e(z, x)
}

pub fn blind3(e: fn(u32, u32) -> i32) -> bool {
    around(e, 0, 1, 2) == 0
        && around(e, 0, 2, 1) == 0
        && around(e, 1, 0, 2) == 0
        && around(e, 1, 2, 0) == 0
        && around(e, 2, 0, 1) == 0
        && around(e, 2, 1, 0) == 0
}

pub fn record_triple() -> (i32, i32, i32) {
    (table(0, 1), table(0, 2), table(2, 1))
}

pub fn map_sends_entry() -> bool {
    let f = crate::h3_accounts::swap01;
    f(f(0)) == 0 && renamed(f(0), f(2)) == table(0, 2) && table(0, 2) == 1
}

pub fn rename_keeps_blind() -> bool {
    blind3(table) && blind3(renamed)
}

/// `cone_rank(n)` against `pair_count`, by calling those functions.
/// `pair_count(n)` is the walk for `n * (n - 1) / 2`.
/// `cone_rank(n)` is compared with `pair_count(n - 1)`, not copied from a stored numeral.
pub fn cone_versus_pairs(n: usize) -> bool {
    let rank = cone_rank(n);
    let pairs = pair_count(n as u32) as usize;
    let earlier = pair_count((n as u32) - 1) as usize;
    pairs == n * (n - 1) / 2 && rank == earlier && rank + (n - 1) == pairs && cone_row_count(n) == earlier
}

/// Nothing is filled on this table.
pub fn filled_triples() -> u32 {
    0
}

/// Term count plus the absolute values of the record triple `1`, `1`, and `-1`.
/// A statistic of the record. It is not the pinned cost.
pub fn record_projection() -> u32 {
    let (a, b, c) = record_triple();
    3 + a.unsigned_abs() + b.unsigned_abs() + c.unsigned_abs()
}

/// The pin's shifted absolute sum with `n = 3`: all nine ordered pairs of `0, 1, 2`,
/// each entry `table(x, y) + g[x] - g[y]`.
pub fn shift_sum(g: [i64; 3]) -> u64 {
    let mut total = 0u64;
    for x in 0..3u32 {
        for y in 0..3u32 {
            total += (table(x, y) as i64 + g[x as usize] - g[y as usize]).unsigned_abs();
        }
    }
    total
}

/// Number of nonzero entries among the nine.
pub fn nonzero_entries() -> usize {
    (0..3u32).flat_map(|x| (0..3u32).map(move |y| (x, y))).filter(|&(x, y)| table(x, y) != 0).count()
}

/// The gauge-invariant lower bound: `|s01| + |s12|` where `s_xy = e(x,y) + e(y,x)`.
/// Every gauge keeps both pair sums, and `|a| + |b| >= |a + b|`.
pub fn invariant_lower_bound() -> u64 {
    let mut bound = 0u64;
    for (x, y) in [(0u32, 1u32), (0, 2), (1, 2)] {
        bound += (table(x, y) as i64 + table(y, x) as i64).unsigned_abs();
    }
    bound
}

/// The pinned cost with nothing filled: `3 + min_g shift_sum(g)`, searched over every
/// gauge with entries in `-radius..=radius` (shifting all three by one constant changes nothing).
pub fn cost25_search(radius: i64) -> (u64, [i64; 3]) {
    let mut best = (u64::MAX, [0, 0, 0]);
    for a in -radius..=radius {
        for b in -radius..=radius {
            for c in -radius..=radius {
                let s = 3 + shift_sum([a, b, c]);
                if s < best.0 {
                    best = (s, [a, b, c]);
                }
            }
        }
    }
    best
}

/// The pinned cost on this table, nothing filled.
pub fn cost25() -> u64 {
    cost25_search(3).0
}

/// Term-count reach. `empty` is `(0, 0)`. `fromEmpty` leaves `0`.
/// `bothPos` needs both counts positive. A positive count does not reach `0`.
pub fn reach25(n: u32, m: u32) -> bool {
    if n == 0 && m == 0 {
        true
    } else if n == 0 {
        true
    } else if n > 0 && m > 0 {
        true
    } else {
        false
    }
}
