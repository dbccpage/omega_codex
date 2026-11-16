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

/// Term count plus the absolute values of the stored entries `1`, `1`, and `-1`.
pub fn assertion_cost() -> u32 {
    3 + (1 + 1 + 1)
}

/// Assertion cost plus filled triples on this one table.
/// Not a search over gauges. A gauge minimum on a larger carrier stays outside this file.
pub fn cost25() -> u32 {
    assertion_cost() + filled_triples()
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
