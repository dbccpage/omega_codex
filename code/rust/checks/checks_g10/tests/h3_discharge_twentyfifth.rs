//! Performed witnessing for the twenty-fifth file remainder.
//! The name swap is `checks_g10::h3_accounts::swap01`.
//! The rank is `checks_g10::h3_close_twentyfifth::cone_rank` compared with
//! `checks_g10::h3_accounts::pair_count`. No second rank is built.
//! Pin github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.

use checks_g10::h3_accounts::{pair_count, swap01};
use checks_g10::h3_close_twentyfifth::{cone_rank, cone_row_count};
use checks_g10::h3_discharge_twentyfifth::{
    cost25, cost25_search, filled_triples, invariant_lower_bound, nonzero_entries, reach25, record_projection,
    shift_sum,
};

fn table(x: u32, y: u32) -> i32 {
    match (x, y) {
        (0, 1) => 1,
        (0, 2) => 1,
        (2, 1) => -1,
        (2, 0) => -1,
        _ => 0,
    }
}

fn renamed(x: u32, y: u32) -> i32 {
    table(swap01(x), swap01(y))
}

fn around(e: fn(u32, u32) -> i32, x: u32, y: u32, z: u32) -> i32 {
    e(x, y) + e(y, z) + e(z, x)
}

fn blind3(e: fn(u32, u32) -> i32) -> bool {
    around(e, 0, 1, 2) == 0
        && around(e, 0, 2, 1) == 0
        && around(e, 1, 0, 2) == 0
        && around(e, 1, 2, 0) == 0
        && around(e, 2, 0, 1) == 0
        && around(e, 2, 1, 0) == 0
}

#[test]
fn map_record_and_rename_on_one_table() {
    assert_eq!(swap01(swap01(0)), 0);
    assert_eq!(swap01(0), 1);
    assert_eq!(swap01(2), 2);
    assert_eq!(renamed(swap01(0), swap01(2)), table(0, 2));
    assert_eq!(table(0, 2), 1);
    let record = (table(0, 1), table(0, 2), table(2, 1));
    assert_eq!(record, (1, 1, -1));
    assert!(blind3(table));
    assert!(blind3(renamed));
}

#[test]
fn cone_rank_is_compared_by_calling_the_existing_walks() {
    for n in 2..=6 {
        let rank = cone_rank(n);
        let pairs = pair_count(n as u32) as usize;
        let earlier = pair_count((n as u32) - 1) as usize;
        assert_eq!(pairs, n * (n - 1) / 2, "pair_count at {n}");
        assert_eq!(rank, earlier, "cone_rank against pair_count(n - 1) at {n}");
        assert_eq!(rank + (n - 1), pairs, "cone_rank against n*(n-1)/2 at {n}");
        assert_eq!(cone_row_count(n), earlier, "cone rows at {n}");
    }
}

#[test]
fn cost25_and_four_reach_facts() {
    assert_eq!(filled_triples(), 0);
    assert_eq!(record_projection(), 6);
    assert_eq!(cost25(), 5);
    assert_ne!(cost25(), record_projection() as u64);
    assert!(reach25(0, 0));
    assert!(reach25(0, 1));
    assert!(reach25(3, 4));
    assert!(!reach25(3, 0));
}

/// The pinned cost from all nine entries, independent of the record triple.
#[test]
fn cost25_from_all_nine_entries() {
    assert_eq!(nonzero_entries(), 4);
    // Raw: gauge zero, 3 terms plus absolute sum 4.
    assert_eq!(3 + shift_sum([0, 0, 0]), 7);
    // Witness gauge (0, 0, 1).
    assert_eq!(3 + shift_sum([0, 0, 1]), 5);
    // Invariant-pair lower bound.
    assert_eq!(invariant_lower_bound(), 2);
    for a in -4..=4i64 {
        for b in -4..=4i64 {
            for c in -4..=4i64 {
                let g = [a, b, c];
                assert!(3 + shift_sum(g) >= 3 + invariant_lower_bound(), "{g:?}");
                // A constant shift of the gauge changes nothing.
                assert_eq!(shift_sum(g), shift_sum([a + 1, b + 1, c + 1]));
            }
        }
    }
    let (best, at) = cost25_search(4);
    assert_eq!(best, 5);
    assert_eq!(3 + shift_sum(at), 5);
    assert_eq!(best, 3 + invariant_lower_bound());
}
