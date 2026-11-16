//! Fourth discharge checks.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `paper/fourth/claim_ledger.md`, `lean4/Fourth/Rename.lean`.
//!
//! Counts come from `h3_accounts`. This module does not walk binomial words.
//! One swap of names `0` and `1` is checked on one counted state.

use crate::h3_accounts;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Counted {
    a: u32,
    b: u32,
    m01: u32,
    m10: u32,
    m00: u32,
    m11: u32,
}

fn swap_name(n: u32) -> u32 {
    if n == 0 {
        1
    } else if n == 1 {
        0
    } else {
        n
    }
}

fn counted_size(s: Counted) -> u32 {
    2 + s.m01 + s.m10 + s.m00 + s.m11
}

fn counted_legal(s: Counted) -> bool {
    s.m00 == 0 && s.m11 == 0 && s.a != s.b
}

fn rename_swap(s: Counted) -> Counted {
    Counted {
        a: swap_name(s.a),
        b: swap_name(s.b),
        m01: s.m10,
        m10: s.m01,
        m00: s.m11,
        m11: s.m00,
    }
}

pub fn discharge_fourth() {
    let mut acc = 0u128;
    for r in 0..=20u128 {
        let free = h3_accounts::fourth_free(r);
        let bra = h3_accounts::fourth_free_bra(r);
        let ordered = h3_accounts::fourth_ordered(r);
        assert_eq!(free + bra, r + 2, "free+bra at {r}");
        assert_eq!(ordered, r + 1);
        acc += ordered;
    }
    assert_eq!(acc, h3_accounts::fourth_result_sum(20));
    assert_eq!(h3_accounts::fourth_result_sum(20), 21 * 22 / 2);

    let given = Counted { a: 0, b: 1, m01: 1, m10: 0, m00: 0, m11: 0 };
    let swapped = rename_swap(given);
    assert_eq!(counted_size(swapped), counted_size(given));
    assert!(counted_legal(given));
    assert!(counted_legal(swapped));
    assert_eq!(swapped.a, 1);
    assert_eq!(swapped.b, 0);
    assert_eq!(swapped.m10, given.m01);
    assert_eq!(swapped.m01, given.m10);
    assert_ne!(swapped, given);
    assert_eq!(rename_swap(swapped), given);
}

fn choose_count(n: u32, k: u32) -> u64 {
    if k == 0 {
        1
    } else if n == 0 {
        0
    } else {
        choose_count(n - 1, k - 1) + choose_count(n - 1, k)
    }
}

fn path_count(i: u32, j: u32) -> u64 {
    if i == 0 && j == 0 {
        1
    } else if i == 0 {
        path_count(0, j - 1)
    } else if j == 0 {
        path_count(i - 1, 0)
    } else {
        path_count(i, j - 1) + path_count(i - 1, j)
    }
}

pub fn paths_match_choose() -> bool {
    let pairs = [
        (0u32, 0u32),
        (0, 4),
        (3, 0),
        (1, 1),
        (2, 3),
        (4, 2),
        (5, 3),
        (6, 1),
    ];
    for (i, j) in pairs {
        if path_count(i, j) != choose_count(i + j, i) {
            return false;
        }
    }
    true
}

pub fn sum_pow_doubling_holds() -> bool {
    let mut pow_n: u64 = 1;
    let mut sum_n: u64 = 1;
    for _r in 0u32..=12 {
        let Some(pow_next) = pow_n.checked_mul(2) else {
            return false;
        };
        if sum_n.checked_add(1) != Some(pow_next) {
            return false;
        }
        let Some(sum_next) = sum_n.checked_add(pow_next) else {
            return false;
        };
        sum_n = sum_next;
        pow_n = pow_next;
    }
    true
}

#[cfg(test)]
mod tests {
    #[test]
    fn discharge_fourth_holds() {
        super::discharge_fourth();
    }
}
