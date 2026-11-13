//! TFQ-0689 (WDP-CORE-FINITE-CARRIER-PRIMITIVES) and TFQ-0693 (WDP-CORE-HISTORY-DECOMPOSITION).
//!
//! Lean modules mirrored on finite instances:
//! * `lean4/WitnessedDifference/Core.lean`: `swapCore_swapCore`, `exists_ne`, `sumUniv_div`,
//!   `count_div_nonneg`, `div_self`, `List.sum_append`.
//! * `lean4/WitnessedDifference/History.lean`: `decomposeAt_reconstruct`,
//!   `historyWeight_append`.
//!
//! Legacy source: new, no legacy source (written from the Lean statements).
//!
//! Note on `sumUniv_div`, `count_div_nonneg` and `div_self`: in `Core.lean` these are fields
//! of the local `Fintype` class, so the Lean theorems only project an assumption that every
//! instance must supply. `sum_div` (the sum of quotients equals the quotient of the sum, for
//! every integer function and divisor) is false for a carrier with two or more elements
//! under Lean's integer division, so no such instance exists there; the test
//! `sum_div_field_holds_only_on_small_carriers` records which carrier sizes satisfy the field
//! on a bounded range. That is a finding about the Lean class, reported, not repaired here.
//! Integer division below is Lean's `Int./` (`Int.ediv`: Euclidean, remainder non-negative,
//! `x / 0 = 0`), via `div_euclid`. A mirror, not a proof.

/// `swapCore x y z`.
pub fn swap_core<T: PartialEq + Clone>(x: &T, y: &T, z: &T) -> T {
    if z == x {
        y.clone()
    } else if z == y {
        x.clone()
    } else {
        z.clone()
    }
}

/// Lean `Int` division `a / d` (Euclidean; division by zero is zero).
pub fn int_div(a: i128, d: i128) -> i128 {
    if d == 0 {
        0
    } else {
        a.div_euclid(d)
    }
}

/// `sumUniv f` over a listed carrier.
pub fn sum_univ(values: &[i128]) -> i128 {
    values.iter().sum()
}

/// `decomposeAt cut history = (take cut, drop cut)`.
pub fn decompose_at<E: Clone>(cut: usize, history: &[E]) -> (Vec<E>, Vec<E>) {
    let c = cut.min(history.len());
    (history[..c].to_vec(), history[c..].to_vec())
}

/// `historyWeight weight history`, integer weights with overflow refusal.
pub fn history_weight<E>(weight: impl Fn(&E) -> i128, history: &[E]) -> Option<i128> {
    history.iter().try_fold(0i128, |acc, e| acc.checked_add(weight(e)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn swap_core_is_an_involution() {
        for x in 0..4u8 {
            for y in 0..4u8 {
                for z in 0..4u8 {
                    assert_eq!(swap_core(&x, &y, &swap_core(&x, &y, &z)), z);
                }
                // exists_ne on a carrier with two distinct points: swap moves x when x != y.
                if x != y {
                    assert_ne!(swap_core(&x, &y, &x), x);
                }
            }
        }
    }

    #[test]
    fn decompose_reconstructs_and_weight_is_additive() {
        let h: Vec<i128> = vec![3, -1, 4, 1, -5, 9];
        for cut in 0..=8 {
            let (a, b) = decompose_at(cut, &h);
            // decomposeAt_reconstruct
            assert_eq!([a.clone(), b.clone()].concat(), h);
            // historyWeight_append / List.sum_append
            let w = |e: &i128| 2 * e + 1;
            assert_eq!(
                history_weight(w, &h),
                Some(history_weight(w, &a).unwrap() + history_weight(w, &b).unwrap())
            );
        }
        assert_eq!(decompose_at(2, &h), (vec![3, -1], vec![4, 1, -5, 9]));
        assert_eq!(history_weight(|e: &i128| *e, &h), Some(11));
        assert_eq!(history_weight(|_: &i128| i128::MAX, &h), None);
    }

    #[test]
    fn div_self_and_count_div_nonneg() {
        for q in -6i128..=6 {
            if q != 0 {
                assert_eq!(int_div(q, q), 1);
            }
        }
        // count_div_nonneg: a natural count over the natural total is non-negative.
        for c0 in 0..5i128 {
            for c1 in 0..5i128 {
                assert!(int_div(c0, sum_univ(&[c0, c1])) >= 0);
            }
        }
    }

    #[test]
    fn sum_div_field_holds_only_on_small_carriers() {
        let holds = |size: usize| {
            let range: Vec<i128> = (-3..=3).collect();
            let mut vals = vec![-3i128; size];
            loop {
                for d in -3i128..=3 {
                    let lhs = sum_univ(&vals.iter().map(|&v| int_div(v, d)).collect::<Vec<_>>());
                    if lhs != int_div(sum_univ(&vals), d) {
                        return false;
                    }
                }
                let mut i = 0;
                loop {
                    if i == size {
                        return true;
                    }
                    if vals[i] < *range.last().unwrap() {
                        vals[i] += 1;
                        break;
                    }
                    vals[i] = -3;
                    i += 1;
                }
            }
        };
        assert!(holds(0));
        assert!(holds(1));
        // 1 / 2 + 1 / 2 = 0 but (1 + 1) / 2 = 1.
        assert_eq!(int_div(1, 2) + int_div(1, 2), 0);
        assert_eq!(int_div(2, 2), 1);
        assert!(!holds(2));
        assert!(!holds(3));
    }
}
