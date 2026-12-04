//! DER-16119 (`SYMMETRIC-REPAIR-MEMORY`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/SymmetricRepairMemory.lean`:
//! `history_collision`, `faithful_memory_iff`, `indistinguishable_after_repairs`,
//! and `triangle_collision`.
//!
//! Task: decide whether fewer than `2^k` memory values can separate every
//! binary word of length `k`. Comparison class: lengths `k` from `0` through
//! `8`, and every encoder of those words into a bound below `2^k`. Cost
//! measure: the number of memory values. Lengths `0` through `3` list every
//! such encoder. Lengths `4` through `8` do not list them: unused values run
//! out at word index `bound`, which covers every assignment. Base-two
//! evaluation is checked as a separating encoder at bounds `2^k` and
//! `2^k + 1` only. The census does not replace the statement for every length.
//!
//! Task: decide whether a state fixed by a one-step rotation of the directed
//! triangle, updated by a map that commutes with that rotation, keeps equal
//! reports at `Fin 3` sites `0` and `1`. Comparison class: the eight states
//! with a mark in `{0, 1}` at each of the three sites, every commuting update
//! on that carrier, and rounds `0` through `8`. Cost measure: the number of
//! rounds. A supplied indexed landmark stays a term. The census does not
//! replace the statement for every state space.
//!
//! This node prices `OWE-13` and does not discharge it.

/// Largest bit length in the history census. Length `9` and above are not scanned.
pub const CENSUS_BITS_MAX: usize = 8;

/// Largest length whose encoders are listed in full. `4` through [`CENSUS_BITS_MAX`] use slot exhaustion.
pub const LISTED_BITS_MAX: usize = 3;

/// Last round read on the triangle, inclusive.
pub const ROUND_MAX: usize = 8;

/// Sites on the directed triangle, `Fin 3`.
pub const TRIANGLE_SITES: usize = 3;

/// Marks per site in the triangle census. The state space has `2^3` elements.
pub const MARKS: usize = 2;

const TRIANGLE_STATES: usize = 8;

/// `2^k` when `k` is inside the census. `None` above [`CENSUS_BITS_MAX`].
pub fn word_count(k: usize) -> Option<usize> {
    if k > CENSUS_BITS_MAX {
        return None;
    }
    Some(1usize << k)
}

/// Lean `toBits`: `k` little-endian bits of `n`. `None` outside the census.
pub fn to_bits(k: usize, n: usize) -> Option<Vec<bool>> {
    if k > CENSUS_BITS_MAX {
        return None;
    }
    Some((0..k).map(|i| (n >> i) & 1 == 1).collect())
}

/// Lean `ofBits` for a list whose value fits in `usize`.
pub fn of_bits(bits: &[bool]) -> usize {
    bits.iter().rev().fold(0usize, |acc, &bit| acc * 2 + usize::from(bit))
}

/// First pair of distinct word indices with the same code, if the encoder stays below `bound`.
pub fn first_collision(k: usize, bound: usize, enc: impl Fn(usize) -> usize) -> Option<(usize, usize)> {
    let n = word_count(k)?;
    if bound == 0 || bound >= n {
        return None;
    }
    let mut first = vec![usize::MAX; bound];
    for word in 0..n {
        let value = enc(word);
        if value >= bound {
            return None;
        }
        if first[value] == usize::MAX {
            first[value] = word;
        } else {
            return Some((first[value], word));
        }
    }
    None
}

/// `true` when every map from `word_count` keys into `bound` values repeats a value.
///
/// Unused values start at `bound` and fall by one per word. The next word is
/// forced to repeat. `bound == 0` on a nonempty domain has no total encoder, so
/// the universal claim holds with an empty hypothesis. `None` is not used:
/// `false` means a separating map is not ruled out by this count.
pub fn unused_values_run_out(word_count: usize, bound: usize) -> bool {
    if bound >= word_count {
        return false;
    }
    let mut unused = bound;
    for word in 0..word_count {
        if unused == 0 {
            return word == bound;
        }
        unused -= 1;
    }
    false
}

/// List every encoder `0..word_count → 0..bound` and require a collision.
///
/// `None` when `word_count` exceeds [`LISTED_BITS_MAX`] as a bit length, so this
/// function does not pretend to list the longer census. `Some(true)` when
/// `bound < word_count`, including the empty encoder set at `bound == 0`.
pub fn every_listed_encoder_collides(k: usize, bound: usize) -> Option<bool> {
    if k > LISTED_BITS_MAX {
        return None;
    }
    let n = word_count(k)?;
    if bound >= n {
        return Some(false);
    }
    if bound == 0 {
        return Some(n > 0);
    }
    let mut total = 1usize;
    for _ in 0..n {
        total = total.checked_mul(bound)?;
    }
    for code in 0..total {
        let mut seen = [usize::MAX; 1 << LISTED_BITS_MAX];
        let mut cursor = code;
        let mut collided = false;
        for word in 0..n {
            let value = cursor % bound;
            cursor /= bound;
            if seen[value] == usize::MAX {
                seen[value] = word;
            } else {
                collided = true;
                break;
            }
        }
        if !collided {
            return Some(false);
        }
    }
    Some(true)
}

/// Base-two evaluation separates the length-`k` words into `bound` values.
///
/// Checked only when `2^k <= bound`. The codes themselves lie below `2^k`.
/// `None` outside the bit census.
pub fn base_two_separates(k: usize, bound: usize) -> Option<bool> {
    let n = word_count(k)?;
    if bound < n {
        return Some(false);
    }
    let mut seen = vec![false; n];
    for word in 0..n {
        let bits = to_bits(k, word)?;
        if bits.len() != k {
            return Some(false);
        }
        let value = of_bits(&bits);
        if value != word || value >= n || value >= bound || seen[value] {
            return Some(false);
        }
        seen[value] = true;
    }
    Some(seen.iter().all(|hit| *hit))
}

/// One-step rotation on `Fin 3`. `None` off the triangle.
pub fn shift(site: usize) -> Option<usize> {
    if site >= TRIANGLE_SITES {
        return None;
    }
    Some((site + 1) % TRIANGLE_SITES)
}

/// Rotate marks one site forward. Bit `i` is the mark at site `i`.
pub fn rename(state: u8) -> u8 {
    let site0 = state & 1;
    let site1 = (state >> 1) & 1;
    let site2 = (state >> 2) & 1;
    site2 | (site0 << 1) | (site1 << 2)
}

/// `rename state = state`.
pub fn fixed_by_rotation(state: u8) -> bool {
    rename(state) == state
}

/// Mark at `site` on a census state. `None` off the triangle or off the eight states.
pub fn mark_at(state: u8, site: usize) -> Option<u8> {
    if site >= TRIANGLE_SITES || usize::from(state) >= TRIANGLE_STATES {
        return None;
    }
    Some((state >> site) & 1)
}

/// Lean `rounds` for one census update table.
pub fn rounds(update: &[u8; TRIANGLE_STATES], mut state: u8, steps: usize) -> Option<u8> {
    if usize::from(state) >= TRIANGLE_STATES || update.iter().any(|next| usize::from(*next) >= TRIANGLE_STATES) {
        return None;
    }
    for _ in 0..steps {
        state = update[usize::from(state)];
    }
    Some(state)
}

/// `rename (update t) = update (rename t)` for every census state.
pub fn commutes_with_rotation(update: &[u8; TRIANGLE_STATES]) -> bool {
    if update.iter().any(|next| usize::from(*next) >= TRIANGLE_STATES) {
        return false;
    }
    (0..TRIANGLE_STATES).all(|state| {
        let state = u8::try_from(state).expect("eight states fit in u8");
        rename(update[usize::from(state)]) == update[usize::from(rename(state))]
    })
}

/// Every update on the eight states that commutes with [`rename`].
///
/// A fixed state must go to a fixed state. Each three-cycle is determined by
/// the image of one representative, and `rename` has order three, so the
/// rest of the cycle follows.
pub fn each_commuting_update(mut visit: impl FnMut(&[u8; TRIANGLE_STATES])) {
    for image_fixed_0 in [0u8, 7] {
        for image_fixed_7 in [0u8, 7] {
            for image_one in 0..TRIANGLE_STATES as u8 {
                for image_three in 0..TRIANGLE_STATES as u8 {
                    let mut update = [0u8; TRIANGLE_STATES];
                    update[0] = image_fixed_0;
                    update[7] = image_fixed_7;
                    update[1] = image_one;
                    update[2] = rename(update[1]);
                    update[4] = rename(update[2]);
                    update[3] = image_three;
                    update[6] = rename(update[3]);
                    update[5] = rename(update[6]);
                    visit(&update);
                }
            }
        }
    }
}

/// How many of the `8^8` tables commute. This is the completeness check for
/// [`each_commuting_update`], not a claim about another carrier.
pub fn commuting_update_count() -> usize {
    let mut update = [0u8; TRIANGLE_STATES];
    let mut count = 0usize;
    loop {
        if commutes_with_rotation(&update) {
            count += 1;
        }
        let mut index = 0;
        while index < TRIANGLE_STATES {
            update[index] += 1;
            if usize::from(update[index]) < TRIANGLE_STATES {
                break;
            }
            update[index] = 0;
            index += 1;
        }
        if index == TRIANGLE_STATES {
            return count;
        }
    }
}

/// Site-index report. It separates sites `0` and `1` and is not the equivariant label report.
pub fn indexed_landmark(site: usize) -> Option<usize> {
    if site >= TRIANGLE_SITES {
        return None;
    }
    Some(site)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn distinct_length_k_pair(k: usize, pair: (usize, usize), enc: impl Fn(usize) -> usize) -> bool {
        let (earlier, later) = pair;
        if earlier == later {
            return false;
        }
        let Some(left) = to_bits(k, earlier) else {
            return false;
        };
        let Some(right) = to_bits(k, later) else {
            return false;
        };
        left.len() == k && right.len() == k && left != right && enc(earlier) == enc(later)
    }

    #[test]
    fn history_collision_for_lengths_zero_through_eight() {
        for k in 0..=CENSUS_BITS_MAX {
            let n = word_count(k).expect("k is inside the census");
            for bound in 0..n {
                assert!(unused_values_run_out(n, bound), "k={k} bound={bound}");
                if k <= LISTED_BITS_MAX {
                    assert_eq!(every_listed_encoder_collides(k, bound), Some(true), "k={k} bound={bound}");
                } else {
                    assert_eq!(every_listed_encoder_collides(k, bound), None);
                }
                if bound == 0 {
                    continue;
                }
                let constant = first_collision(k, bound, |_| 0).expect("constant encoder collides");
                let remainder = first_collision(k, bound, |word| word % bound).expect("remainder encoder collides");
                let truncated =
                    first_collision(k, bound, |word| word.min(bound - 1)).expect("truncated encoder collides");
                assert!(distinct_length_k_pair(k, constant, |_| 0), "k={k} bound={bound}");
                assert!(distinct_length_k_pair(k, remainder, |word| word % bound), "k={k} bound={bound}");
                assert!(
                    distinct_length_k_pair(k, truncated, |word| word.min(bound - 1)),
                    "k={k} bound={bound}"
                );
            }
            assert!(!unused_values_run_out(n, n), "separating room at k={k}");
            assert_eq!(every_listed_encoder_collides(CENSUS_BITS_MAX + 1, 0), None);
        }
        assert_eq!(word_count(CENSUS_BITS_MAX + 1), None);
    }

    #[test]
    fn base_two_separates_once_the_bound_is_two_to_the_k() {
        for k in 0..=CENSUS_BITS_MAX {
            let n = word_count(k).expect("k is inside the census");
            assert_eq!(base_two_separates(k, n), Some(true), "bound 2^{k}");
            assert_eq!(base_two_separates(k, n + 1), Some(true), "bound 2^{k}+1");
            if n > 0 {
                assert_eq!(base_two_separates(k, n - 1), Some(false), "one below the bound");
            }
            for word in 0..n {
                let bits = to_bits(k, word).expect("census length");
                assert_eq!(bits.len(), k);
                assert_eq!(of_bits(&bits), word);
            }
        }
        assert_eq!(base_two_separates(CENSUS_BITS_MAX + 1, 1), None);
        assert_eq!(to_bits(3, 6), Some(vec![false, true, true]));
        assert_eq!(of_bits(&[]), 0);
    }

    #[test]
    fn commuting_rotation_keeps_a_fixed_state_fixed() {
        assert_eq!(rename(rename(rename(1))), 1);
        let mut fixed = Vec::new();
        for state in 0..TRIANGLE_STATES as u8 {
            assert_eq!(rename(rename(rename(state))), state);
            if fixed_by_rotation(state) {
                fixed.push(state);
            }
        }
        assert_eq!(fixed, vec![0, 7]);
        let mut listed = 0usize;
        each_commuting_update(|update| {
            listed += 1;
            assert!(commutes_with_rotation(update));
            for start in [0u8, 7] {
                for steps in 0..=ROUND_MAX {
                    let reached = rounds(update, start, steps).expect("census update");
                    assert!(fixed_by_rotation(reached), "round {steps}");
                    assert_eq!(mark_at(reached, 0), mark_at(reached, 1));
                    for site in 0..TRIANGLE_SITES {
                        let moved = shift(site).expect("triangle site");
                        assert_eq!(mark_at(rename(reached), moved), mark_at(reached, site));
                    }
                }
            }
        });
        assert_eq!(listed, 256);
        assert_eq!(commuting_update_count(), listed);
    }

    #[test]
    fn triangle_sites_zero_and_one_agree_only_with_the_rotation_hypotheses() {
        assert_ne!(0usize, 1usize);
        assert_eq!(shift(0), Some(1));
        assert_eq!(shift(1), Some(2));
        assert_eq!(shift(2), Some(0));
        assert_eq!(shift(3), None);
        for state in [0u8, 7] {
            assert_eq!(mark_at(state, 0), mark_at(state, 1));
        }
        assert!(!fixed_by_rotation(1));
        assert_ne!(mark_at(1, 0), mark_at(1, 1));
        let breaks_commutation = [1u8; TRIANGLE_STATES];
        assert!(!commutes_with_rotation(&breaks_commutation));
        let moved = rounds(&breaks_commutation, 0, 1).expect("table stays on the carrier");
        assert_ne!(mark_at(moved, 0), mark_at(moved, 1));
        assert_eq!(indexed_landmark(0), Some(0));
        assert_eq!(indexed_landmark(1), Some(1));
        assert_ne!(indexed_landmark(0), indexed_landmark(shift(0).expect("site 0")));
        assert_eq!(rounds(&[0u8; TRIANGLE_STATES], 0, 0), Some(0));
    }
}
