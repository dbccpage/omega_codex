//! DER-16206 (`SHIFTMINIMUMBOUNDS`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/ShiftMinimumBounds.lean`.
//! The Lean file is not changed. `reverse_cost_le` and `minimum_bounds` stay
//! there. This census does not range over every state and does not range over
//! every integer potential. It does not claim that the potential box contains
//! a global integer minimizer.
//!
//! The excess table is `St::excess_table` and the shift sum is `shift_sum`,
//! both from `spine::information::change_cost` (the mirror of
//! `PairExcessCost.excess` and `GaugeCostDistance.shiftSum`). `phi1`,
//! `loopSum`, and `twoWaySum` are the sums in `ShiftSumPhiOne.lean`, read off
//! that same table. No second table is built.
//!
//! Task: for each atom list and each potential in the comparison class, check
//! `reverse_cost_le` and check that `loopSum + twoWaySum` is at most
//! `shiftSum`. For each list, check that the least `shiftSum` inside the
//! potential box is at most `loopSum + twoWaySum + 2 * phi1(excess, h)` for
//! every `h` in the box. Comparison class: term counts `n` from `0` through
//! `2`; ordered atom lists of length `0` through `2` whose relation is `r` or
//! `s` and whose endpoints both lie strictly below `n`; potentials that assign
//! each present term a value in `{-1, 0, 1}`. That is `81` lists (`1 + 7 + 73`)
//! and `679` pairs (`1 + 21 + 657`). Cost measure: one existing excess table
//! per list (`81` tables). On each of the `679` pairs, one shift sum, one
//! oriented `phi1`, one reversed `phi1`, one loop sum, one two-way sum, and
//! the two comparisons. On each of the `81` lists, one minimum over its box
//! and one comparison of that minimum with the upper bound at every potential
//! in the box (`679` upper comparisons). A term count of `3` or greater is
//! not a row. A list of length `3` or greater is not a row. An endpoint that
//! is not strictly below `n` is not a row. A potential value outside
//! `{-1, 0, 1}`, or a potential whose length is not `n`, is not a row. No
//! floating value is formed.
//!
//! On these bounds each excess entry has absolute value at most `2` and each
//! in-box coboundary has absolute value at most `2`, so each absolute summand
//! is at most `4` and each shift sum is at most `16`. The sums stay inside
//! `usize` with no wrap.

use super::change_cost::{shift_sum, Atom, St};

/// Largest term count in the comparison class. The counts are `0`, `1`, and `2`.
pub const TERM_MAX: u8 = 2;

/// Longest atom list in the comparison class.
pub const ATOM_LEN_MAX: usize = 2;

/// Potential values on each present term.
pub const POTENTIAL_VALUES: [i64; 3] = [-1, 0, 1];

/// Counts for the lists and potentials inside the comparison class.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ShiftCensus {
    pub states: u32,
    pub states_by_n: [u32; 3],
    pub pairs: u32,
    pub pairs_by_n: [u32; 3],
    pub reverse_holds: u32,
    pub floor_holds: u32,
    pub box_upper_holds: u32,
    pub max_n: u8,
    pub max_len: u8,
}

/// `true` when `n` is `0` through [`TERM_MAX`] and every atom is an `r` or `s`
/// assertion with both endpoints strictly below `n`, of length at most
/// [`ATOM_LEN_MAX`].
pub fn list_in_census(n: u8, atoms: &[Atom]) -> bool {
    n <= TERM_MAX
        && atoms.len() <= ATOM_LEN_MAX
        && atoms.iter().all(|atom| atom.0 < 2 && atom.1 < n && atom.2 < n)
}

/// `true` when `g` assigns each of the `n` present terms a value in
/// [`POTENTIAL_VALUES`].
pub fn potential_in_box(n: u8, g: &[i64]) -> bool {
    g.len() == n as usize && g.iter().all(|value| POTENTIAL_VALUES.contains(value))
}

fn square(ex: &[Vec<i64>]) -> bool {
    ex.iter().all(|row| row.len() == ex.len())
}

fn nat_abs(value: i64) -> usize {
    value.unsigned_abs() as usize
}

/// Lean `loopSum`: the diagonal absolute excess. No shift moves it.
pub fn loop_sum(ex: &[Vec<i64>]) -> Option<usize> {
    if !square(ex) {
        return None;
    }
    let mut sum = 0usize;
    for x in 0..ex.len() {
        sum = sum.checked_add(nat_abs(ex[x][x]))?;
    }
    Some(sum)
}

/// Lean `twoWaySum`: `Σ_{x<y} |e(x,y) + e(y,x)|`. No shift moves it.
pub fn two_way_sum(ex: &[Vec<i64>]) -> Option<usize> {
    if !square(ex) {
        return None;
    }
    let mut sum = 0usize;
    for y in 1..ex.len() {
        for x in 0..y {
            sum = sum.checked_add(nat_abs(ex[x][y] + ex[y][x]))?;
        }
    }
    Some(sum)
}

/// Lean `phi1` on links `x → y` with `x < y`. `reversed` selects the cochain
/// `(x,y) ↦ -e(y,x)`; otherwise the cochain is `e`.
fn phi1(ex: &[Vec<i64>], g: &[i64], reversed: bool) -> Option<usize> {
    if !square(ex) || g.len() != ex.len() {
        return None;
    }
    let mut sum = 0usize;
    for y in 1..ex.len() {
        for x in 0..y {
            let cochain = if reversed { -ex[y][x] } else { ex[x][y] };
            let coboundary = g[y] - g[x];
            sum = sum.checked_add(nat_abs(cochain - coboundary))?;
        }
    }
    Some(sum)
}

/// Lean `phi1 n (excess G) T`.
pub fn phi1_excess(ex: &[Vec<i64>], g: &[i64]) -> Option<usize> {
    phi1(ex, g, false)
}

/// Lean `phi1 n (fun x y => -excess G y x) T`.
pub fn phi1_reverse(ex: &[Vec<i64>], g: &[i64]) -> Option<usize> {
    phi1(ex, g, true)
}

/// Lean `reverse_cost_le` at one potential.
pub fn reverse_cost_le(ex: &[Vec<i64>], g: &[i64]) -> bool {
    match (phi1_reverse(ex, g), phi1_excess(ex, g), two_way_sum(ex)) {
        (Some(reverse), Some(forward), Some(two_way)) => {
            forward.checked_add(two_way).is_some_and(|bound| reverse <= bound)
        }
        _ => false,
    }
}

/// Lean `shiftSum_ge_twoWay` at one potential: `loopSum + twoWaySum ≤ shiftSum`.
pub fn floor_le_shift(ex: &[Vec<i64>], g: &[i64]) -> bool {
    if g.len() != ex.len() || !square(ex) {
        return false;
    }
    match (loop_sum(ex), two_way_sum(ex)) {
        (Some(loops), Some(two_way)) => loops
            .checked_add(two_way)
            .is_some_and(|floor| floor <= shift_sum(ex, g)),
        _ => false,
    }
}

fn upper_bound(ex: &[Vec<i64>], h: &[i64]) -> Option<usize> {
    let floor = loop_sum(ex)?.checked_add(two_way_sum(ex)?)?;
    let doubled = phi1_excess(ex, h)?.checked_mul(2)?;
    floor.checked_add(doubled)
}

/// The least `shiftSum` on `pots` is at most the upper bound at every `h` in `pots`.
pub fn box_upper_holds(ex: &[Vec<i64>], pots: &[Vec<i64>]) -> bool {
    let Some(least) = pots.iter().map(|g| shift_sum(ex, g)).min() else {
        return false;
    };
    pots.iter()
        .all(|h| upper_bound(ex, h).is_some_and(|bound| least <= bound))
}

fn atom_kinds(n: u8) -> Vec<Atom> {
    let mut kinds = Vec::new();
    for relation in 0..2u8 {
        for x in 0..n {
            for y in 0..n {
                kinds.push((relation, x, y));
            }
        }
    }
    kinds
}

fn potentials(n: u8) -> Vec<Vec<i64>> {
    let mut pots = vec![Vec::new()];
    for _ in 0..n {
        let mut next = Vec::new();
        for prefix in &pots {
            for value in POTENTIAL_VALUES {
                let mut g = prefix.clone();
                g.push(value);
                next.push(g);
            }
        }
        pots = next;
    }
    pots
}

fn record(n: u8, atoms: &[Atom], pots: &[Vec<i64>], census: &mut ShiftCensus) {
    debug_assert!(list_in_census(n, atoms));
    debug_assert!(pots.iter().all(|g| potential_in_box(n, g)));
    let ex = St::new(n, atoms.to_vec()).excess_table();
    let index = n as usize;
    census.states += 1;
    census.states_by_n[index] += 1;
    census.max_n = census.max_n.max(n);
    census.max_len = census.max_len.max(atoms.len() as u8);
    for g in pots {
        census.pairs += 1;
        census.pairs_by_n[index] += 1;
        if reverse_cost_le(&ex, g) {
            census.reverse_holds += 1;
        }
        if floor_le_shift(&ex, g) {
            census.floor_holds += 1;
        }
    }
    if box_upper_holds(&ex, pots) {
        census.box_upper_holds += 1;
    }
}

fn walk(n: u8, kinds: &[Atom], len: usize, prefix: &mut Vec<Atom>, pots: &[Vec<i64>], census: &mut ShiftCensus) {
    if prefix.len() == len {
        record(n, prefix, pots, census);
        return;
    }
    for atom in kinds {
        prefix.push(*atom);
        walk(n, kinds, len, prefix, pots, census);
        prefix.pop();
    }
}

/// Census of the comparison class. Ordered lists are walked even when a
/// rearrangement has the same excess counts.
pub fn integer_census() -> ShiftCensus {
    let mut census = ShiftCensus::default();
    for n in 0..=TERM_MAX {
        let kinds = atom_kinds(n);
        let pots = potentials(n);
        for len in 0..=ATOM_LEN_MAX {
            walk(n, &kinds, len, &mut Vec::new(), &pots, &mut census);
        }
    }
    census
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shift_minimum_bounds_census() {
        let census = integer_census();
        assert_eq!(census.states_by_n, [1, 7, 73]);
        assert_eq!(census.states, 1 + 7 + 73);
        assert_eq!(census.pairs_by_n, [1, 21, 657]);
        assert_eq!(census.pairs, 1 + 21 + 657);
        assert_eq!(census.reverse_holds, census.pairs);
        assert_eq!(census.floor_holds, census.pairs);
        assert_eq!(census.box_upper_holds, census.states);
        assert_eq!(census.max_n, TERM_MAX);
        assert_eq!(census.max_len, ATOM_LEN_MAX as u8);
        assert_eq!(POTENTIAL_VALUES, [-1, 0, 1]);

        let swap_atoms = [(0u8, 0u8, 1u8), (0, 1, 0)];
        assert!(list_in_census(2, &swap_atoms));
        let swap = St::new(2, swap_atoms.to_vec()).excess_table();
        assert_eq!(swap, vec![vec![0, 1], vec![1, 0]]);
        assert_eq!(loop_sum(&swap), Some(0));
        assert_eq!(two_way_sum(&swap), Some(2));
        let box_pots = potentials(2);
        assert_eq!(box_pots.len(), 9);
        assert_eq!(
            box_pots.iter().map(|g| phi1_excess(&swap, g)).min().flatten(),
            Some(0)
        );
        assert_eq!(
            box_pots.iter().map(|g| shift_sum(&swap, g)).min(),
            Some(2)
        );
        let h = vec![0i64, 1];
        assert!(potential_in_box(2, &h));
        assert_eq!(phi1_excess(&swap, &h), Some(0));
        assert_eq!(phi1_reverse(&swap, &h), Some(2));
        assert!(reverse_cost_le(&swap, &h));
        assert!(floor_le_shift(&swap, &h));
        assert_eq!(shift_sum(&swap, &h), 2);
        assert!(box_upper_holds(&swap, &box_pots));
        // Inside this box the least shift sum is not the loop sum plus twice a
        // zero oriented objective. The stated upper bound still meets it,
        // because the two-way sum is present.
        assert!(2 > 0 + 2 * 0);
        assert!(2 <= 0 + 2 + 2 * 0);
    }

    /// Term count `3`, list length `3`, an endpoint that is not below `n`,
    /// and a potential value outside `{-1, 0, 1}` are not rows.
    #[test]
    fn shift_minimum_bounds_outside_rows_are_not_counted() {
        assert!(list_in_census(0, &[]));
        assert!(list_in_census(2, &[(0, 0, 1), (1, 1, 0)]));
        assert!(potential_in_box(0, &[]));
        assert!(potential_in_box(2, &[-1, 1]));

        assert!(!list_in_census(3, &[]));
        assert!(!list_in_census(2, &[(0, 0, 0), (0, 0, 1), (1, 1, 0)]));
        assert!(!list_in_census(2, &[(0, 2, 0)]));
        assert!(!list_in_census(1, &[(0, 0, 1)]));
        assert!(!list_in_census(1, &[(2, 0, 0)]));
        assert!(!potential_in_box(2, &[0, 2]));
        assert!(!potential_in_box(2, &[-2, 0]));
        assert!(!potential_in_box(2, &[0]));
        assert!(!potential_in_box(1, &[0, 0]));

        let census = integer_census();
        assert_eq!(census.max_n, 2);
        assert_eq!(census.max_len, 2);
        assert_eq!(census.states, 81);
        assert!(census.states < 81 + 1 + 18 + 18 * 18);
    }
}
