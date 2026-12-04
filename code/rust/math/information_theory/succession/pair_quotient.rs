//! DER-29 (SLICE-XIV-PAIR-QUOTIENT-MULTIPLICITY-AND-SYMMETRY-FLOOR-BRIDGE).
//!
//! Lean module mirrored exhaustively: `fm/lean/TorsorAndOperations.lean`, Section 7
//! (`diagSwap_involutive_and_free`, `transposePair_fixed_iff_diagonal`,
//! `pairToFin3_surjective`, `pairToFin3_kernel_iff`,
//! `pairToFin3_intertwines_swap3_and_offer12`, `pairToFin3Dual_intertwines_swap3`), with
//! `swap3`, `offer12` of the same file and `counterpart`, `difference` of
//! `fm/lean/PrimitiveDifference.lean`.
//!
//! Legacy source: new, no legacy source (written from the Lean statements).
//!
//! The carriers are finite (four pairs, three classes), so every statement here is checked
//! on all of its instances. This narrows nothing about OWE-06: the three-element carrier is
//! reached only as a quotient of a product, as the DAG entry says.

/// A pair in `Bool × Bool`.
pub type Pair = (bool, bool);

/// `diagSwap p = (counterpart p.1, counterpart p.2)`.
pub fn diag_swap(p: Pair) -> Pair {
    (!p.0, !p.1)
}

/// `transposePair p = (p.2, p.1)`.
pub fn transpose_pair(p: Pair) -> Pair {
    (p.1, p.0)
}

/// `difference x y = xor x y`.
pub fn difference(x: bool, y: bool) -> bool {
    x ^ y
}

/// `pairToFin3`: the diagonal orbit goes to `0`.
pub fn pair_to_fin3(p: Pair) -> u8 {
    match p {
        (false, false) | (true, true) => 0,
        (false, true) => 1,
        (true, false) => 2,
    }
}

/// `pairToFin3Dual`: the off-diagonal orbit goes to `0`.
pub fn pair_to_fin3_dual(p: Pair) -> u8 {
    match p {
        (false, true) | (true, false) => 0,
        (false, false) => 1,
        (true, true) => 2,
    }
}

/// `swap3`: fixes `0`, exchanges `1` and `2`.
pub fn swap3(k: u8) -> u8 {
    match k {
        1 => 2,
        2 => 1,
        other => other,
    }
}

/// `offer12`: the two-element subset `{1, 2}`.
pub fn offer12(k: u8) -> bool {
    k == 1 || k == 2
}

/// The four pairs.
pub fn pairs() -> [Pair; 4] {
    [(false, false), (false, true), (true, false), (true, true)]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diag_swap_is_a_free_involution_preserving_difference() {
        for p in pairs() {
            assert_eq!(diag_swap(diag_swap(p)), p);
            assert_ne!(diag_swap(p), p);
            let d = diag_swap(p);
            assert_eq!(difference(d.0, d.1), difference(p.0, p.1));
        }
    }

    #[test]
    fn transpose_fixes_exactly_the_diagonal() {
        for p in pairs() {
            assert_eq!(transpose_pair(transpose_pair(p)), p);
            assert_eq!(transpose_pair(p) == p, !difference(p.0, p.1));
        }
    }

    #[test]
    fn pair_to_fin3_is_surjective_with_the_stated_kernel() {
        for k in 0..3u8 {
            assert!(pairs().iter().any(|&p| pair_to_fin3(p) == k));
        }
        for p in pairs() {
            for q in pairs() {
                assert_eq!(
                    pair_to_fin3(p) == pair_to_fin3(q),
                    p == q || (!difference(p.0, p.1) && !difference(q.0, q.1))
                );
            }
        }
        // Class sizes: 2, 1, 1.
        let sizes: Vec<usize> =
            (0..3u8).map(|k| pairs().iter().filter(|&&p| pair_to_fin3(p) == k).count()).collect();
        assert_eq!(sizes, vec![2, 1, 1]);
    }

    #[test]
    fn both_quotients_intertwine_the_symmetries() {
        for p in pairs() {
            assert_eq!(pair_to_fin3(diag_swap(p)), swap3(pair_to_fin3(p)));
            assert_eq!(pair_to_fin3(transpose_pair(p)), swap3(pair_to_fin3(p)));
            assert_eq!(offer12(pair_to_fin3(p)), difference(p.0, p.1));
            assert_eq!(pair_to_fin3_dual(diag_swap(p)), swap3(pair_to_fin3_dual(p)));
            assert_eq!(pair_to_fin3_dual(transpose_pair(p)), pair_to_fin3_dual(p));
            assert_eq!(offer12(pair_to_fin3_dual(p)), !difference(p.0, p.1));
        }
        // offer12 is swap3-invariant and holds no swap3-fixed member.
        for k in 0..3u8 {
            assert_eq!(offer12(swap3(k)), offer12(k));
            assert!(!offer12(k) || swap3(k) != k);
        }
    }
}
