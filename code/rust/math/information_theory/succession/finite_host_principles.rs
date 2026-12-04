//! DER-16120 (`FINITE-HOST-PRINCIPLES`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/FiniteHostPrinciples.lean`.
//! The Lean file is not changed. `finite_comprehension_iff_em` stays there:
//! a decidable bit on `Fin n` is not excluded middle for every proposition.
//! `diagonal_total_unique` stays there: its premise is excluded middle for an
//! arbitrary `returnsTrue`, and this table does not supply that premise.
//!
//! Task: decide whether a total relation on `Fin n` has a section.
//! Comparison class: every subset of `Fin n × Fin n`, for `n` from `0`
//! through `4`. Cost measure: the number of domain indices read while
//! building one least-index section. `n = 5` and any other codomain are not
//! scanned. The census does not replace `finite_selection`.
//!
//! Task: decide access, atom monotonicity, excluded middle at the root, weak
//! excluded middle at the root, and whether one Boolean read of the atom
//! persists on every world accessible from the root. Comparison class: the
//! three worlds `root`, `left`, and `right`, every ordered pair, and both
//! Boolean values. Cost measure: the number of worlds read, which is three.
//! The census does not interpret another frame.
//!
//! Task: decide whether a row is a tracked Boolean graph of the diagonal.
//! Comparison class: program indices and input indices `0` through `7`, and
//! every assignment of those eight diagonal cells. Cost measure: one diagonal
//! cell per program index. Off-diagonal cells are not a separate scan.
//! Disagreement is already at the program's own index. The census does not
//! replace `diagonal_untracked` for every program.
//!
//! The choice-free Lean 4 calculus still needs a sound interpretation in the
//! relevant separating models. This census does not discharge that gap.

/// Largest `Fin n` in the selection census. `5` and above are not scanned.
pub const DOMAIN_MAX: usize = 4;

/// Largest program index in the diagonal table, inclusive.
pub const INDEX_MAX: usize = 7;

/// Program indices `0` through [`INDEX_MAX`].
pub const INDEX_COUNT: usize = 8;

/// Worlds in the fork, in the order root, left, right.
pub const WORLD_COUNT: usize = 3;

/// One world of the propositional fork.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum World {
    Root,
    Left,
    Right,
}

/// The three worlds, each read once by the fork census.
pub const WORLDS: [World; WORLD_COUNT] = [World::Root, World::Left, World::Right];

/// Least-index section of one total relation on `Fin n`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeastSection {
    pub values: [u8; DOMAIN_MAX],
    pub len: u8,
    /// Domain indices read. This equals `len` when the section is built.
    pub indices_read: u8,
}

fn pair_shift(n: usize, i: usize, y: usize) -> u32 {
    1u32 << (i * n + y)
}

/// `2^{n^2}` relations on `Fin n × Fin n`. `None` above [`DOMAIN_MAX`].
pub fn relation_count(n: usize) -> Option<u32> {
    if n > DOMAIN_MAX {
        return None;
    }
    Some(1u32 << (n * n))
}

/// `(2^n - 1)^n`, the total relations on `Fin n × Fin n`. `None` above [`DOMAIN_MAX`].
pub fn total_relation_count(n: usize) -> Option<u32> {
    if n > DOMAIN_MAX {
        return None;
    }
    let mut count = 1u32;
    let row = (1u32 << n) - 1;
    for _ in 0..n {
        count = count.checked_mul(row)?;
    }
    Some(count)
}

/// One least-index section of `rel`, or `None` when `n` is outside the census,
/// `rel` uses a bit outside the `n × n` square, or some index has no value.
pub fn least_section(n: usize, rel: u32) -> Option<LeastSection> {
    if n > DOMAIN_MAX {
        return None;
    }
    let width = n * n;
    if width < 32 && rel >> width != 0 {
        return None;
    }
    let mut values = [0u8; DOMAIN_MAX];
    for i in 0..n {
        let mut chosen = None;
        for y in 0..n {
            if rel & pair_shift(n, i, y) != 0 {
                chosen = Some(u8::try_from(y).ok()?);
                break;
            }
        }
        values[i] = chosen?;
    }
    Some(LeastSection {
        values,
        len: u8::try_from(n).ok()?,
        indices_read: u8::try_from(n).ok()?,
    })
}

/// `Access w v := w = root ∨ w = v`.
pub fn access(w: World, v: World) -> bool {
    w == World::Root || w == v
}

/// `Atom w := w = left`.
pub fn atom(w: World) -> bool {
    w == World::Left
}

/// `Neg Atom` at `w`: every accessible world fails the atom. Reads all three worlds.
pub fn neg_atom(w: World) -> bool {
    WORLDS.iter().all(|&v| !access(w, v) || !atom(v))
}

/// `Neg (Neg Atom)` at `w`. Reads all three worlds.
pub fn neg_neg_atom(w: World) -> bool {
    WORLDS.iter().all(|&v| !access(w, v) || !neg_atom(v))
}

/// `Atom root ∨ Neg Atom root`. False on this fork.
pub fn root_em() -> bool {
    atom(World::Root) || neg_atom(World::Root)
}

/// `Neg Atom root ∨ Neg (Neg Atom) root`. False on this fork.
pub fn root_wlem() -> bool {
    neg_atom(World::Root) || neg_neg_atom(World::Root)
}

/// `Atom v ↔ b` at every world accessible from the root.
pub fn persistent_root_bool(b: bool) -> bool {
    WORLDS.iter().all(|&v| !access(World::Root, v) || atom(v) == b)
}

/// A leaf accessible from the root where `b` disagrees with the atom.
/// `false` fails at `left` and `true` fails at `right`. The root is not the witness.
pub fn characteristic_witness(b: bool) -> Option<World> {
    [World::Left, World::Right]
        .into_iter()
        .find(|&v| access(World::Root, v) && atom(v) != b)
}

/// Bit `program` of `diag` is `returnsTrue program program`. `None` above [`INDEX_MAX`].
pub fn self_returns_true(diag: u8, program: usize) -> Option<bool> {
    if program > INDEX_MAX {
        return None;
    }
    Some((diag >> program) & 1 == 1)
}

/// Lean `Diagonal` at one table index: `(¬ returnsTrue n n) ↔ b = true`.
pub fn diagonal_at(diag: u8, index: usize, b: bool) -> Option<bool> {
    Some(!self_returns_true(diag, index)? == b)
}

/// The Boolean graph bit of the diagonal at `index`. `None` above [`INDEX_MAX`].
pub fn diagonal_graph_bit(diag: u8, index: usize) -> Option<bool> {
    Some(!self_returns_true(diag, index)?)
}

/// Whether row `program` matches the diagonal graph at input `program`.
///
/// A row that tracked the graph on `0..=7` would have to match here. The graph
/// bit is the opposite of this cell, so the match fails for every assignment.
pub fn row_agrees_at_self(diag: u8, program: usize) -> Option<bool> {
    Some(self_returns_true(diag, program)? == diagonal_graph_bit(diag, program)?)
}

/// No row `0..=7` is a tracked Boolean graph of the diagonal on this table.
pub fn no_row_tracks_diagonal(diag: u8) -> bool {
    (0..INDEX_COUNT).all(|program| row_agrees_at_self(diag, program) == Some(false))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_host_selection_builds_one_section() {
        const TOTAL: [u32; 5] = [1, 1, 9, 343, 50_625];
        for n in 0..=DOMAIN_MAX {
            let count = relation_count(n).expect("n is inside the census");
            assert_eq!(total_relation_count(n), Some(TOTAL[n]));
            let mut total = 0u32;
            for rel in 0..count {
                match least_section(n, rel) {
                    Some(section) => {
                        assert_eq!(usize::from(section.len), n);
                        assert_eq!(section.indices_read, section.len);
                        for i in 0..n {
                            let y = usize::from(section.values[i]);
                            assert!(y < n, "section lands in Fin n");
                            assert_ne!(rel & pair_shift(n, i, y), 0);
                            for earlier in 0..y {
                                assert_eq!(rel & pair_shift(n, i, earlier), 0, "least index");
                            }
                        }
                        total += 1;
                    }
                    None => {
                        let missing = (0..n).any(|i| (0..n).all(|y| rel & pair_shift(n, i, y) == 0));
                        assert!(missing, "a section search stops only on a missing index");
                    }
                }
            }
            assert_eq!(total, TOTAL[n], "n={n}");
        }
        assert_eq!(relation_count(DOMAIN_MAX + 1), None);
        assert_eq!(total_relation_count(DOMAIN_MAX + 1), None);
        assert_eq!(least_section(DOMAIN_MAX + 1, 0), None);
        assert_eq!(least_section(1, 0), None);
        assert_eq!(least_section(0, 1), None);
        let one = least_section(1, 1).expect("the only pair on Fin 1");
        assert_eq!(one.values[0], 0);
        assert_eq!(one.indices_read, 1);
    }

    #[test]
    fn finite_host_fork_exhausts_three_worlds() {
        const ACCESS: [[bool; WORLD_COUNT]; WORLD_COUNT] = [
            [true, true, true],
            [false, true, false],
            [false, false, true],
        ];
        const ATOM: [bool; WORLD_COUNT] = [false, true, false];
        assert_eq!(WORLDS.len(), WORLD_COUNT);
        for (wi, &w) in WORLDS.iter().enumerate() {
            assert_eq!(atom(w), ATOM[wi]);
            assert!(access(w, w), "access_refl");
            for (vi, &v) in WORLDS.iter().enumerate() {
                assert_eq!(access(w, v), ACCESS[wi][vi]);
                if access(w, v) && atom(w) {
                    assert!(atom(v), "atom_monotone");
                }
                for &u in &WORLDS {
                    if access(w, v) && access(v, u) {
                        assert!(access(w, u), "access_trans");
                    }
                }
            }
        }
        assert!(access(World::Root, World::Left));
        assert!(!access(World::Left, World::Root));
        assert!(atom(World::Left));
        assert!(!atom(World::Root));
        assert!(!neg_atom(World::Root));
        assert!(!neg_atom(World::Left));
        assert!(neg_atom(World::Right));
        assert!(!neg_neg_atom(World::Root));
        assert!(!root_em());
        assert!(!root_wlem());
        assert!(!persistent_root_bool(false));
        assert!(!persistent_root_bool(true));
        assert_eq!(characteristic_witness(false), Some(World::Left));
        assert_eq!(characteristic_witness(true), Some(World::Right));
    }

    #[test]
    fn finite_host_diagonal_rows_miss_the_graph() {
        for diag in 0..=u8::MAX {
            assert!(no_row_tracks_diagonal(diag), "diag={diag}");
            for index in 0..INDEX_COUNT {
                assert_eq!(row_agrees_at_self(diag, index), Some(false));
                let mut hits = 0u8;
                for b in [false, true] {
                    if diagonal_at(diag, index, b) == Some(true) {
                        hits += 1;
                        assert_eq!(diagonal_graph_bit(diag, index), Some(b));
                    }
                }
                assert_eq!(hits, 1, "one Boolean fits this cell");
            }
        }
        assert_eq!(self_returns_true(0, INDEX_MAX + 1), None);
        assert_eq!(diagonal_at(0, INDEX_MAX + 1, true), None);
        assert_eq!(diagonal_graph_bit(0, INDEX_MAX + 1), None);
        assert_eq!(row_agrees_at_self(0, INDEX_MAX + 1), None);
        assert_eq!(diagonal_graph_bit(0b0000_0001, 0), Some(false));
        assert_eq!(diagonal_graph_bit(0b0000_0000, 0), Some(true));
    }
}
