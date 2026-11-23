//! DER-16207 (`BOXSUBDIVISION`).
//!
//! Finite census of `lean4/WitnessedDifference/BoxSubdivision.lean`.
//! The Lean file is not changed. `locate_child`, `child_locate`, and
//! `volume_conservation` stay there. This census does not range over every
//! level. It does not state a smooth metric or a continuum limit.
//!
//! A cell at level `n` is a triple of integer coordinates, each strictly
//! below `2^n`. An octant is a triple with each coordinate in `{0, 1}`.
//! `split_axis` is `2 * i + b`. `parent_axis` is integer division by `2`.
//! `side` is the remainder modulo `2`. `child` applies `split_axis` on each
//! axis. `locate` returns the parent cell and the octant. The volume
//! denominator at level `n` is `8^n`. No floating value is formed.
//!
//! Task: check `locate(child(parent, octant)) = (parent, octant)` on every
//! parent cell and every octant in the comparison class, and check
//! `child(locate(cell)) = cell` on every cell of the next level. Comparison
//! class: parent levels `n` from `0` through `3`. That is `585` parents
//! (`1 + 8 + 64 + 512`) and `4680` parent-octant pairs
//! (`8 + 64 + 512 + 4096`). The next-level cells are the cells at levels `1`
//! through `4`, also `4680`. Cost measure: one `child` and one `locate` on
//! each of the `4680` pairs, and one `locate` and one `child` on each of the
//! `4680` cells. A parent level of `4` or greater is not a row. A coordinate
//! that is not strictly below `2^n` is not a cell at level `n`. An octant
//! coordinate outside `{0, 1}` is not an octant.
//!
//! Task: check `8 * 8^n = 8^(n+1)`. Comparison class: exponents `n` from `0`
//! through `12` (`13` exponents). Cost measure: one integer power `8^n`, one
//! multiplication by `8`, one integer power `8^(n+1)`, and one equality, on
//! each exponent. Exponent `13` or greater is not a row. The two checks do
//! not claim every level.

/// Largest parent level in the cell comparison class. The levels are `0` through `3`.
pub const PARENT_LEVEL_MAX: u32 = 3;

/// Largest exponent in the volume comparison class. The exponents are `0` through `12`.
pub const VOLUME_EXPONENT_MAX: u32 = 12;

/// One axis coordinate. A level-`n` cell uses three coordinates, each below `2^n`.
pub type Coord = u32;

/// A cell, named by its lower corner in grid units.
pub type Cell = (Coord, Coord, Coord);

/// An octant. Each coordinate is `0` or `1` when the octant is in the census.
pub type Octant = (Coord, Coord, Coord);

/// Counts for the cells and volume exponents inside the comparison class.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BoxCensus {
    pub parents: u32,
    pub parents_by_level: [u32; 4],
    pub locate_child_rows: u32,
    pub locate_child_holds: u32,
    pub pairs_by_level: [u32; 4],
    pub child_locate_rows: u32,
    pub child_locate_holds: u32,
    pub cells_by_level: [u32; 4],
    pub volume_rows: u32,
    pub volume_holds: u32,
    pub max_parent_level: u32,
    pub max_volume_exponent: u32,
}

fn axis_bound(n: u32) -> Option<u32> {
    1u32.checked_shl(n)
}

fn in_octant(b: Coord) -> bool {
    b < 2
}

/// `2^n`, the number of axis positions at level `n`.
pub fn level_bound(n: u32) -> Option<u32> {
    axis_bound(n)
}

/// `true` when `n` is `0` through [`PARENT_LEVEL_MAX`] and each coordinate is strictly below `2^n`.
pub fn parent_in_census(n: u32, cell: Cell) -> bool {
    match level_bound(n) {
        Some(bound) if n <= PARENT_LEVEL_MAX => {
            cell.0 < bound && cell.1 < bound && cell.2 < bound
        }
        _ => false,
    }
}

/// `true` when each octant coordinate lies in `{0, 1}`.
pub fn octant_in_census(octant: Octant) -> bool {
    in_octant(octant.0) && in_octant(octant.1) && in_octant(octant.2)
}

/// `true` when parent level `n` is in the cell census and `cell` is a level-`(n+1)` cell.
pub fn child_in_census(n: u32, cell: Cell) -> bool {
    if n > PARENT_LEVEL_MAX {
        return false;
    }
    match n.checked_add(1).and_then(level_bound) {
        Some(bound) => cell.0 < bound && cell.1 < bound && cell.2 < bound,
        None => false,
    }
}

/// `true` when `n` is an exponent from `0` through [`VOLUME_EXPONENT_MAX`].
pub fn volume_exponent_in_census(n: u32) -> bool {
    n <= VOLUME_EXPONENT_MAX
}

/// Lean `splitAxis`: `2 * i + b` at parent level `n`.
pub fn split_axis(n: u32, i: Coord, b: Coord) -> Option<Coord> {
    let parent_bound = level_bound(n)?;
    let child_bound = level_bound(n.checked_add(1)?)?;
    if i >= parent_bound || !in_octant(b) {
        return None;
    }
    let value = i.checked_mul(2)?.checked_add(b)?;
    if value < child_bound {
        Some(value)
    } else {
        None
    }
}

/// Lean `parentAxis`: integer quotient by `2`.
pub fn parent_axis(j: Coord) -> Coord {
    j / 2
}

/// Lean `side`: remainder modulo `2`.
pub fn side(j: Coord) -> Coord {
    j % 2
}

/// Lean `child`. `None` when the parent or the octant is outside level `n`.
pub fn child(n: u32, parent: Cell, octant: Octant) -> Option<Cell> {
    Some((
        split_axis(n, parent.0, octant.0)?,
        split_axis(n, parent.1, octant.1)?,
        split_axis(n, parent.2, octant.2)?,
    ))
}

/// Lean `locate`. The quotient and the remainder do not need the level.
pub fn locate(cell: Cell) -> (Cell, Octant) {
    (
        (parent_axis(cell.0), parent_axis(cell.1), parent_axis(cell.2)),
        (side(cell.0), side(cell.1), side(cell.2)),
    )
}

/// Lean `volumeDenominator`: `8^n`, computed by `n` multiplications.
pub fn volume_denominator(n: u32) -> Option<u64> {
    let mut acc = 1u64;
    for _ in 0..n {
        acc = acc.checked_mul(8)?;
    }
    Some(acc)
}

/// Lean `volume_conservation` at one exponent: `8 * 8^n = 8^(n+1)`.
pub fn volume_conserves(n: u32) -> Option<bool> {
    let left = volume_denominator(n)?.checked_mul(8)?;
    let right = volume_denominator(n.checked_add(1)?)?;
    Some(left == right)
}

/// Census of the comparison class. Parent level `4` and exponent `13` are not visited.
pub fn integer_census() -> BoxCensus {
    let mut census = BoxCensus::default();
    for n in 0..=PARENT_LEVEL_MAX {
        let Some(bound) = level_bound(n) else {
            continue;
        };
        let Some(child_bound) = level_bound(n + 1) else {
            continue;
        };
        for x in 0..bound {
            for y in 0..bound {
                for z in 0..bound {
                    let parent = (x, y, z);
                    census.parents += 1;
                    census.parents_by_level[n as usize] += 1;
                    for a in 0..2 {
                        for b in 0..2 {
                            for c in 0..2 {
                                let octant = (a, b, c);
                                census.locate_child_rows += 1;
                                census.pairs_by_level[n as usize] += 1;
                                if let Some(child_cell) = child(n, parent, octant) {
                                    if locate(child_cell) == (parent, octant) {
                                        census.locate_child_holds += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        for x in 0..child_bound {
            for y in 0..child_bound {
                for z in 0..child_bound {
                    let cell = (x, y, z);
                    census.child_locate_rows += 1;
                    census.cells_by_level[n as usize] += 1;
                    let (parent, octant) = locate(cell);
                    if child(n, parent, octant) == Some(cell) {
                        census.child_locate_holds += 1;
                    }
                }
            }
        }
        census.max_parent_level = n;
    }
    for n in 0..=VOLUME_EXPONENT_MAX {
        census.volume_rows += 1;
        if volume_conserves(n) == Some(true) {
            census.volume_holds += 1;
        }
        census.max_volume_exponent = n;
    }
    census
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn box_subdivision_census() {
        let census = integer_census();
        assert_eq!(census.parents_by_level, [1, 8, 64, 512]);
        assert_eq!(census.parents, 1 + 8 + 64 + 512);
        assert_eq!(census.pairs_by_level, [8, 64, 512, 4096]);
        assert_eq!(census.cells_by_level, [8, 64, 512, 4096]);
        assert_eq!(census.locate_child_rows, 8 + 64 + 512 + 4096);
        assert_eq!(census.child_locate_rows, census.locate_child_rows);
        assert_eq!(census.locate_child_holds, census.locate_child_rows);
        assert_eq!(census.child_locate_holds, census.child_locate_rows);
        assert_eq!(census.volume_rows, 13);
        assert_eq!(census.volume_holds, 13);
        assert_eq!(census.max_parent_level, PARENT_LEVEL_MAX);
        assert_eq!(census.max_volume_exponent, VOLUME_EXPONENT_MAX);

        let origin = (0, 0, 0);
        assert!(parent_in_census(0, origin));
        assert_eq!(child(0, origin, (1, 0, 1)), Some((1, 0, 1)));
        assert_eq!(locate((1, 0, 1)), (origin, (1, 0, 1)));

        let parent = (1, 0, 1);
        let octant = (1, 1, 0);
        assert!(parent_in_census(1, parent));
        assert!(octant_in_census(octant));
        assert_eq!(child(1, parent, octant), Some((3, 1, 2)));
        assert_eq!(locate((3, 1, 2)), (parent, octant));

        assert_eq!(volume_denominator(0), Some(1));
        assert_eq!(volume_denominator(1), Some(8));
        assert_eq!(volume_denominator(12), Some(68_719_476_736));
        assert_eq!(volume_denominator(13), Some(549_755_813_888));
        assert_eq!(
            volume_denominator(12).and_then(|d| d.checked_mul(8)),
            volume_denominator(13)
        );
        assert_eq!(volume_conserves(0), Some(true));
        assert_eq!(volume_conserves(12), Some(true));
    }

    /// Parent level `4`, a coordinate equal to `2^n`, an octant coordinate `2`,
    /// and volume exponent `13` are not rows.
    #[test]
    fn box_subdivision_outside_rows_are_not_counted() {
        assert!(parent_in_census(3, (7, 0, 7)));
        assert!(child_in_census(3, (15, 0, 15)));
        assert!(octant_in_census((0, 1, 0)));
        assert!(volume_exponent_in_census(0));
        assert!(volume_exponent_in_census(12));

        assert!(!parent_in_census(4, (0, 0, 0)));
        assert!(!parent_in_census(3, (8, 0, 0)));
        assert!(!child_in_census(3, (16, 0, 0)));
        assert!(!child_in_census(4, (0, 0, 0)));
        assert!(!octant_in_census((2, 0, 0)));
        assert!(!octant_in_census((0, 0, 2)));
        assert!(!volume_exponent_in_census(13));
        assert!(child(1, (1, 0, 1), (2, 0, 0)).is_none());

        // One excluded exponent still meets the integer identity. It is not a census row.
        assert_eq!(volume_conserves(13), Some(true));
        // One parent at excluded level 4 round-trips with one octant. That pair is not a row.
        assert_eq!(child(4, (0, 0, 0), (1, 0, 1)), Some((1, 0, 1)));
        assert_eq!(locate((1, 0, 1)), ((0, 0, 0), (1, 0, 1)));

        let census = integer_census();
        assert_eq!(census.max_parent_level, 3);
        assert_eq!(census.max_volume_exponent, 12);
        assert_eq!(census.locate_child_rows, 4680);
        assert_eq!(census.volume_rows, 13);
        assert!(census.parents < 585 + 4096);
        assert!(census.volume_rows < 13 + 1);
    }
}
