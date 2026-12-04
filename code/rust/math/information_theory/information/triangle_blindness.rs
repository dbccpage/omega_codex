//! DER-98. Triangle blindness of integer tables and cone deciding sets.
//!
//! Lean module mirrored: `WitnessedDifference.TriangleBlindness`
//! (`fm/lean/Math/WitnessedDifference/TriangleBlindness.lean`): `twoWay`, `around`, `Blind`,
//! `Nothing`, `nothing_iff_gradient`, `blind_three_iff`, `blind_three_not_nothing`,
//! `arc_not_blind`, `one_way_not_blind`, `blind_four`, `blind_four_not_nothing`,
//! `blind_four_conclusion_not_blind`, `blind_five`, `blind_loops_not_nothing`,
//! `cone_decides`, `cone_needs_two_way`, `cone_needs_loops`, `two_triples_do_not_decide`.
//!
//! Legacy source: new, no legacy Rust source. The Lean module rebuilds H3V7N5QF at
//! e38945d146faaa2c60dcae96cb6b6c6c5123bf38.
//!
//! No minimum is stated. The content is which finite sets of checks decide that a table
//! is a gradient (`Nothing`): all three-term sums on distinct terms do not (at 3 and 4
//! terms), while loops, two-way sums and the triangles through one fixed term do.
//! A structural statement about integer tables; a mechanised mirror on small tables
//! with entries in -1..=1, not a proof.

/// An integer table on `n` terms.
pub type Table = Vec<Vec<i64>>;

/// Lean `twoWay e x y`.
pub fn two_way(e: &Table, x: usize, y: usize) -> i64 {
    e[x][y] + e[y][x]
}

/// Lean `around e x y z`.
pub fn around(e: &Table, x: usize, y: usize, z: usize) -> i64 {
    e[x][y] + e[y][z] + e[z][x]
}

/// Lean `Blind n e`: every triangle on three distinct terms sums to zero.
pub fn blind(e: &Table) -> bool {
    let n = e.len();
    (0..n).all(|x| {
        (0..n).all(|y| (0..n).all(|z| x == y || y == z || x == z || around(e, x, y, z) == 0))
    })
}

/// Lean `Nothing n e`: loops, two-way sums and all triangles vanish.
pub fn nothing(e: &Table) -> bool {
    let n = e.len();
    (0..n).all(|x| e[x][x] == 0)
        && (0..n).all(|x| (0..n).all(|y| two_way(e, x, y) == 0))
        && (0..n).all(|x| (0..n).all(|y| (0..n).all(|z| around(e, x, y, z) == 0)))
}

/// The right side of Lean `nothing_iff_gradient`: `e x y = g x - g y` for some `g`
/// (if any `g` works then `g x = e x 0` does).
pub fn is_gradient(e: &Table) -> bool {
    let n = e.len();
    (0..n).all(|x| (0..n).all(|y| e[x][y] == e[x][0] - e[y][0]))
}

/// The hypotheses of Lean `cone_decides` with apex `c`.
pub fn cone_checks(e: &Table, c: usize) -> bool {
    let n = e.len();
    (0..n).all(|x| e[x][x] == 0)
        && (0..n).all(|x| (0..n).all(|y| x == y || two_way(e, x, y) == 0))
        && (0..n).all(|x| (0..n).all(|y| c == x || c == y || x == y || around(e, c, x, y) == 0))
}

/// Build a table from the listed nonzero entries.
pub fn table(n: usize, entries: &[(usize, usize, i64)]) -> Table {
    let mut t = vec![vec![0; n]; n];
    for &(x, y, v) in entries {
        t[x][y] = v;
    }
    t
}

/// Every table on `n` terms with entries in `-1..=1`; with `loops_zero` the diagonal is 0.
pub fn small_tables(n: usize, loops_zero: bool) -> impl Iterator<Item = Table> {
    let cells: Vec<(usize, usize)> =
        (0..n).flat_map(|x| (0..n).map(move |y| (x, y))).filter(|&(x, y)| !(loops_zero && x == y)).collect();
    (0..3usize.pow(cells.len() as u32)).map(move |code| {
        let mut t = vec![vec![0i64; n]; n];
        let mut c = code;
        for &(x, y) in &cells {
            t[x][y] = (c % 3) as i64 - 1;
            c /= 3;
        }
        t
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nothing_iff_gradient_three() {
        // nothing_iff_gradient, blind_three_iff and cone_decides over all 19683 tables on
        // 3 terms with entries in -1..=1.
        let mut gradients = 0;
        for e in small_tables(3, false) {
            assert_eq!(nothing(&e), is_gradient(&e));
            gradients += usize::from(is_gradient(&e));
            let three = around(&e, 0, 1, 2) == 0 && two_way(&e, 0, 1) + two_way(&e, 1, 2) + two_way(&e, 0, 2) == 0;
            assert_eq!(blind(&e), three);
            for c in 0..3 {
                if cone_checks(&e, c) {
                    assert!(nothing(&e));
                }
            }
        }
        assert!(gradients > 1);
    }

    #[test]
    fn blind_four_exhaustive() {
        // blind_four over all 531441 loop-free tables on 4 terms with entries in -1..=1;
        // nothing_iff_gradient on the blind ones.
        let mut blind_count = 0;
        for e in small_tables(4, true) {
            if !blind(&e) {
                continue;
            }
            blind_count += 1;
            assert_eq!(two_way(&e, 0, 1), two_way(&e, 2, 3));
            assert_eq!(two_way(&e, 0, 2), two_way(&e, 1, 3));
            assert_eq!(two_way(&e, 0, 3), two_way(&e, 1, 2));
            assert_eq!(two_way(&e, 0, 1) + two_way(&e, 0, 2) + two_way(&e, 0, 3), 0);
            assert_eq!(nothing(&e), is_gradient(&e));
        }
        assert!(blind_count > 0);
    }

    #[test]
    fn blind_not_nothing_at_three_and_four() {
        // blind_three_not_nothing, blind_four_not_nothing, cone_needs_two_way.
        let b3 = table(3, &[(0, 1, 1), (0, 2, 1), (2, 1, -1), (2, 0, -1)]);
        assert!(blind(&b3) && (0..3).all(|x| b3[x][x] == 0));
        assert_eq!(two_way(&b3, 0, 1), 1);
        assert!(!nothing(&b3));
        let b4 = table(4, &[(1, 0, 1), (2, 3, 1), (0, 2, -1), (3, 1, -1)]);
        assert!(blind(&b4) && (0..4).all(|x| b4[x][x] == 0));
        assert_eq!((two_way(&b4, 0, 1), two_way(&b4, 0, 2)), (1, -1));
        assert!(!nothing(&b4));
    }

    #[test]
    fn blind_five_fixture() {
        // blind_five: at 5 terms a blind loop-free table is Nothing. Checked on the tables
        // built from a two-way value w on every pair and a gradient: blind forces w = 0.
        // blind_loops_not_nothing: the loop table is blind and not Nothing.
        for w in -1i64..=1 {
            for gcode in 0..3usize.pow(4) {
                let g: Vec<i64> = std::iter::once(0).chain((0..4).map(|i| (gcode / 3usize.pow(i) % 3) as i64 - 1)).collect();
                let mut e = vec![vec![0i64; 5]; 5];
                for x in 0..5 {
                    for y in 0..5 {
                        if x != y {
                            e[x][y] = g[x] - g[y] + if x < y { w } else { 0 };
                        }
                    }
                }
                if blind(&e) {
                    assert!(nothing(&e));
                }
                assert_eq!(nothing(&e), w == 0);
            }
        }
        for n in 1..=5 {
            let lp: Table = (0..n).map(|x| (0..n).map(|y| i64::from(x == y)).collect()).collect();
            assert!(blind(&lp) && !nothing(&lp));
        }
    }

    #[test]
    fn negative_fixtures() {
        // arc_not_blind, one_way_not_blind, blind_four_conclusion_not_blind,
        // cone_needs_loops, two_triples_do_not_decide.
        let arc3 = table(3, &[(0, 1, 1), (1, 0, -1)]);
        assert_eq!(two_way(&arc3, 0, 1) + two_way(&arc3, 1, 2) + two_way(&arc3, 0, 2), 0);
        assert_eq!(around(&arc3, 0, 1, 2), 1);
        assert!(!blind(&arc3));
        let one_way = table(3, &[(1, 0, 1)]);
        assert_eq!(around(&one_way, 0, 1, 2), 0);
        assert_eq!(around(&one_way, 0, 2, 1), 1);
        assert!(!blind(&one_way));
        let arc4 = table(4, &[(0, 1, 1), (1, 0, -1)]);
        assert_eq!(two_way(&arc4, 0, 1), two_way(&arc4, 2, 3));
        assert_eq!(two_way(&arc4, 0, 1) + two_way(&arc4, 0, 2) + two_way(&arc4, 0, 3), 0);
        assert!(!blind(&arc4));
        let lp = table(3, &[(0, 0, 1), (1, 1, 1), (2, 2, 1)]);
        assert!((0..3).all(|x| (0..3).all(|y| x == y || two_way(&lp, x, y) == 0)));
        assert!(!nothing(&lp));
        let tt = table(4, &[(2, 3, 1), (3, 2, -1)]);
        assert!((0..4).all(|x| (0..4).all(|y| x == y || two_way(&tt, x, y) == 0)));
        assert!((1..4).all(|x| (1..4).all(|y| x == y || !(x == 1 || y == 1) || around(&tt, 0, x, y) == 0)));
        assert_eq!(around(&tt, 0, 2, 3), 1);
        assert!(!nothing(&tt) && !cone_checks(&tt, 0));
    }
}
