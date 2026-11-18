//! Checks for DER-11508 (`PhaseKernels.TransferSums`, Rust module
//! `omega_codex_kernels::spine::information::phase_kernels::transfer_sums`).
//!
//! What is compared with what, all on integer matrices:
//! - `trace_bound`: `|Tr T^m| <= Tr |T|^m` for every 2 x 2 matrix with entries in `-2..=2` and
//!   every 3 x 3 matrix with entries in `-1..=1`, at `m = 1..4`; `entry_bound` entry by entry;
//! - `nonneg_trace`: equality whenever no entry is negative;
//! - the closed-path census against the matrix product: the census sum is `Tr T^m` and the
//!   census of absolute weights is `Tr |T|^m`;
//! - the fixture `Triangle`: `T3 = 3 I - 2 A`, eigenvalue `-1` on `(1, 1, 1)` and `5` twice,
//!   27 closed paths at length 3 split 3 / 18 / 6 with weights 27 / 12 / -8, signed 249 against
//!   absolute 345; at length 2 both are 51;
//! - strict exactly when the census holds both a positive and a negative weight; a control
//!   with every weight negative gives `|Tr T^m| = Tr |T|^m`.

use omega_codex_kernels::spine::information::phase_kernels::transfer_sums::{
    abs, apply, box_matrices, path_census, pow, sums, trace, triangle,
};

#[test]
fn trace_and_entry_bounds_on_boxes() {
    let mut strict = 0;
    for (n, r) in [(2usize, 2i64), (3, 1)] {
        let ms = box_matrices(n, r);
        assert_eq!(ms.len(), ((2 * r + 1) as usize).pow((n * n) as u32));
        for t in &ms {
            for m in 1..=4u32 {
                let (s, a) = sums(t, m);
                assert!(s.abs() <= a, "{t:?} m = {m}");
                let (p, q) = (pow(t, m), pow(&abs(t), m));
                for i in 0..n {
                    for j in 0..n {
                        assert!(p[i][j].abs() <= q[i][j]);
                    }
                }
                strict += (s.abs() < a) as usize;
            }
        }
    }
    assert!(strict > 0);
}

#[test]
fn nonnegative_entries_give_equal_sums() {
    for t in box_matrices(3, 1).iter().map(|t| abs(t)) {
        for m in 1..=4u32 {
            let (s, a) = sums(&t, m);
            assert_eq!(s, a);
        }
    }
}

#[test]
fn census_matches_the_trace() {
    for t in box_matrices(2, 2).iter().step_by(7).chain(box_matrices(3, 1).iter().step_by(11)) {
        for m in 1..=4u32 {
            let c = path_census(t, m);
            assert_eq!(c.len(), t.len().pow(m));
            let signed: i64 = c.iter().map(|(_, w)| w).sum();
            let absolute: i64 = c.iter().map(|(_, w)| w.abs()).sum();
            assert_eq!((signed, absolute), sums(t, m), "{t:?} m = {m}");
            // strict exactly when the census has both a positive and a negative weight
            let neg = c.iter().any(|(_, w)| *w < 0);
            let pos = c.iter().any(|(_, w)| *w > 0);
            assert_eq!(signed.abs() < absolute, neg && pos, "{t:?} m = {m}");
        }
    }
}

#[test]
fn the_triangle_fixture() {
    let t = triangle();
    assert_eq!(apply(&t, &[1, 1, 1]), vec![-1, -1, -1]);
    assert_eq!(apply(&t, &[1, -1, 0]), vec![5, -5, 0]);
    assert_eq!(apply(&t, &[1, 0, -1]), vec![5, 0, -5]);
    assert_eq!(sums(&t, 3), (249, 345));
    assert_eq!(249, (-1i64).pow(3) + 5i64.pow(3) + 5i64.pow(3));
    assert_eq!(sums(&t, 2), (51, 51));
    let c = path_census(&t, 3);
    assert_eq!(c.len(), 27);
    let count = |w: i64| c.iter().filter(|(_, x)| *x == w).count();
    assert_eq!((count(27), count(12), count(-8)), (3, 18, 6));
    assert_eq!(count(27) + count(12) + count(-8), 27);
    // the negative paths are the six that go round the triangle
    for (xs, w) in &c {
        let distinct = xs[0] != xs[1] && xs[1] != xs[2] && xs[2] != xs[0];
        assert_eq!(*w < 0, distinct);
    }
    // in units of 1/27: 3 * 1 + 18 * 4/9 - 6 * 8/27 = 83/9, absolute 115/9
    assert_eq!((249 * 9 / 27, 345 * 9 / 27), (83, 115));
    assert_eq!(trace(&abs(&t)), 9);
}

#[test]
fn control_one_signed_census_has_no_gap() {
    // T = -|T| at odd m: every weight is negative, |Tr| = Tr |T| (no gap without mixed signs)
    let t: Vec<Vec<i64>> = vec![vec![-1, -2], vec![-2, -1]];
    let (s, a) = sums(&t, 3);
    assert_eq!(s, -a);
    // at length 2 a symmetric T has only square weights
    let (s, a) = sums(&triangle(), 2);
    assert_eq!(s, a);
}
