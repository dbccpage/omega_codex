//! Checks for DER-11020 (`WitnessedDifference.HarmonicResidualL1`, Rust module
//! `omega_codex_kernels::spine::information::harmonic_residual_l1`). Discharges OWE-3464.
//!
//! What is compared with what, for every scale `c` in `-3..=3`:
//! - on the 3-cycle with claim `(3c, 0, 0)`: the least cost found by search over a box of
//!   potentials against `3|c|` and against the cost of the balanced residual `(c, c, c)`
//!   (Lean `tri_lower_bound`, `tri_harmonic_is_l1_minimal`);
//! - on two triangles with claim `4c` on the shared edge: the least cost found by search
//!   against `4|c|`, and the cost of the balanced residual `(2c, c, c, c, c)` against `6|c|`
//!   (Lean `two_lower_bound`, `two_attained`, `two_harmonic_not_l1_minimal`);
//! - on both graphs: the set of balanced residuals reachable in the box against the single
//!   residual named in Lean (`tri_balanced_unique`, `two_balanced_unique`).
//!
//! The search covers potentials with entries in `-13..=13`; the Lean module carries every
//! integer potential.

use omega_codex_kernels::spine::information::harmonic_residual_l1::{
    balanced, balanced_residuals_in_box, cost, least_cost_in_box, residual, triangle, two_triangles,
};

const BOUND: i64 = 13;

#[test]
fn triangle_balanced_residual_reaches_the_least_cost() {
    let g = triangle();
    for c in -3i64..=3 {
        let claim = [3 * c, 0, 0];
        let harmonic = residual(&g, &claim, &[0, 2 * c, c]).unwrap();
        assert_eq!(harmonic, vec![c, c, c]);
        assert!(balanced(&g, &harmonic).unwrap());
        let (least, _) = least_cost_in_box(&g, &claim, BOUND).unwrap();
        assert_eq!(least, 3 * c.unsigned_abs());
        assert_eq!(cost(&harmonic), least);
    }
}

#[test]
fn two_triangles_balanced_residual_misses_the_least_cost() {
    let g = two_triangles();
    for c in -3i64..=3 {
        let claim = [4 * c, 0, 0, 0, 0];
        let harmonic = residual(&g, &claim, &[0, 2 * c, c, c]).unwrap();
        assert_eq!(harmonic, vec![2 * c, c, c, c, c]);
        assert!(balanced(&g, &harmonic).unwrap());
        assert_eq!(cost(&harmonic), 6 * c.unsigned_abs());
        let (least, _) = least_cost_in_box(&g, &claim, BOUND).unwrap();
        assert_eq!(least, 4 * c.unsigned_abs());
        assert_eq!(cost(&residual(&g, &claim, &[0, 0, 0, 0]).unwrap()), least);
        if c != 0 {
            assert!(cost(&harmonic) > least);
        }
    }
}

#[test]
fn the_balanced_residual_is_the_only_one_in_the_box() {
    for c in -3i64..=3 {
        let found = balanced_residuals_in_box(&triangle(), &[3 * c, 0, 0], BOUND).unwrap();
        assert_eq!(found, vec![vec![c, c, c]]);
        let found = balanced_residuals_in_box(&two_triangles(), &[4 * c, 0, 0, 0, 0], BOUND).unwrap();
        assert_eq!(found, vec![vec![2 * c, c, c, c, c]]);
    }
}

#[test]
fn legacy_fixture_values() {
    // The values of the legacy row: claim 3 on the 3-cycle, claim 4 on the shared edge.
    assert_eq!(cost(&[1, 1, 1]), 3);
    assert_eq!(least_cost_in_box(&triangle(), &[3, 0, 0], BOUND).unwrap().0, 3);
    assert_eq!(cost(&[2, 1, 1, 1, 1]), 6);
    assert_eq!(least_cost_in_box(&two_triangles(), &[4, 0, 0, 0, 0], BOUND).unwrap().0, 4);
}

#[test]
fn a_shifted_potential_changes_nothing_and_bad_lengths_are_refused() {
    let g = two_triangles();
    let claim = [4, 0, 0, 0, 0];
    let a = residual(&g, &claim, &[0, 2, 1, 1]).unwrap();
    let b = residual(&g, &claim, &[5, 7, 6, 6]).unwrap();
    assert_eq!(a, b);
    assert!(residual(&g, &claim, &[0, 0, 0]).is_err());
    assert!(residual(&g, &[4, 0, 0], &[0, 0, 0, 0]).is_err());
    assert!(balanced(&g, &[1, 1, 1]).is_err());
    // A residual that is not balanced is reported as such.
    assert!(!balanced(&g, &claim).unwrap());
}
