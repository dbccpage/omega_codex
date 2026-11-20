//! Checks for DER-11506 (`PhaseKernels.SiteCost`, Rust module
//! `omega_codex_kernels::spine::information::phase_kernels::site_cost`).
//!
//! What is compared with what:
//! - the potential `v` never changes a row pairing (all `v` at p = 3 and 5, exact counts);
//! - the Lean criterion (`alpha` constant mod p, drift `beta(y) - 2 alpha(y) y` a bijection)
//!   against the kernel itself: all 729 `(alpha, beta)` pairs at p = 3, with two choices of
//!   `gamma` and `v`; at p = 5 every `alpha` with five `beta`, and every `beta` with each
//!   constant `alpha`;
//! - censuses: row-indexed `alpha` keeps mass only when constant and nonzero (p - 1 of p^p,
//!   p = 3, 5, 7); with `alpha` constant, `p!` drifts keep mass (p = 3, 5); the
//!   destination-indexed `alpha` gives p - 1 too (p = 3, 5, 7; OWE-9503, no Lean);
//! - the two ends: constant `alpha, beta` is shift invariant (DER-11500), `alpha = 0,
//!   beta(y) = y` keeps mass and is not shift invariant;
//! - the Lean fixtures at p = 3 and the controls: a one-site bump in `alpha`, a drift that is
//!   not a bijection.

use omega_codex_kernels::spine::information::phase_kernels::place_cost_p5::keeps_mass;
use omega_codex_kernels::spine::information::phase_kernels::ring::is_zero_prime;
use omega_codex_kernels::spine::information::phase_kernels::site_cost::{
    column_census, drift_census, functions, pair_counts, predicted, row_census, shift_invariant,
    site_table,
};

fn factorial(n: usize) -> usize {
    (1..=n).product()
}

#[test]
fn potential_never_changes_a_pairing() {
    for p in [3usize, 5] {
        let al = vec![1i64; p];
        let be: Vec<i64> = (0..p as i64).map(|y| y * y).collect();
        let ga: Vec<i64> = (0..p as i64).map(|y| 3 * y + 1).collect();
        let z = vec![0i64; p];
        let base = site_table(p, &al, &be, &ga, &z);
        let mut n = 0;
        for v in functions(p) {
            let e = site_table(p, &al, &be, &ga, &v);
            for y in 0..p {
                for y2 in 0..p {
                    assert_eq!(pair_counts(&e, p, y, y2), pair_counts(&base, p, y, y2));
                }
            }
            n += 1;
        }
        assert_eq!(n, p.pow(p as u32));
    }
}

#[test]
fn criterion_matches_every_table_at_p3() {
    let p = 3;
    let fs = functions(p);
    let gammas = [vec![0i64; 3], vec![2, 0, 1]];
    let vs = [vec![0i64; 3], vec![1, 1, 2]];
    let mut keep = 0;
    for al in &fs {
        for be in &fs {
            let want = predicted(p, al, be);
            for ga in &gammas {
                for v in &vs {
                    assert_eq!(keeps_mass(&site_table(p, al, be, ga, v), p), want, "{al:?} {be:?}");
                }
            }
            keep += want as usize;
        }
    }
    assert_eq!(fs.len(), 27);
    // three constant alphas, each with 3! drifts
    assert_eq!(keep, 3 * factorial(3));
}

#[test]
fn criterion_matches_at_p5() {
    let p = 5;
    let fs = functions(p);
    let z = vec![0i64; p];
    let betas: Vec<Vec<i64>> = vec![
        vec![0; 5],
        vec![1; 5],
        (0..5).collect(),
        (0..5).map(|y| 2 * y).collect(),
        (0..5).map(|y| y * y).collect(),
    ];
    for al in &fs {
        for be in &betas {
            assert_eq!(keeps_mass(&site_table(p, al, be, &z, &z), p), predicted(p, al, be));
        }
    }
    for a in 0..5i64 {
        let al = vec![a; p];
        for be in &fs {
            assert_eq!(keeps_mass(&site_table(p, &al, be, &z, &z), p), predicted(p, &al, be));
        }
    }
}

#[test]
fn row_coefficient_must_be_uniform() {
    for (p, want) in [(3usize, 2usize), (5, 4), (7, 6)] {
        assert_eq!(row_census(p), want, "p = {p}");
    }
}

#[test]
fn drifts_that_keep_mass_are_permutations() {
    for p in [3usize, 5] {
        for a in 0..p as i64 {
            assert_eq!(drift_census(p, a), factorial(p), "p = {p}, alpha = {a}");
        }
    }
}

#[test]
fn destination_coefficient_census() {
    for (p, want) in [(3usize, 2usize), (5, 4), (7, 6)] {
        assert_eq!(column_census(p), want, "p = {p}");
    }
}

#[test]
fn the_two_ends_of_the_family() {
    for p in [3usize, 5, 7] {
        let n = p as i64;
        let z = vec![0i64; p];
        // constant alpha != 0 and beta: shift invariant and mass keeping (DER-11500)
        for a in 1..n {
            for b in 0..n {
                let e = site_table(p, &vec![a; p], &vec![b; p], &z, &z);
                assert!(shift_invariant(&e, p));
                assert!(keeps_mass(&e, p));
            }
        }
        // alpha = 0, beta(y) = y: K(y, x) = z^(y (x - y)), mass keeping, not shift invariant
        let id: Vec<i64> = (0..n).collect();
        let e = site_table(p, &z, &id, &z, &z);
        assert!(keeps_mass(&e, p));
        assert!(!shift_invariant(&e, p));
        assert!(predicted(p, &z, &id));
    }
}

#[test]
fn lean_fixtures_and_controls() {
    let p = 3;
    let z = vec![0i64; p];
    // alpha bumped at site 0 (alphaBump in the Lean fixture): rows 0 and 1 do not pair to zero
    let bump = vec![1i64, 2, 2];
    let e = site_table(p, &bump, &z, &z, &z);
    assert!(!is_zero_prime(&pair_counts(&e, p, 0, 1)));
    assert!(!keeps_mass(&e, p));
    assert!(!predicted(p, &bump, &z));
    // a potential at site 2: rows 0 and 1 still pair to zero
    let e = site_table(p, &[1, 1, 1], &z, &z, &[0, 0, 1]);
    assert!(is_zero_prime(&pair_counts(&e, p, 0, 1)));
    assert!(keeps_mass(&e, p));
    // drift beta(y) = 2 alpha y is constant: every row is the same up to a phase
    for p in [3usize, 5, 7] {
        let al = vec![1i64; p];
        let be: Vec<i64> = (0..p as i64).map(|y| 2 * y).collect();
        let z = vec![0i64; p];
        let e = site_table(p, &al, &be, &z, &z);
        assert!(!keeps_mass(&e, p));
        let h = pair_counts(&e, p, 0, 1);
        assert_eq!(h.iter().filter(|&&c| c == p as i64).count(), 1);
    }
}
