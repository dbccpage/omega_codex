//! Checks for DER-11504 (`PhaseKernels.HbarTurnQuantum`, Rust module
//! `omega_codex_kernels::spine::information::phase_kernels::hbar_turn_quantum`).
//!
//! What is compared with what:
//! - exact mass keeping in `Z[zeta_M]` (reduction modulo `Phi_M`) against the arithmetic test
//!   `Orth`, every well-defined `(N, M, A)` with N <= 8, M <= 24;
//! - the reduced denominator `M / gcd(A, M)` of every keeper against `D(N)` (N odd: N; N even:
//!   2N), and the least `M` against `D(N)`;
//! - relabelling `(M, A) -> (k M, k A)` keeps every readout;
//! - control: at N = 5, `A = 1` and `A = 2` both keep mass with denominator 5 and give
//!   different readouts, so the coefficient phase is not forced.

use omega_codex_kernels::spine::information::phase_kernels::hbar_turn_quantum::{
    least_units, mass_keeping, orth, readout, well_defined,
};
use omega_codex_kernels::spine::information::phase_kernels::ring::{cyclotomic, gcd};

#[test]
fn cyclotomic_sanity() {
    assert_eq!(cyclotomic(4), vec![1, 0, 1]);
    assert_eq!(cyclotomic(8), vec![1, 0, 0, 0, 1]);
    assert_eq!(cyclotomic(6), vec![1, -1, 1]);
}

#[test]
fn census_forces_least_units_per_turn() {
    let mut least_row = Vec::new();
    for n in 1..=8u64 {
        let mut least: Option<u64> = None;
        for m in 1..=24u64 {
            let phi = cyclotomic(m as usize);
            for a in 0..m {
                if !well_defined(n, m, a) {
                    continue;
                }
                let mk = mass_keeping(n, m, a, &phi);
                assert_eq!(mk, orth(n, m, a), "n={n} m={m} a={a}");
                if mk {
                    assert_eq!(m / gcd(a, m), least_units(n), "n={n} m={m} a={a}");
                    assert_eq!(m % least_units(n), 0);
                    if least.is_none() {
                        least = Some(m);
                    }
                }
            }
        }
        assert_eq!(least, Some(least_units(n)));
        least_row.push(least.unwrap());
    }
    assert_eq!(least_row, vec![1, 4, 3, 8, 5, 12, 7, 16]);
}

#[test]
fn n4_with_4_units_fails_but_8_works() {
    let phi4 = cyclotomic(4);
    for a in 0..4 {
        assert!(!(well_defined(4, 4, a) && mass_keeping(4, 4, a, &phi4)));
    }
    assert!(well_defined(4, 8, 1) && mass_keeping(4, 8, 1, &cyclotomic(8)));
}

#[test]
fn relabelling_keeps_every_readout() {
    for n in 1..=8u64 {
        let d0 = least_units(n);
        for k in 1..=3u64 {
            let (m, a) = (k * d0, k);
            assert!(well_defined(n, m, a) && orth(n, m, a));
            if m <= 24 {
                assert!(mass_keeping(n, m, a, &cyclotomic(m as usize)));
            }
            for d in 0..n {
                assert_eq!(readout(m, a, d), readout(d0, 1, d));
            }
        }
    }
    // N = 3, step 2: 4/3 of a turn reads (1, 3) whether M = 3 or M = 9.
    assert_eq!(readout(3, 1, 2), (1, 3));
    assert_eq!(readout(9, 3, 2), (1, 3));
}

#[test]
fn denominator_does_not_fix_the_coefficient_phase() {
    for a in [1u64, 2] {
        assert!(well_defined(5, 5, a) && orth(5, 5, a));
        assert!(mass_keeping(5, 5, a, &cyclotomic(5)));
        assert_eq!(5 / gcd(a, 5), 5);
    }
    assert_eq!(readout(5, 1, 1), (1, 5));
    assert_eq!(readout(5, 2, 1), (2, 5));
    assert_ne!(readout(5, 1, 1), readout(5, 2, 1));
    // With A = 2 the one-displacement phases are 0, 2/5 and 3/5: the least positive phase in
    // this single-step kernel is 2/5, not 1/5.
    assert_eq!((0..5).map(|d| 2 * d * d % 5).collect::<Vec<_>>(), vec![0, 2, 3, 3, 2]);
}
