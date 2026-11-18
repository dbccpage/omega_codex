//! Checks for DER-11502 (`PhaseKernels.QuadraticCycle`, Rust module
//! `omega_codex_kernels::spine::information::phase_kernels::quadratic_cycle`).
//!
//! What is compared with what:
//! - the least `t` with `K_a^t` scalar, p = 3, 5, 7, 11, 13, every `a`, against `p`;
//! - controls with no scalar power: `a` a multiple of `p` (checked `t <= p + 1`) and `p = 2`;
//! - plane waves as eigenvectors with eigenvalue `z^e G(a)`, `4 a e + k^2 = 0 mod p`;
//! - every `lam` with small coefficients and `lam^p = 1` is a power of `z` (p = 3, 5, 7);
//! - `K K- = p`, `K^p = G(a)^p` (a scalar, not the identity); the linear term moves the
//!   repeated mode to `-2b`.

use omega_codex_kernels::spine::information::phase_kernels::quadratic_cycle::{
    eigenphase, eigenvalue, is_scalar, kpow, least_period, mode_order, roots_census,
};
use omega_codex_kernels::spine::information::phase_kernels::ring::{conj, cyclic_mul, eq_prime, md, monomial};

#[test]
fn period_is_p_for_every_a() {
    for &p in &[3usize, 5, 7, 11, 13] {
        for a in 1..p as i64 {
            assert_eq!(least_period(p, a, 2 * p), Some(p), "p={p} a={a}");
        }
    }
    // a multiple of p: K is the all-ones matrix J, J^t = p^(t-1) J, no power is scalar
    // (checked t <= p + 1; entries p^(t-1) overflow i64 beyond).
    for &p in &[3usize, 5, 7, 11, 13] {
        for &m in &[1i64, 2] {
            assert_eq!(least_period(p, m * p as i64, p + 1), None, "p={p} a={m}p");
        }
    }
    // p = 2, a = 1: z = -1, K = [[1,-1],[-1,1]], K^t = 2^(t-1) K, no power is scalar.
    assert_eq!(least_period(2, 1, 20), None);
}

#[test]
fn plane_waves_turn_by_minus_k2_over_4a() {
    for &p in &[3usize, 5, 7, 11, 13] {
        for a in 1..p as i64 {
            let l0 = eigenvalue(p, a, 0);
            for k in 0..p as i64 {
                let e = eigenphase(p, a, k);
                assert!(eq_prime(&eigenvalue(p, a, k), &cyclic_mul(&monomial(p, e), &l0)), "p={p} a={a} k={k}");
                // every nonzero mode returns with exact period p; mode 0 never moves
                assert_eq!(mode_order(p, e), if k == 0 { 1 } else { p });
            }
        }
    }
    // p = 7, a = 1, k = 1: 4 e + 1 = 0 mod 7 gives e = 5.
    assert_eq!(eigenphase(7, 1, 1), 5);
}

#[test]
fn shift_eigenvalues_are_powers_of_z() {
    for &p in &[3usize, 5, 7] {
        let roots = roots_census(p);
        assert_eq!(roots.len(), p, "p={p}");
        for r in &roots {
            assert!((0..p).any(|j| eq_prime(r, &monomial(p, j))));
        }
    }
}

#[test]
fn raw_kernel_returns_up_to_the_gauss_scalar() {
    // K K† = p I is scaled mass keeping, and K^p is the scalar G(a)^p, not I. The step that
    // keeps mass exactly is U = K / G(a); then U U† = I and U^p = I. So p is K's projective
    // period and U's period.
    for &p in &[3usize, 5, 7, 11] {
        for a in 1..p as i64 {
            let g = eigenvalue(p, a, 0);
            let mut pp = vec![0i64; p];
            pp[0] = p as i64;
            assert!(eq_prime(&cyclic_mul(&g, &conj(&g)), &pp), "G G* = p, p={p} a={a}");
            let kp = kpow(p, a, p);
            assert!(is_scalar(p, &kp));
            let mut gp = monomial(p, 0);
            for _ in 0..p {
                gp = cyclic_mul(&gp, &g);
            }
            assert!(eq_prime(&kp[0..p], &gp), "K^p = G^p I, p={p} a={a}");
        }
    }
    // p = 3, a = 1: G = 1 + 2z, G^2 = -3, K^3 = (-3 - 6z) I, which is not I.
    let g = eigenvalue(3, 1, 0);
    assert!(eq_prime(&g, &[1, 2, 0]));
    assert!(eq_prime(&cyclic_mul(&g, &g), &[-3, 0, 0]));
    let k3 = kpow(3, 1, 3);
    assert!(eq_prime(&k3[0..3], &[-3, -6, 0]) && !eq_prime(&k3[0..3], &[1, 0, 0]));
}

#[test]
fn linear_term_keeps_mode_minus_2b_in_step() {
    // c(d) = a d^2 + b d: the eigenvalue on e_k is eig(a, k + b). Mode k = -2b has the same
    // eigenvalue as mode 0 (d -> -d), so "every nonzero mode returns only at multiples of p"
    // needs b = 0, or momentum measured from -b.
    for &p in &[3usize, 5, 7, 11] {
        for a in 1..p as i64 {
            for b in 1..p as i64 {
                let k = md(-2 * b, p as i64) as i64;
                assert!(k != 0);
                assert!(eq_prime(&eigenvalue(p, a, k + b), &eigenvalue(p, a, b)), "p={p} a={a} b={b}");
            }
        }
    }
}
