//! Checks for DER-11507 (`PhaseKernels.CayleyStep`, Rust module
//! `omega_codex_kernels::spine::information::phase_kernels::cayley_step`).
//!
//! What is compared with what, all exact over `Z[i]`:
//! - `euler_defect`: `W* W = d^2 I + H^2` for every self-adjoint `H` with entries in a box and
//!   `d = 1..4`; `W` is unitary up to scale only when `H^2 = 0` (here only `H = 0`);
//! - `cayley_unitary`, `cayley_conserves`: on the same box, the Cayley numerator is unitary on
//!   both sides and keeps `H`; the step at `-tau` undoes it;
//! - `smatrix_unitary`, `smatrix_identity`: the S-matrix is unitary and `T - T* = 2 i T* T`;
//! - the fixture `GI2`: `H = (3/2) Z + 2 X`, Cayley at `tau = 4/5` gives `-i(3Z + 4X)/5`, flip
//!   weight 16/25, the spectral form at `s = 1/5` agrees, and the Euler step at the same `tau`
//!   has `U* U = 5 I`; the spectral form refuses `s = 1/3`;
//! - the `F9Model` numbers (`h = 1`, inverse `2 + i`) in `Z/3[i]`;
//! - controls: a non-self-adjoint `H` breaks the Cayley step's unitarity, and dropping the
//!   inverse (using `a` alone) is the Euler step, which is not unitary.

use omega_codex_kernels::spine::information::phase_kernels::cayley_step::{
    add, cayley, det, euler, h2, keeps, mul, projectors10, reverses, scalar, self_adjoint,
    self_adjoint_box, smatrix, smatrix_identity, smul, spectral10, star, sub, unitary, Gi, I,
    M2, MINUS_I,
};

#[test]
fn euler_defect_on_a_box() {
    let hs = self_adjoint_box(2);
    assert_eq!(hs.len(), 5 * 5 * 25);
    let mut unitary_up_to_scale = 0;
    for h in &hs {
        assert!(self_adjoint(h));
        let hh = mul(h, h);
        for d in 1..=4 {
            let w = euler(h, d);
            assert_eq!(mul(&star(&w), &w), add(&scalar(Gi::int(d * d)), &hh), "{h:?} d = {d}");
            if mul(&star(&w), &w) == scalar(Gi::int(d * d)) {
                unitary_up_to_scale += 1;
                assert_eq!(hh, scalar(Gi::int(0)));
            }
        }
    }
    // only H = 0 has H^2 = 0 among self-adjoint matrices
    assert_eq!(unitary_up_to_scale, 4);
}

#[test]
fn cayley_unitary_and_conserving_on_a_box() {
    for h in &self_adjoint_box(2) {
        for d in 1..=4 {
            let (u, den) = cayley(h, d);
            assert_ne!(den, Gi::int(0));
            assert!(unitary(&u, den), "{h:?} d = {d}");
            assert!(keeps(&u, den, h), "{h:?} d = {d}");
            assert!(reverses(h, d), "{h:?} d = {d}");
        }
    }
}

#[test]
fn smatrix_unitary_and_identity_on_a_box() {
    for k in &self_adjoint_box(2) {
        for d in 1..=3 {
            let (s, n) = smatrix(k, d);
            assert!(unitary(&s, n), "{k:?} d = {d}");
            assert!(smatrix_identity(k, d), "{k:?} d = {d}");
        }
    }
}

#[test]
fn the_fixture_h_three_halves_z_plus_two_x() {
    let h = h2();
    assert!(self_adjoint(&h));
    assert_eq!(mul(&h, &h), scalar(Gi::int(25)));
    // tau = 4/5: (tau/2) H = H2/5, so d = 5 with H2
    let (u, den) = cayley(&h, 5);
    assert!(unitary(&u, den));
    assert!(keeps(&u, den, &h));
    // U = u/den = -i H2 / 5: u * 5 = den * (-i H2)
    let v = smul(MINUS_I, &h);
    assert_eq!(smul(Gi::int(5), &u), smul(den, &v));
    assert_eq!(mul(&star(&v), &v), scalar(Gi::int(25)));
    assert_eq!(v[1][0].norm(), 16);
    assert_eq!(v[0][0].norm(), 9);
    // the Cayley equation of the Lean fixture: (5 I + i H2) V = 5 (5 I - i H2)
    let b = add(&scalar(Gi::int(5)), &smul(I, &h));
    let a = sub(&scalar(Gi::int(5)), &smul(I, &h));
    assert_eq!(mul(&b, &v), smul(Gi::int(5), &a));
    assert_eq!(mul(&mul(&star(&v), &h), &v), smul(Gi::int(25), &h));
    // spectral form at s = 1/5: (-i) P+ + i P- = U, ten times: 2 V
    assert_eq!(spectral10(1, 5), Some(smul(Gi::int(2), &v)));
    let (pp, pm) = projectors10();
    assert_eq!(mul(&pp, &pp), smul(Gi::int(10), &pp));
    assert_eq!(mul(&pm, &pm), smul(Gi::int(10), &pm));
    assert_eq!(mul(&pp, &pm), scalar(Gi::int(0)));
    // a non-quarter-turn time is refused: 2 l s = 5/3 is not whole
    assert_eq!(spectral10(1, 3), None);
    // Euler at the same tau: U = I - i tau H = I - 2 i H2 / 5, W = 5 U, W* W = 125 I
    let w = euler(&smul(Gi::int(2), &h), 5);
    assert_eq!(mul(&star(&w), &w), scalar(Gi::int(125)));
    assert_ne!(mul(&star(&w), &w), scalar(Gi::int(25)));
}

#[test]
fn f9_model_numbers() {
    // Z/3[i]: (1 + i)(2 + i) = 1 and (1 - i)(1 + i) = 2 (the Euler U* U at h = 1)
    let md3 = |g: Gi| Gi::new(g.re.rem_euclid(3), g.im.rem_euclid(3));
    assert_eq!(md3(Gi::new(1, 1).mul(Gi::new(2, 1))), Gi::int(1));
    assert_eq!(md3(Gi::new(1, -1).mul(Gi::new(1, 1))), Gi::int(2));
    // the Cayley step (2 + i)(1 - i) has norm 1 mod 3
    let u = md3(Gi::new(2, 1).mul(Gi::new(1, -1)));
    assert_eq!(md3(u.conj().mul(u)), Gi::int(1));
}

#[test]
fn controls() {
    // not self-adjoint: H = [[0, 1], [0, 0]], the Cayley numerator is not unitary
    let n: M2 = [[Gi::int(0), Gi::int(1)], [Gi::int(0), Gi::int(0)]];
    assert!(!self_adjoint(&n));
    let (u, den) = cayley(&n, 1);
    assert!(!unitary(&u, den));
    // the Euler numerator a alone, with no inverse, is not unitary up to |det b|
    let h = h2();
    let a = euler(&h, 5);
    assert!(!unitary(&a, Gi::int(5)));
    // det b vanishes for no self-adjoint H: d I + i H has eigenvalues d + i l, l real
    for h in &self_adjoint_box(2) {
        let b = add(&scalar(Gi::int(1)), &smul(I, h));
        assert_ne!(det(&b), Gi::int(0));
    }
}
