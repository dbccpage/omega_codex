//! Checks for DER-12400 (`BornObserver.DiagonalRetraction`, Rust module
//! `omega_codex_kernels::spine::information::diagonal_retraction`).
//!
//! What is compared with what:
//! - retraction, idempotence, additivity and the fixed-point set of `cexp` on every 2 x 2
//!   matrix with entries in `{-1,0,1} + i{-1,0,1}` (6561 matrices) and on sampled 3 x 3 ones;
//! - the bimodule law against explicit products `diag(a) rho diag(b)` formed with `mmul`;
//! - phase invariance under every diagonal unitary with entries in `{1, i, -1, -i}`;
//! - the phase sum, enumerated term by term over `mu4^n` and `mu2^n` (n = 1, 2, 3), against
//!   `|G|^n * cexp rho`;
//! - positivity on Gram matrices `A A*` against `sum_j |v_j|^2 Re rho_jj`;
//! - the two negative fixtures: `[[1,1],[1,1]]` and `I` share a population, and `H rho H`
//!   sends them to `(4,0)` and `(2,2)`.
//!
//! Finite checks are evidence for the cases run; the statements for every `n` are the Lean
//! module.

use omega_codex_kernels::spine::information::diagonal_retraction::*;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn small(&mut self, b: i64) -> i64 {
        (self.next() % (2 * b as u64 + 1)) as i64 - b
    }
    fn g(&mut self, b: i64) -> G {
        G::new(self.small(b), self.small(b))
    }
    fn mat(&mut self, n: usize, b: i64) -> Mat {
        (0..n).map(|_| (0..n).map(|_| self.g(b)).collect()).collect()
    }
    fn vec(&mut self, n: usize, b: i64) -> Vec<G> {
        (0..n).map(|_| self.g(b)).collect()
    }
}

fn all_2x2() -> Vec<Mat> {
    let vals: Vec<G> = (-1..=1).flat_map(|r| (-1..=1).map(move |i| G::new(r, i))).collect();
    let mut out = Vec::new();
    for a in &vals {
        for b in &vals {
            for c in &vals {
                for d in &vals {
                    out.push(vec![vec![*a, *b], vec![*c, *d]]);
                }
            }
        }
    }
    out
}

fn is_diagonal(m: &Mat) -> bool {
    (0..m.len()).all(|j| (0..m.len()).all(|k| j == k || m[j][k] == ZERO))
}

fn madd(a: &Mat, b: &Mat) -> Mat {
    a.iter().zip(b).map(|(r, s)| r.iter().zip(s).map(|(x, y)| x.add(*y)).collect()).collect()
}

fn samples(rng: &mut Rng) -> Vec<Mat> {
    let mut v = all_2x2();
    for n in [1usize, 3, 4] {
        for _ in 0..400 {
            v.push(rng.mat(n, 3));
        }
    }
    v
}

#[test]
fn retraction_and_fixed_points() {
    let mut rng = Rng(12400);
    let mut diag_count = 0;
    let ms = samples(&mut rng);
    for rho in &ms {
        let p = dephase(rho);
        assert_eq!(dephase(&incl(&p)), p);
        let e = cexp(rho);
        assert_eq!(cexp(&e), e);
        assert!(is_diagonal(&e));
        assert_eq!(dephase(&e), dephase(rho));
        // cexp rho = rho exactly when rho is diagonal
        assert_eq!(e == *rho, is_diagonal(rho));
        if is_diagonal(rho) {
            diag_count += 1;
        }
    }
    // 9^2 diagonal 2 x 2 matrices among the exhaustive set, plus the 400 of size 1
    assert!(diag_count >= 81 + 400);
}

#[test]
fn additive_and_hermitian() {
    let mut rng = Rng(7);
    for n in 1..=4 {
        for _ in 0..300 {
            let a = rng.mat(n, 4);
            let b = rng.mat(n, 4);
            assert_eq!(cexp(&madd(&a, &b)), madd(&cexp(&a), &cexp(&b)));
            let h = madd(&a, &adjoint(&a));
            assert_eq!(adjoint(&h), h);
            let e = cexp(&h);
            assert_eq!(adjoint(&e), e);
        }
    }
}

#[test]
fn bimodule_against_explicit_products() {
    let mut rng = Rng(99);
    for n in 1..=4 {
        for _ in 0..300 {
            let rho = rng.mat(n, 4);
            let a = rng.vec(n, 3);
            let b = rng.vec(n, 3);
            let lhs = cexp(&sandwich(&a, &b, &rho));
            let rhs = sandwich(&a, &b, &cexp(&rho));
            assert_eq!(lhs, rhs);
            // sandwich is the same as the full matrix product diag(a) rho diag(b)
            assert_eq!(sandwich(&a, &b, &rho), mmul(&mmul(&incl(&a), &rho), &incl(&b)));
        }
    }
}

#[test]
fn phase_invariance_under_every_mu4_unitary() {
    let mut rng = Rng(4);
    for n in 1..=3 {
        let gs = phase_vectors(&mu4(), n);
        assert_eq!(gs.len(), 4usize.pow(n as u32));
        for _ in 0..60 {
            let rho = rng.mat(n, 5);
            for g in &gs {
                assert!(g.iter().all(|t| t.norm() == 1));
                assert_eq!(cexp(&dconj(g, &rho)), cexp(&rho));
            }
        }
    }
    // a non-unit phase does change cexp: (1+i) has norm 2
    let rho = vec![vec![ONE, ONE], vec![ONE, ONE]];
    let g = vec![G::new(1, 1), ONE];
    assert_ne!(cexp(&dconj(&g, &rho)), cexp(&rho));
}

#[test]
fn phase_sum_is_count_times_cexp() {
    let mut rng = Rng(263);
    for list in [mu4(), mu2()] {
        for n in 1..=3 {
            for _ in 0..40 {
                let rho = rng.mat(n, 6);
                let (sum, count) = phase_sum(&list, &rho);
                assert_eq!(count, (list.len() as i64).pow(n as u32));
                let e = cexp(&rho);
                for j in 0..n {
                    for k in 0..n {
                        assert_eq!(sum[j][k], e[j][k].scale(count));
                    }
                }
            }
        }
    }
    // the empty list: zero terms, zero sum, so cexp cannot be read back
    let (sum, count) = phase_sum(&[], &vec![vec![ONE]]);
    assert_eq!(count, 0);
    assert_eq!(sum, vec![vec![ZERO]]);
    // a single phase is not a dephasing list: the cross term stays
    let rho = vec![vec![ONE, ONE], vec![ONE, ONE]];
    let (sum1, _) = phase_sum(&[ONE], &rho);
    assert_eq!(sum1, rho);
}

#[test]
fn positivity_on_gram_matrices() {
    let mut rng = Rng(5);
    for n in 1..=4 {
        for _ in 0..150 {
            let a = rng.mat(n, 3);
            let rho = mmul(&a, &adjoint(&a));
            let e = cexp(&rho);
            for j in 0..n {
                assert!(rho[j][j].re >= 0);
                assert_eq!(rho[j][j].im, 0);
            }
            for _ in 0..20 {
                let v = rng.vec(n, 4);
                assert!(quad_re(&rho, &v) >= 0);
                let expected: i64 = (0..n).map(|j| v[j].norm() * rho[j][j].re).sum();
                assert_eq!(quad_re(&e, &v), expected);
                assert!(expected >= 0);
            }
        }
    }
    // a matrix with a negative diagonal entry is caught by a unit vector
    let bad = vec![vec![G::new(1, 0), ZERO], vec![ZERO, G::new(-1, 0)]];
    assert_eq!(quad_re(&bad, &[ZERO, ONE]), -1);
}

#[test]
fn negative_fixtures() {
    let ones = vec![vec![ONE, ONE], vec![ONE, ONE]];
    let id = incl(&[ONE, ONE]);
    assert_eq!(dephase(&ones), dephase(&id));
    assert_ne!(ones, id);
    assert_eq!(dephase(&ad_h(&ones)), vec![G::new(4, 0), ZERO]);
    assert_eq!(dephase(&ad_h(&id)), vec![G::new(2, 0), G::new(2, 0)]);
    // over all 2 x 2 test matrices: count population classes where H rho H splits the class
    let mut split = 0;
    let all = all_2x2();
    for x in &all {
        for y in all.iter().step_by(37) {
            if dephase(x) == dephase(y) && dephase(&ad_h(x)) != dephase(&ad_h(y)) {
                split += 1;
            }
        }
    }
    assert!(split > 0);
}
