//! Four matrices whose first cohomology rank is known by hand. AuthorityEffect: None.
use l::Lambda;
use nalgebra::{Complex, DMatrix};

fn rho(edges: &[(usize, usize)]) -> DMatrix<Complex<f64>> {
    let mut m = DMatrix::from_element(28, 28, Complex::new(0.0, 0.0));
    for i in 0..28 {
        m[(i, i)] = Complex::new(1.0 / 28.0, 0.0);
    }
    for &(i, j) in edges {
        m[(i, j)] = Complex::new(0.0078125, 0.0);
        m[(j, i)] = m[(i, j)];
    }
    m
}

fn ring(start: usize, len: usize) -> Vec<(usize, usize)> {
    (0..len).map(|i| (start + i, start + (i + 1) % len)).collect()
}

fn check(edges: &[(usize, usize)], rank: usize) {
    let l = Lambda::new(rho(edges));
    assert_eq!(l.h1_rank(), rank);
    assert_eq!(l.obstruction().is_some(), rank > 0);
}

#[test]
fn no_coherence_gives_zero() {
    check(&[], 0);
}

#[test]
fn equal_coherences_give_zero() {
    let all: Vec<_> = (0..28).flat_map(|i| (i + 1..28).map(move |j| (i, j))).collect();
    check(&all, 0);
}

#[test]
fn one_ring_gives_one() {
    check(&ring(0, 28), 1);
    assert_eq!(Lambda::new(rho(&ring(0, 28))).apply_generator(0, 0.0).h1_rank(), 1);
}

#[test]
fn two_rings_give_two() {
    let mut e = ring(0, 14);
    e.extend(ring(14, 14));
    check(&e, 2);
}
