//! Fixtures from code/python/tests/conftest.py.
use omega_codex_kernels::wdp::cochains::FiniteComplex;

pub fn triangle() -> FiniteComplex {
    FiniteComplex::new(vec![0, 1, 2], vec![(0, 1), (1, 2), (0, 2)]).with_faces(vec![(0, 1, 2)])
}

pub fn tetrahedron() -> FiniteComplex {
    FiniteComplex::new(
        vec![0, 1, 2, 3],
        vec![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
    )
    .with_faces(vec![(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)])
    .with_tetrahedra(vec![(0, 1, 2, 3)])
}

pub fn square() -> FiniteComplex {
    FiniteComplex::new(vec![0, 1, 2, 3], vec![(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)])
        .with_faces(vec![(0, 1, 2), (0, 2, 3)])
}
