//! Two-coordinate transition-law examples from TFQM Stage 08.
use theory_of_finite_qm::linear_algebra::scalars::{qr, Field, Involution, Ring, Semiring};
use theory_of_finite_qm::linear_algebra::{q, GaussianRational as G};
use theory_of_finite_qm::qm::finite_wigner::{
    born_transition, inner, same_ray, transition_probability, vnorm, FiniteWignerError,
};

type State = [G; 2];

fn probability(
    x: &State,
    y: &State,
) -> Result<theory_of_finite_qm::linear_algebra::Q, FiniteWignerError> {
    transition_probability(x, y)
}

fn ray_key(v: &State) -> Result<State, theory_of_finite_qm::linear_algebra::scalars::ScalarError> {
    let anchor = if v[0] == z(0, 0) { &v[1] } else { &v[0] };
    Ok(scale(&anchor.try_inv()?, v))
}

fn z(a: i64, b: i64) -> G {
    G::from_integers(a, b)
}

fn transform(v: &State) -> State {
    if v[0].norm_sq() == v[1].norm_sq() {
        v.each_ref().map(|x| x.try_conj().unwrap())
    } else {
        v.clone()
    }
}

fn scale(c: &G, v: &State) -> State {
    v.each_ref().map(|x| c.try_mul(x).unwrap())
}

fn stretch(c: &G, v: &State) -> State {
    [v[0].clone(), c.try_mul(&v[1]).unwrap()]
}

fn swapped(v: &State) -> State {
    [v[1].clone(), v[0].clone()]
}

#[test]
fn transition_witnesses_projectors_and_five_mutations() {
    let e0 = [z(1, 0), z(0, 0)];
    let real = [z(1, 0), z(1, 0)];
    let a = [z(1, 0), z(0, 1)];
    let b = [z(1, 0), z(0, 2)];
    let ta = transform(&a);
    let tb = transform(&b);
    let two = z(2, 0);
    assert_eq!((vnorm(&a).unwrap(), vnorm(&b).unwrap()), (q(2), q(5)));
    assert_eq!(inner(&a, &b).unwrap(), z(3, 0));
    assert_eq!(inner(&ta, &tb).unwrap(), z(-1, 0));
    let stretched_e0 = stretch(&two, &e0);
    let stretched_real = stretch(&two, &real);
    for (u, v, n, d) in [
        (&a, &b, 9, 10),
        (&ta, &tb, 1, 10),
        (&e0, &real, 1, 2),
        (&stretched_e0, &stretched_real, 1, 5),
        (&a, &a, 1, 1),
        (&a, &ta, 0, 1),
    ] {
        let expected = qr(n, d).unwrap();
        assert_eq!(probability(u, v).unwrap(), expected);
        assert_eq!(born_transition(u, v).unwrap(), expected);
    }

    // Each alteration disagrees with a value observed through the native API.
    assert_ne!(
        inner(&a, &b).unwrap().norm_sq(),
        probability(&a, &b).unwrap()
    );
    let unconjugated = a[0]
        .try_mul(&a[0])
        .unwrap()
        .try_add(&a[1].try_mul(&a[1]).unwrap())
        .unwrap();
    assert_ne!(unconjugated.norm_sq() / vnorm(&a).unwrap().pow(2), q(1));
    assert_ne!(b.each_ref().map(|x| x.try_conj().unwrap()), tb);
    assert_ne!(a, ta);
    assert_ne!(stretch(&two, &stretched_real), real);
}

#[test]
fn phase_conditional_conjugation_preserves_the_sampled_orthogonality_relation() {
    let scalars: Vec<_> = (-1..=1)
        .flat_map(|a| (-1..=1).map(move |b| z(a, b)))
        .collect();
    let vectors: Vec<State> = scalars
        .iter()
        .flat_map(|x| scalars.iter().map(move |y| [x.clone(), y.clone()]))
        .filter(|v| v != &[z(0, 0), z(0, 0)])
        .collect();
    let images: Vec<_> = vectors.iter().map(transform).collect();
    let two = z(2, 0);
    let half = two.try_inv().unwrap();
    let probes = [[z(1, 0), z(0, 0)], [z(0, 0), z(1, 0)], [z(1, 0), z(1, 0)]];
    let mut orthogonal = 0;
    for (x, tx) in vectors.iter().zip(&images) {
        assert_eq!(&transform(tx), x);
        assert_eq!(vnorm(tx).unwrap(), vnorm(x).unwrap());
        assert_eq!(stretch(&half, &stretch(&two, x)), *x);
        assert_eq!(transform(&swapped(x)), swapped(tx));
        let partner = [
            x[1].try_conj().unwrap().try_neg().unwrap(),
            x[0].try_conj().unwrap(),
        ];
        assert_eq!(inner(x, &partner).unwrap(), z(0, 0));
        for e in &probes {
            assert_eq!(probability(e, tx).unwrap(), probability(e, x).unwrap());
        }
        for c in scalars.iter().filter(|c| c != &&z(0, 0)) {
            let representative = transform(&scale(c, x));
            assert_eq!(ray_key(&representative).unwrap(), ray_key(tx).unwrap());
            assert!(same_ray(&representative, tx).unwrap());
        }
        for (y, ty) in vectors.iter().zip(&images) {
            let source = inner(x, y).unwrap() == z(0, 0);
            assert_eq!(source, inner(tx, ty).unwrap() == z(0, 0));
            orthogonal += usize::from(source);
        }
    }
    assert_eq!(
        (vectors.len(), vectors.len().pow(2), orthogonal),
        (80, 6400, 512)
    );
}

#[test]
fn gaussian_polynomial_coefficients_and_input_boundaries() {
    // Degree at most two in each of a,b,c,d. Three distinct values per
    // variable determine each polynomial, including its real and imaginary parts.
    for a in -1..=1 {
        for b in -1..=1 {
            let x = z(a, b);
            assert_eq!(
                z(1, 0).try_add(&x).unwrap().norm_sq(),
                q(1 + 2 * a + a * a + b * b)
            );
            assert_eq!(
                z(1, 0)
                    .try_sub(&z(0, 1).try_mul(&x).unwrap())
                    .unwrap()
                    .norm_sq(),
                q(1 + 2 * b + a * a + b * b)
            );
            for c in -1..=1 {
                for d in -1..=1 {
                    let y = z(c, d);
                    assert_eq!(x.try_mul(&y).unwrap().norm_sq(), x.norm_sq() * y.norm_sq());
                    let partner = [
                        y.try_conj().unwrap().try_neg().unwrap(),
                        x.try_conj().unwrap(),
                    ];
                    assert_eq!(inner(&[x.clone(), y.clone()], &partner).unwrap(), z(0, 0));
                    let residual = z(a, 0)
                        .try_sub(&y)
                        .unwrap()
                        .try_add(&y.try_conj().unwrap())
                        .unwrap()
                        .try_sub(&z(b, 0))
                        .unwrap();
                    assert_eq!(residual, z(a - b, -2 * d));
                }
            }
        }
    }
    let zeros = [z(0, 0), z(0, 0)];
    let e0 = [z(1, 0), z(0, 0)];
    assert!(zeros[0].try_inv().is_err());
    assert!(ray_key(&zeros).is_err());
    assert!(probability(&zeros, &e0).is_err());
    assert!(probability(&e0, &zeros).is_err());
    // This record requires exactly two coordinates. The native Wigner library
    // also supports other finite dimensions.
    for coordinates in [vec![z(1, 0)], vec![z(1, 0), z(0, 0), z(0, 0)]] {
        assert!(State::try_from(coordinates).is_err());
    }
}
