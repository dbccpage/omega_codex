//! Stage 08 square and sector-law examples using the TFQM quadratic-form implementation.
use theory_of_finite_qm::linear_algebra::{q, scalars::qr};
use theory_of_finite_qm::qm::inner_product_uniqueness::{
    diag12, disjoint_support, is_symmetric, orbits, permute, quadratic_form,
    sector_additivity_defect, unif12, Matrix,
};

#[test]
fn square_and_cubic_gaps_on_the_source_grid() {
    for a in 0i32..=12 {
        for b in 0i32..=12 {
            let mass = a * a + b * b;
            let gap = 2 * a * b;
            assert_eq!((a + b).pow(2), mass + gap);
            assert_eq!((a + b).pow(3), a.pow(3) + b.pow(3) + 3 * a * b * (a + b));
            let disjoint = [a, 0]
                .into_iter()
                .zip([0, b])
                .map(|(x, y)| (x + y).pow(2))
                .sum::<i32>();
            assert_eq!(disjoint, mass);
            assert_eq!(gap > 0, a > 0 && b > 0);
            assert_eq!((a + b).pow(2) == mass, a == 0 || b == 0);
        }
    }
    let (a, b) = (3i32, 5i32);
    assert_eq!(
        (
            (a + b).pow(2),
            2 * a * b,
            a * a + b * b,
            (a + b).pow(3),
            a.pow(3),
            b.pow(3)
        ),
        (64, 30, 34, 512, 27, 125)
    );
}

#[test]
fn skew_off_diagonal_cancellation_and_changed_sign_controls() {
    let matrix = vec![vec![q(1), q(1)], vec![q(-1), q(1)]];
    assert!(!is_symmetric(&matrix).unwrap());
    assert_ne!(matrix[0][1], q(0));
    assert_ne!(matrix[1][0], q(0));
    assert_eq!(&matrix[0][1] + &matrix[1][0], q(0));
    let value = |m: &Matrix, a, b| quadratic_form(m, &vec![q(a), q(b)]).unwrap();
    for a in -8..=8 {
        for b in -8..=8 {
            let r = value(&matrix, a, b);
            assert_eq!(r, q(a * a + a * b - b * a + b * b));
            assert_eq!(r, q(a * a + b * b));
            assert_eq!(r, value(&matrix, a, 0) + value(&matrix, 0, b));
        }
    }
    let changed = vec![vec![q(1), q(1)], vec![q(1), q(1)]];
    assert_ne!(
        value(&changed, 1, 1),
        value(&changed, 1, 0) + value(&changed, 0, 1)
    );
    assert_ne!(value(&changed, 1, 1), q(2));
    let identity = vec![vec![q(1), q(0)], vec![q(0), q(1)]];
    assert_eq!(value(&identity, 2, -3), q(13));
}

#[test]
fn sector_symmetry_orbits_and_three_countermodels() {
    let e0 = vec![q(1), q(0)];
    let e1 = vec![q(0), q(1)];
    assert!(disjoint_support(&e0, &e1).unwrap());
    // The defect is linear in the three independent matrix entries.
    for [a, b, c] in [[1, 0, 0], [0, 1, 0], [0, 0, 1]] {
        let matrix = vec![vec![q(a), q(b)], vec![q(b), q(c)]];
        assert_eq!(
            sector_additivity_defect(&matrix, &e0, &e1).unwrap(),
            q(2 * b)
        );
    }
    let diagonal = |d: [i64; 3]| -> Matrix {
        (0..3)
            .map(|i| (0..3).map(|j| q(if i == j { d[i] } else { 0 })).collect())
            .collect()
    };
    let cycle = vec![1, 2, 0];
    assert_eq!(
        orbits(std::slice::from_ref(&cycle), 3).unwrap(),
        vec![vec![0, 1, 2]]
    );
    for [a, b, c] in [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1]] {
        let m = diagonal([a, b, c]);
        let coefficients = [0, 1, 2].map(|k| {
            let x: Vec<_> = (0..3).map(|i| q(i64::from(i == k))).collect();
            quadratic_form(&m, &permute(&cycle, &x).unwrap()).unwrap()
                - quadratic_form(&m, &x).unwrap()
        });
        assert_eq!(coefficients, [q(b - a), q(c - b), q(a - c)]);
        assert_eq!(coefficients == [q(0), q(0), q(0)], a == b && b == c);
    }
    let d2 = diag12();
    assert_eq!(orbits(&[], 2).unwrap(), vec![vec![0], vec![1]]);
    assert_eq!((d2[0][0].clone(), d2[1][1].clone()), (q(1), q(2)));
    assert_ne!(
        quadratic_form(&d2, &e0).unwrap(),
        quadratic_form(&d2, &e1).unwrap()
    );
    for (u, v) in [(&e0, &e1), (&vec![q(2), q(0)], &vec![q(0), q(-3)])] {
        assert_eq!(sector_additivity_defect(&d2, u, v).unwrap(), q(0));
    }
    let d3 = diagonal([1, 1, 2]);
    let swap = vec![1, 0, 2];
    assert_eq!(
        orbits(std::slice::from_ref(&swap), 3).unwrap(),
        vec![vec![0, 1], vec![2]]
    );
    assert_eq!(d3[0][0], d3[1][1]);
    assert_ne!(d3[0][0], d3[2][2]);
    let x = vec![qr(3, 2).unwrap(), qr(-5, 7).unwrap(), qr(4, 3).unwrap()];
    assert_eq!(
        quadratic_form(&d3, &x).unwrap(),
        quadratic_form(&d3, &permute(&swap, &x).unwrap()).unwrap()
    );
    assert_eq!(
        sector_additivity_defect(&d3, &vec![q(1), q(0), q(0)], &vec![q(0), q(2), q(-1)]).unwrap(),
        q(0)
    );
    let u = unif12();
    for (a, b) in [(1, 0), (0, 1), (1, 1), (3, -2)] {
        assert_eq!(
            quadratic_form(&u, &vec![q(a), q(b)]).unwrap(),
            quadratic_form(&u, &vec![q(b), q(a)]).unwrap()
        );
    }
    assert_eq!(quadratic_form(&u, &vec![q(1), q(1)]).unwrap(), q(6));
    assert_eq!(
        (
            quadratic_form(&u, &e0).unwrap(),
            quadratic_form(&u, &e1).unwrap()
        ),
        (q(2), q(2))
    );
    assert_eq!(sector_additivity_defect(&u, &e0, &e1).unwrap(), q(2));
}
