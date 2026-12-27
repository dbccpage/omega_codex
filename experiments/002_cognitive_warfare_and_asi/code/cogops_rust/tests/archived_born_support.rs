use inquiry_boundary::archived_born_support::{
    archived_born_gluing, BornGluing, BornSupportError, WeightedVector, ARCHIVED_ENDPOINTS,
    ARCHIVED_VECTORS,
};
use num_rational::BigRational;
use std::{array, collections::HashSet};

fn integer(value: i32) -> BigRational {
    BigRational::from_integer(value.into())
}

fn state(weight: i32, real: [i32; 4], imaginary: [i32; 4]) -> WeightedVector {
    WeightedVector {
        weight: integer(weight),
        real: real.map(integer),
        imaginary: imaginary.map(integer),
    }
}

fn check_witness(gluing: &BornGluing) {
    assert_eq!(gluing.optimum.defect.mutual_rays.len(), 4);
    assert_eq!(gluing.optimum.defect.mismatched_rays.len(), 1);
    assert_eq!(gluing.optimum.choices.len(), 9);
    for (context, &ray) in gluing.optimum.choices.iter().enumerate() {
        let (left, right) = ARCHIVED_ENDPOINTS[ray];
        assert!(left == context || right == context);
        assert!(gluing.allowed_rays[ray]);
    }
}

fn triple_normal(rows: [[i32; 4]; 3]) -> [i32; 4] {
    array::from_fn(|removed| {
        let mut columns = (0..4).filter(|&i| i != removed);
        let (x, y, z) = (
            columns.next().unwrap(),
            columns.next().unwrap(),
            columns.next().unwrap(),
        );
        let [a, b, c] = rows;
        let minor = a[x] * (b[y] * c[z] - b[z] * c[y])
            + a[y] * (b[z] * c[x] - b[x] * c[z])
            + a[z] * (b[x] * c[y] - b[y] * c[x]);
        if removed % 2 == 0 {
            minor
        } else {
            -minor
        }
    })
}

#[test]
fn every_ray_spanned_hyperplane_leaves_an_attaining_matching() {
    let mut patterns = HashSet::new();
    for a in 0..18 {
        for b in a + 1..18 {
            for c in b + 1..18 {
                let rows = [
                    ARCHIVED_VECTORS[a],
                    ARCHIVED_VECTORS[b],
                    ARCHIVED_VECTORS[c],
                ];
                let normal = triple_normal(rows);
                if normal == [0; 4] {
                    continue;
                }
                let expected = ARCHIVED_VECTORS.map(|ray| {
                    ray.iter()
                        .zip(normal)
                        .map(|(left, right)| left * right)
                        .sum::<i32>()
                        != 0
                });
                assert!(!expected[a] && !expected[b] && !expected[c]);
                if patterns.insert(expected) {
                    let result = archived_born_gluing(&[state(1, normal, [0; 4])]).unwrap();
                    assert_eq!(result.allowed_rays, expected);
                    check_witness(&result);
                }
            }
        }
    }
    assert_eq!(patterns.len(), 96);
    assert_eq!(
        patterns
            .iter()
            .map(|mask| mask.iter().filter(|&&on| !on).count())
            .max(),
        Some(7)
    );
}

#[test]
fn exact_mixed_complex_support_is_union_of_positive_components() {
    let real = state(1, [0, 0, 1, 0], [0; 4]);
    let real_support = archived_born_gluing(std::slice::from_ref(&real)).unwrap();
    // In the first context, the state aligned with ray 0 allows only that click.
    assert_eq!(
        &real_support.allowed_rays[..4],
        &[true, false, false, false]
    );
    check_witness(&real_support);
    let mut complex = state(3, [0; 4], [1, 0, 2, 0]);
    complex.imaginary[2] /= integer(3);
    let complex_support = archived_born_gluing(std::slice::from_ref(&complex)).unwrap();
    let mixture = archived_born_gluing(&[real, complex, state(0, [1, 1, 1, 1], [0; 4])]).unwrap();
    assert_eq!(
        mixture.allowed_rays,
        array::from_fn(|i| real_support.allowed_rays[i] || complex_support.allowed_rays[i])
    );
    check_witness(&mixture);
}

#[test]
fn rejects_negative_weights_and_zero_effective_states() {
    assert_eq!(archived_born_gluing(&[]), Err(BornSupportError::ZeroState));
    assert_eq!(
        archived_born_gluing(&[state(1, [0; 4], [0; 4]), state(0, [1, 2, 3, 4], [0; 4])]),
        Err(BornSupportError::ZeroState)
    );
    assert_eq!(
        archived_born_gluing(&[state(1, [1, 2, 3, 4], [0; 4]), state(-1, [0; 4], [0; 4])]),
        Err(BornSupportError::NegativeWeight { component: 1 })
    );
}
