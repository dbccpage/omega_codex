//! Positive Born support for the archived 18-ray table, using exact amplitudes.

use crate::one_click_gluing::{minimum_supported_one_click_defect, OneClickError, OneClickOptimum};
use num_rational::BigRational;

/// The sign representatives in first-appearance order in the later archived table.
pub const ARCHIVED_VECTORS: [[i32; 4]; 18] = [
    [0, 0, 1, 0],
    [0, 0, 0, 1],
    [1, 1, 0, 0],
    [1, -1, 0, 0],
    [0, 1, 0, 0],
    [1, 0, 1, 0],
    [1, 0, -1, 0],
    [1, 0, 0, 1],
    [1, 0, 0, -1],
    [0, 0, 1, 1],
    [1, -1, 1, -1],
    [1, -1, -1, 1],
    [1, 1, 1, -1],
    [1, 1, -1, 1],
    [0, 1, 0, 1],
    [1, 1, -1, -1],
    [1, -1, 1, 1],
    [0, 1, 1, 0],
];

/// Context endpoints in zero-based order for the corresponding ray representatives.
pub const ARCHIVED_ENDPOINTS: [(usize, usize); 18] = [
    (0, 2),
    (0, 1),
    (0, 3),
    (0, 4),
    (1, 2),
    (1, 5),
    (1, 6),
    (2, 7),
    (2, 8),
    (3, 4),
    (3, 7),
    (3, 5),
    (4, 6),
    (4, 8),
    (5, 6),
    (5, 7),
    (6, 8),
    (7, 8),
];

#[derive(Debug, Eq, PartialEq)]
pub struct WeightedVector {
    pub weight: BigRational,
    pub real: [BigRational; 4],
    pub imaginary: [BigRational; 4],
}

#[derive(Debug, Eq, PartialEq)]
pub enum BornSupportError {
    NegativeWeight { component: usize },
    ZeroState,
    Gluing(OneClickError),
}

#[derive(Debug, Eq, PartialEq)]
pub struct BornGluing {
    pub allowed_rays: [bool; ARCHIVED_VECTORS.len()],
    pub optimum: OneClickOptimum,
}

fn dot(ray: &[i32; 4], vector: &[BigRational; 4]) -> BigRational {
    ray.iter()
        .zip(vector)
        .map(|(&coefficient, value)| BigRational::from_integer(coefficient.into()) * value)
        .sum()
}

/// Check positive support and return an exact one-click minimizer.
///
/// The components represent a sum of nonnegative rank-one terms. Positive
/// normalization and the representative's squared norm do not affect which
/// Born weights are positive, so the calculation needs only zero tests.
pub fn archived_born_gluing(states: &[WeightedVector]) -> Result<BornGluing, BornSupportError> {
    let zero = BigRational::default();
    let mut allowed_rays = [false; ARCHIVED_VECTORS.len()];
    for (component, state) in states.iter().enumerate() {
        if state.weight < zero {
            return Err(BornSupportError::NegativeWeight { component });
        }
        if state.weight == zero {
            continue;
        }
        for (ray, allowed) in ARCHIVED_VECTORS.iter().zip(&mut allowed_rays) {
            *allowed =
                *allowed || dot(ray, &state.real) != zero || dot(ray, &state.imaginary) != zero;
        }
    }
    if !allowed_rays.contains(&true) {
        return Err(BornSupportError::ZeroState);
    }
    let permissions = allowed_rays.map(|allowed| (allowed, allowed));
    let optimum = minimum_supported_one_click_defect(9, &ARCHIVED_ENDPOINTS, &permissions)
        .map_err(BornSupportError::Gluing)?;
    Ok(BornGluing {
        allowed_rays,
        optimum,
    })
}
