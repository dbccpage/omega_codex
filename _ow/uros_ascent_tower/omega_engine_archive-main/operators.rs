use crate::obstruction_engine::algebra::quip::choice::Choice;
use crate::obstruction_engine::algebra::quip::choice::CollectPresent;
use crate::obstruction_engine::algebra::quip::monoidal::{CMatrix, C64};

/// Physical parameters for Lindblad evolution construction.
///
/// These values parameterize algebraic state evolution only. They are not
/// search weights, acceptance thresholds, or structural truth-path controls.
#[derive(Debug, Clone)]
pub struct LindbladParams {
    pub dephasing_rate: f64,
    pub decay_rate: f64,
    pub pumping_rate: f64,
    pub detuning: f64,
    pub dt: f64,
}

impl LindbladParams {
    pub fn pure_dephasing(gamma: f64) -> Self {
        Self {
            dephasing_rate: gamma,
            decay_rate: 0.0,
            pumping_rate: 0.0,
            detuning: 0.0,
            dt: 0.1,
        }
    }

    pub fn amplitude_damping(gamma: f64) -> Self {
        Self {
            dephasing_rate: 0.0,
            decay_rate: gamma,
            pumping_rate: 0.0,
            detuning: 0.0,
            dt: 0.1,
        }
    }
}

pub struct JumpAlgebra;

impl JumpAlgebra {
    pub fn build(dim: usize, params: &LindbladParams) -> Vec<CMatrix> {
        CollectPresent::collect([
            (params.decay_rate > 0.0 && dim > 1).then(|| Self::decay(dim, params.decay_rate)),
            (params.pumping_rate > 0.0 && dim > 1).then(|| Self::pump(dim, params.pumping_rate)),
            (params.dephasing_rate > 0.0 && dim == 2)
                .then(|| Self::dephase_qubit(params.dephasing_rate)),
        ])
    }

    fn decay(dim: usize, gamma: f64) -> Vec<CMatrix> {
        let coeff = C64::new(gamma.sqrt(), 0.0);
        (1..dim)
            .map(|k| {
                let mut l = CMatrix::zeros(dim, dim);
                l[(k - 1, k)] = coeff;
                l
            })
            .collect()
    }

    fn pump(dim: usize, gamma: f64) -> Vec<CMatrix> {
        let per_level = gamma / (dim - 1) as f64;
        let coeff = C64::new(per_level.sqrt(), 0.0);
        (1..dim)
            .map(|k| {
                let mut l = CMatrix::zeros(dim, dim);
                l[(k, 0)] = coeff;
                l
            })
            .collect()
    }

    fn dephase_qubit(gamma: f64) -> Vec<CMatrix> {
        let coeff = C64::new((gamma / 2.0).sqrt(), 0.0);
        let mut l = CMatrix::zeros(2, 2);
        l[(0, 0)] = coeff;
        l[(1, 1)] = -coeff;
        vec![l]
    }
}
