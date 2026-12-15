pub mod liouvillian;
pub mod operators;
pub mod real_fallback;

use crate::obstruction_engine::algebra::quip::evolution::{Iterate, Step};
use crate::obstruction_engine::algebra::quip::monoidal::CMatrix;
use crate::obstruction_engine::algebra::quip::project::ProjectNormalized;
use crate::obstruction_engine::types::quip::quantum_types::ComplexDensityMatrix;
use liouvillian::Liouvillian;
use operators::LindbladParams;

pub fn lindblad_evolution_step_complex(rho: &CMatrix, params: &LindbladParams) -> CMatrix {
    Liouvillian::from_params(rho.nrows(), params)
        .evolution(params.dt)
        .step(rho)
        .project_normalized()
}

pub fn lindblad_evolution_complex(rho: &CMatrix, params: &LindbladParams, steps: usize) -> CMatrix {
    Liouvillian::from_params(rho.nrows(), params)
        .evolution(params.dt)
        .iterate(rho.clone(), steps)
}
