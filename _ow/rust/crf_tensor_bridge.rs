use pyo3::prelude::*;

use crate::obstruction_engine::engine::lyapunov_control;
use crate::obstruction_engine::types::{CRFTensor, ControlMode};

#[pyclass]
#[derive(Clone, Debug)]
pub struct PyCRFTensor {
    #[pyo3(get)]
    pub kinetic_potential: f64,
    #[pyo3(get)]
    pub obstruction_phase: f64,
    #[pyo3(get)]
    pub autopoietic_survival: bool,
    #[pyo3(get)]
    pub control_mode: String,
}

impl From<CRFTensor> for PyCRFTensor {
    fn from(value: CRFTensor) -> Self {
        let control_mode = match value.control_mode {
            ControlMode::Diffuse => "Diffuse",
            ControlMode::Kick => "Kick",
            ControlMode::Stabilize => "Stabilize",
            ControlMode::Collapsed => "Collapsed",
        }
        .to_string();

        Self {
            kinetic_potential: value.kinetic_potential,
            obstruction_phase: value.obstruction_phase,
            autopoietic_survival: value.autopoietic_survival,
            control_mode,
        }
    }
}

#[pyfunction]
pub fn compute_crf_tensor(semantic_gap: f64, is_cyclic_torsor: bool) -> PyCRFTensor {
    lyapunov_control::compute_crf_tensor(semantic_gap, is_cyclic_torsor).into()
}
