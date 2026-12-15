use crate::obstruction_engine::types::{FinitePosetGraph, Section};
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[pyclass(frozen, eq)]
pub enum ProjectionDichotomy {
    Resolution,
    TopologicalProtection,
}

#[pymethods]
impl ProjectionDichotomy {
    fn __repr__(&self) -> String {
        match self {
            Self::Resolution => "ProjectionDichotomy.Resolution".to_string(),
            Self::TopologicalProtection => "ProjectionDichotomy.TopologicalProtection".to_string(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass]
pub struct AlternatingProjectionConfig {
    #[pyo3(get, set)]
    pub max_steps: usize,
    #[pyo3(get, set)]
    pub dt_alpha: f64,
    #[pyo3(get, set)]
    pub epsilon_stagnation: f64,
    #[pyo3(get, set)]
    pub zero_tol: f64,
    #[pyo3(get, set)]
    pub cp_iterations: usize,
    #[pyo3(get, set)]
    pub lambda_sat: f64,
    #[pyo3(get, set)]
    pub lambda_rel: f64,
    #[pyo3(get, set)]
    pub rollback_factor: f64,
    #[pyo3(get, set)]
    pub sat_threshold: f64,
    #[pyo3(get, set)]
    pub max_branch_depth: usize,
}

impl Default for AlternatingProjectionConfig {
    fn default() -> Self {
        Self {
            max_steps: 50,
            dt_alpha: 0.25,
            epsilon_stagnation: 1e-5,
            zero_tol: 1e-8,
            cp_iterations: 500,
            lambda_sat: 1.0,
            lambda_rel: 0.1,
            rollback_factor: 1.2,
            sat_threshold: 0.8,
            max_branch_depth: 3,
        }
    }
}

#[pymethods]
impl AlternatingProjectionConfig {
    #[new]
    #[pyo3(signature = (max_steps=50, dt_alpha=0.25, epsilon_stagnation=1e-5, zero_tol=1e-8, cp_iterations=500, lambda_sat=1.0, lambda_rel=0.1, rollback_factor=1.2, sat_threshold=0.8, max_branch_depth=3))]
    fn py_new(
        max_steps: usize,
        dt_alpha: f64,
        epsilon_stagnation: f64,
        zero_tol: f64,
        cp_iterations: usize,
        lambda_sat: f64,
        lambda_rel: f64,
        rollback_factor: f64,
        sat_threshold: f64,
        max_branch_depth: usize,
    ) -> Self {
        Self {
            max_steps,
            dt_alpha,
            epsilon_stagnation,
            zero_tol,
            cp_iterations,
            lambda_sat,
            lambda_rel,
            rollback_factor,
            sat_threshold,
            max_branch_depth,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct ProjectionStep {
    #[pyo3(get)]
    pub step: usize,
    #[pyo3(get)]
    pub phi_before: f64,
    #[pyo3(get)]
    pub phi_after: f64,
    #[pyo3(get)]
    pub subdivided: bool,
    #[pyo3(get)]
    pub subdivided_edge: Option<(String, String)>,
    #[pyo3(get)]
    pub n_vertices: usize,
    #[pyo3(get)]
    pub action_id: u8,
    #[pyo3(get)]
    pub churn: f64,
    #[pyo3(get)]
    pub action_entropy: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass]
pub struct Level {
    pub poset: FinitePosetGraph,
    pub section: Section,
    #[pyo3(get, set)]
    pub phi: f64,
}

#[pymethods]
impl Level {
    #[getter]
    fn get_poset_nodes(&self) -> Vec<String> {
        self.poset.nodes().to_vec()
    }
    #[getter]
    fn get_poset_edges(&self) -> Vec<(String, String)> {
        let nodes = self.poset.nodes();
        self.poset
            .covering_edges()
            .iter()
            .map(|&(u, v)| (nodes[u].clone(), nodes[v].clone()))
            .collect()
    }
    #[getter]
    fn get_section_values(&self) -> HashMap<String, f64> {
        self.section.values.clone()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass]
pub struct InterLevelMap {
    #[pyo3(get, set)]
    pub down_map: Vec<usize>,
    #[pyo3(get, set)]
    pub up_map: Vec<Vec<usize>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass]
pub struct MultiScaleSystem {
    pub levels: Vec<Level>,
    pub maps: Vec<InterLevelMap>,
}

#[pymethods]
impl MultiScaleSystem {
    #[getter]
    fn get_levels(&self) -> Vec<Level> {
        self.levels.clone()
    }
    #[getter]
    fn get_maps(&self) -> Vec<InterLevelMap> {
        self.maps.clone()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct ProjectionResult {
    #[pyo3(get)]
    pub steps: Vec<ProjectionStep>,
    #[pyo3(get)]
    pub phi_star: f64,
    #[pyo3(get)]
    pub dichotomy: ProjectionDichotomy,
    pub system: MultiScaleSystem,
    #[pyo3(get)]
    pub converged: bool,
    #[pyo3(get)]
    pub phi_meta: f64,
}

#[pymethods]
impl ProjectionResult {
    #[getter]
    fn final_poset_nodes(&self) -> Vec<String> {
        self.system
            .levels
            .first()
            .map(|level| level.poset.nodes().to_vec())
            .unwrap_or_default()
    }

    #[getter]
    fn final_poset_edges(&self) -> Vec<(String, String)> {
        self.system
            .levels
            .first()
            .map(|level| {
                let nodes = level.poset.nodes();
                level
                    .poset
                    .covering_edges()
                    .iter()
                    .map(|&(u, v)| (nodes[u].clone(), nodes[v].clone()))
                    .collect()
            })
            .unwrap_or_default()
    }

    #[getter]
    fn final_section_values(&self) -> HashMap<String, f64> {
        self.system
            .levels
            .first()
            .map(|level| level.section.values.clone())
            .unwrap_or_default()
    }

    #[getter]
    fn levels_count(&self) -> usize {
        self.system.levels.len()
    }
}

#[derive(Debug, Clone)]
pub struct EdgeSignal {
    pub values: Vec<f64>,
}

#[derive(Debug, Clone, Default)]
pub struct ExternalForcing {
    pub node_inputs: HashMap<String, f64>,
    pub edge_inputs: Vec<f64>,
    pub decay: f64,
}
