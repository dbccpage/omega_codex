use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use std::collections::HashMap;
use crate::obstruction_engine::types::operators::coboundary::{
    self, CoboundaryNorm, FinitePosetGraph, IrreducibleObstructionResult, Section, BipartiteGraphSummary,
};
#[pyclass(frozen, name = "FinitePosetGraph")]
#[derive(Debug, Clone)]
pub struct PyFinitePoset {
    pub inner: FinitePosetGraph,
}
#[pymethods]
impl PyFinitePoset {
    #[new]
    fn py_new(nodes: Vec<String>, covering_edges: Vec<(String, String)>) -> Self {
        Self {
            inner: FinitePosetGraph {
                nodes,
                covering_edges,
            },
        }
    }
    #[getter]
    fn nodes(&self) -> Vec<String> {
        self.inner.nodes.clone()
    }
    #[getter]
    fn covering_edges(&self) -> Vec<(String, String)> {
        self.inner.covering_edges.clone()
    }
    fn __repr__(&self) -> String {
        format!(
            "FinitePosetGraph(nodes={}, edges={})",
            self.inner.nodes.len(),
            self.inner.covering_edges.len()
        )
    }
}
#[pyclass(frozen, name = "Section")]
#[derive(Debug, Clone)]
pub struct PySection {
    pub inner: Section,
}
#[pymethods]
impl PySection {
    #[new]
    #[pyo3(signature = (values=None))]
    fn py_new(values: Option<HashMap<String, f64>>) -> Self {
        Self {
            inner: Section {
                values: values.unwrap_or_default(),
            },
        }
    }
    #[getter]
    fn values(&self) -> HashMap<String, f64> {
        self.inner.values.clone()
    }
    fn __repr__(&self) -> String {
        format!("Section(values={})", self.inner.values.len())
    }
}
#[pyclass(frozen, name = "BipartiteGraphSummary")]
#[derive(Debug, Clone)]
pub struct PyBipartiteGraphSummary {
    pub inner: BipartiteGraphSummary,
}
#[pymethods]
impl PyBipartiteGraphSummary {
    #[getter]
    fn is_bipartite(&self) -> bool {
        self.inner.is_bipartite
    }
    #[getter]
    fn cycle_rank(&self) -> usize {
        self.inner.cycle_rank
    }
    #[getter]
    fn connected_components(&self) -> usize {
        self.inner.connected_components
    }
    #[getter]
    fn n_edges(&self) -> usize {
        self.inner.n_edges
    }
    #[getter]
    fn same_color_edge_count(&self) -> usize {
        self.inner.same_color_edge_count
    }
    #[getter]
    fn bipartite_quality(&self) -> f64 {
        self.inner.bipartite_quality_diagnostic
    }
    fn __repr__(&self) -> String {
        format!(
            "Z2Cohomology(bipartite={}, h1={}, quality={:.4})",
            self.inner.is_bipartite, self.inner.cycle_rank, self.inner.bipartite_quality_diagnostic
        )
    }
}
#[pyclass(frozen, name = "IrreducibleObstructionResult")]
#[derive(Debug, Clone)]
pub struct PyIrreducibleObstructionResult {
    pub inner: IrreducibleObstructionResult,
}
#[pymethods]
impl PyIrreducibleObstructionResult {
    #[getter]
    fn phi(&self) -> f64 {
        self.inner.phi
    }
    #[getter]
    fn residual(&self) -> Vec<f64> {
        self.inner.residual.clone()
    }
    #[getter]
    fn vertex_potential(&self) -> Vec<f64> {
        self.inner.vertex_potential.clone()
    }
    #[getter]
    fn sparsity(&self) -> usize {
        self.inner.sparsity
    }
    fn __repr__(&self) -> String {
        format!(
            "IrreducibleObstruction(phi={:.6}, sparsity={}/{})",
            self.inner.phi,
            self.inner.sparsity,
            self.inner.residual.len()
        )
    }
}
#[pyfunction]
#[pyo3(name = "compute_l1_rigidity")]
pub fn py_compute_l1_rigidity(poset: &PyFinitePoset, section: &PySection) -> f64 {
    CoboundaryNorm::compute_l1_rigidity(&poset.inner, &section.inner)
}
#[pyfunction]
#[pyo3(name = "per_bond_density")]
pub fn py_per_bond_density(poset: &PyFinitePoset, total_norm: f64) -> PyResult<f64> {
    CoboundaryNorm::per_bond_density(&poset.inner, total_norm).map_err(PyValueError::new_err)
}
#[pyfunction]
#[pyo3(name = "incidence_matrix")]
pub fn py_incidence_matrix(
    n_vertices: usize,
    edges: Vec<(usize, usize)>,
) -> (Vec<f64>, usize, usize) {
    let b = coboundary::incidence_matrix(n_vertices, &edges);
    let (nr, nc) = (b.nrows(), b.ncols());
    let b_ref = &b;
    let data: Vec<f64> = (0..nr)
        .flat_map(|i| (0..nc).map(move |j| b_ref[(i, j)]))
        .collect();
    (data, nr, nc)
}
pub fn register(m: &Bound<'_, pyo3::types::PyModule>) -> PyResult<()> {
    m.add_class::<PyFinitePoset>()?;
    m.add_class::<PySection>()?;
    m.add_class::<PyIrreducibleObstructionResult>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_compute_l1_rigidity, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_per_bond_density, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_incidence_matrix, m)?)?;
    Ok(())
}
