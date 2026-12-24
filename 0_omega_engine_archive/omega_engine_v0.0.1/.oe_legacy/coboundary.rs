
use nalgebra::DMatrix;
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct FinitePoset {
    #[pyo3(get)]
    pub nodes: Vec<String>,
    #[pyo3(get)]
    pub covering_edges: Vec<(String, String)>,
}

#[pymethods]
impl FinitePoset {
    #[new]
    fn py_new(nodes: Vec<String>, covering_edges: Vec<(String, String)>) -> Self {
        Self {
            nodes,
            covering_edges,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "FinitePoset(nodes={}, edges={})",
            self.nodes.len(),
            self.covering_edges.len()
        )
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Section {
    #[pyo3(get)]
    pub values: HashMap<String, f64>,
}

#[pymethods]
impl Section {
    #[new]
    #[pyo3(signature = (values=None))]
    fn py_new(values: Option<HashMap<String, f64>>) -> Self {
        Self {
            values: values.unwrap_or_default(),
        }
    }

    fn __repr__(&self) -> String {
        format!("Section(values={})", self.values.len())
    }
}

pub struct CoboundaryNorm;

impl CoboundaryNorm {
    pub fn compute_l1_rigidity(poset: &FinitePoset, section: &Section) -> f64 {
        let mut total_defect = 0.0;
        for (a, b) in &poset.covering_edges {
            let val_a = section.values.get(a).copied().unwrap_or(0.0);
            let val_b = section.values.get(b).copied().unwrap_or(0.0);
            total_defect += (val_b - val_a).abs();
        }
        total_defect
    }

    pub fn per_bond_density(poset: &FinitePoset, total_norm: f64) -> Result<f64, String> {
        if total_norm < 0.0 {
            return Err("Total norm cannot be negative".to_string());
        }
        if poset.covering_edges.is_empty() {
            return Ok(0.0);
        }
        Ok(total_norm / poset.covering_edges.len() as f64)
    }
}

#[pyfunction]
#[pyo3(name = "compute_l1_rigidity")]
pub fn py_compute_l1_rigidity(poset: &FinitePoset, section: &Section) -> f64 {
    CoboundaryNorm::compute_l1_rigidity(poset, section)
}

#[pyfunction]
#[pyo3(name = "per_bond_density")]
pub fn py_per_bond_density(poset: &FinitePoset, total_norm: f64) -> PyResult<f64> {
    CoboundaryNorm::per_bond_density(poset, total_norm).map_err(PyValueError::new_err)
}

pub type Simplex = Vec<usize>;

pub fn coboundary_matrix(simplices_k: &[Simplex], simplices_k1: &[Simplex]) -> DMatrix<f64> {
    let n_rows = simplices_k1.len();
    let n_cols = simplices_k.len();

    if n_rows == 0 || n_cols == 0 {
        return DMatrix::zeros(n_rows, n_cols);
    }

    let tau_idx: HashMap<&Simplex, usize> = simplices_k
        .iter()
        .enumerate()
        .map(|(j, s)| (s, j))
        .collect();

    let mut delta = DMatrix::zeros(n_rows, n_cols);

    for (i, sigma) in simplices_k1.iter().enumerate() {
        for face_pos in 0..sigma.len() {
            let mut tau: Simplex = Vec::with_capacity(sigma.len() - 1);
            for (k, &v) in sigma.iter().enumerate() {
                if k != face_pos {
                    tau.push(v);
                }
            }
            if let Some(&j) = tau_idx.get(&tau) {
                delta[(i, j)] = if face_pos % 2 == 0 { 1.0 } else { -1.0 };
            }
        }
    }

    delta
}

pub fn verify_d_squared_zero(delta_k: &DMatrix<f64>, delta_k1: &DMatrix<f64>) -> (bool, f64) {
    let product = delta_k1 * delta_k;
    let max_entry = product.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
    (max_entry < 1e-10, max_entry)
}

pub fn coboundary_density(delta: &DMatrix<f64>) -> f64 {
    if delta.ncols() == 0 {
        return 0.0;
    }
    let mut max_col_sum = 0.0f64;
    for j in 0..delta.ncols() {
        let col_sum: f64 = (0..delta.nrows()).map(|i| delta[(i, j)].abs()).sum();
        max_col_sum = max_col_sum.max(col_sum);
    }
    max_col_sum
}

pub fn compute_rank(matrix: &DMatrix<f64>, tol: f64) -> usize {
    if matrix.nrows() == 0 || matrix.ncols() == 0 {
        return 0;
    }
    let svd = matrix.clone().svd(false, false);
    svd.singular_values.iter().filter(|&&s| s > tol).count()
}

pub fn betti_number(delta_k: &DMatrix<f64>, delta_k_prev: Option<&DMatrix<f64>>) -> usize {
    let dim_kernel = if delta_k.nrows() == 0 {
        delta_k.ncols()
    } else {
        let rank_k = compute_rank(delta_k, 1e-10);
        delta_k.ncols() - rank_k
    };

    let dim_image = match delta_k_prev {
        None => 0,
        Some(prev) => {
            if prev.nrows() == 0 || prev.ncols() == 0 {
                0
            } else {
                compute_rank(prev, 1e-10)
            }
        }
    };

    dim_kernel.saturating_sub(dim_image)
}

#[pyfunction]
#[pyo3(name = "coboundary_matrix")]
pub fn py_coboundary_matrix(
    simplices_k: Vec<Vec<usize>>,
    simplices_k1: Vec<Vec<usize>>,
) -> (Vec<f64>, usize, usize) {
    let delta = coboundary_matrix(&simplices_k, &simplices_k1);
    let n_rows = delta.nrows();
    let n_cols = delta.ncols();
    let data: Vec<f64> = (0..n_rows)
        .flat_map(|i| {
            let d = &delta;
            (0..n_cols).map(move |j| d[(i, j)])
        })
        .collect();
    (data, n_rows, n_cols)
}

#[pyfunction]
#[pyo3(name = "verify_d_squared_zero")]
pub fn py_verify_d_squared_zero(
    delta_k_data: Vec<f64>,
    dk_rows: usize,
    dk_cols: usize,
    delta_k1_data: Vec<f64>,
    dk1_rows: usize,
    dk1_cols: usize,
) -> (bool, f64) {
    let dk = DMatrix::from_row_slice(dk_rows, dk_cols, &delta_k_data);
    let dk1 = DMatrix::from_row_slice(dk1_rows, dk1_cols, &delta_k1_data);
    verify_d_squared_zero(&dk, &dk1)
}

#[pyfunction]
#[pyo3(name = "betti_number")]
pub fn py_betti_number(
    delta_k_data: Vec<f64>,
    dk_rows: usize,
    dk_cols: usize,
    delta_k_prev_data: Option<Vec<f64>>,
    dkp_rows: Option<usize>,
    dkp_cols: Option<usize>,
) -> usize {
    let dk = DMatrix::from_row_slice(dk_rows, dk_cols, &delta_k_data);
    let prev = match (delta_k_prev_data, dkp_rows, dkp_cols) {
        (Some(data), Some(r), Some(c)) => Some(DMatrix::from_row_slice(r, c, &data)),
        _ => None,
    };
    betti_number(&dk, prev.as_ref())
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Z2CohomologyResult {
    #[pyo3(get)]
    pub is_bipartite: bool,
    #[pyo3(get)]
    pub h1_dimension: usize,
    #[pyo3(get)]
    pub connected_components: usize,
    #[pyo3(get)]
    pub n_edges: usize,
    #[pyo3(get)]
    pub min_parity_disagreement: usize,
    #[pyo3(get)]
    pub bipartite_quality: f64,
}

#[pymethods]
impl Z2CohomologyResult {
    fn __repr__(&self) -> String {
        format!(
            "Z2Cohomology(bipartite={}, h1={}, quality={:.4})",
            self.is_bipartite, self.h1_dimension, self.bipartite_quality
        )
    }
}

pub fn z2_cohomology(n_vertices: usize, adjacency: &[(usize, usize)]) -> Z2CohomologyResult {
    if n_vertices == 0 {
        return Z2CohomologyResult {
            is_bipartite: true,
            h1_dimension: 0,
            connected_components: 0,
            n_edges: 0,
            min_parity_disagreement: 0,
            bipartite_quality: 1.0,
        };
    }

    let mut adj = vec![vec![]; n_vertices];
    for &(i, j) in adjacency {
        if i < n_vertices && j < n_vertices {
            adj[i].push(j);
            adj[j].push(i);
        }
    }

    let mut color = vec![u8::MAX; n_vertices]; // MAX = unvisited
    let mut components = 0usize;
    let mut disagreements = 0usize;
    for start in 0..n_vertices {
        if color[start] != u8::MAX {
            continue;
        }
        components += 1;
        color[start] = 0;
        let mut queue = std::collections::VecDeque::new();
        queue.push_back(start);

        while let Some(u) = queue.pop_front() {
            for &v in &adj[u] {
                if color[v] == u8::MAX {
                    color[v] = 1 - color[u];
                    queue.push_back(v);
                } else if color[v] == color[u] {
                    disagreements += 1;
                }
            }
        }
    }

    let n_edges = adjacency.len();
    let actual_disagree = disagreements / 2;

    let h1 = (n_edges + components).saturating_sub(n_vertices);

    let is_bipartite = actual_disagree == 0;
    let bipartite_quality = if n_edges > 0 {
        1.0 - (actual_disagree as f64 / n_edges as f64)
    } else {
        1.0
    };

    Z2CohomologyResult {
        is_bipartite,
        h1_dimension: h1,
        connected_components: components,
        n_edges,
        min_parity_disagreement: actual_disagree,
        bipartite_quality,
    }
}

#[pyfunction]
#[pyo3(name = "z2_cohomology")]
pub fn py_z2_cohomology(n_vertices: usize, adjacency: Vec<(usize, usize)>) -> Z2CohomologyResult {
    z2_cohomology(n_vertices, &adjacency)
}

pub type FreeAbelian<S> = HashMap<S, i64>;

pub fn free_abelian_add<S: std::hash::Hash + Eq + Clone>(
    mut a: FreeAbelian<S>,
    b: FreeAbelian<S>,
) -> FreeAbelian<S> {
    for (k, v) in b {
        *a.entry(k).or_insert(0) += v;
    }
    a.retain(|_, v| *v != 0);
    a
}

pub fn cochain_space_dim(num_edges: usize) -> usize {
    num_edges
}

pub fn holonomy_loop<F>(start: &[f64], morphisms: &[F]) -> f64
where
    F: Fn(&[f64]) -> Vec<f64>,
{
    let mut state = start.to_vec();
    for f in morphisms {
        state = f(&state);
    }
    state.iter().zip(start).map(|(a, b)| (a - b).abs()).sum()
}

pub fn holonomy_loop_boxed(start: &[f64], morphisms: &[Box<dyn Fn(&[f64]) -> Vec<f64>>]) -> f64 {
    let mut state = start.to_vec();
    for f in morphisms {
        state = f(&state);
    }
    state.iter().zip(start).map(|(a, b)| (a - b).abs()).sum()
}

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<FinitePoset>()?;
    m.add_class::<Section>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_compute_l1_rigidity, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_per_bond_density, m)?)?;

    m.add_function(pyo3::wrap_pyfunction!(py_coboundary_matrix, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_verify_d_squared_zero, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_betti_number, m)?)?;

    m.add_class::<Z2CohomologyResult>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_z2_cohomology, m)?)?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_l1_rigidity_basic() {
        let poset = FinitePoset {
            nodes: vec!["A".into(), "B".into()],
            covering_edges: vec![("A".into(), "B".into())],
        };
        let section = Section {
            values: HashMap::from([("A".into(), 1.0), ("B".into(), 2.5)]),
        };
        let norm = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
        assert!((norm - 1.5).abs() < 1e-10);
    }

    #[test]
    fn test_l1_rigidity_chain() {
        let poset = FinitePoset {
            nodes: vec!["A".into(), "B".into(), "C".into()],
            covering_edges: vec![("A".into(), "B".into()), ("B".into(), "C".into())],
        };
        let section = Section {
            values: HashMap::from([("A".into(), 0.0), ("B".into(), 0.5), ("C".into(), 1.0)]),
        };
        let norm = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
        assert!((norm - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_l1_zero_defect() {
        let poset = FinitePoset {
            nodes: vec!["A".into(), "B".into()],
            covering_edges: vec![("A".into(), "B".into())],
        };
        let section = Section {
            values: HashMap::from([("A".into(), 0.5), ("B".into(), 0.5)]),
        };
        assert_eq!(CoboundaryNorm::compute_l1_rigidity(&poset, &section), 0.0);
    }

    #[test]
    fn test_missing_node_defaults_zero() {
        let poset = FinitePoset {
            nodes: vec!["A".into(), "B".into()],
            covering_edges: vec![("A".into(), "B".into())],
        };
        let section = Section {
            values: HashMap::from([("A".into(), 3.0)]),
        };
        let norm = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
        assert!((norm - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_per_bond_density() {
        let poset = FinitePoset {
            nodes: vec!["A".into(), "B".into(), "C".into()],
            covering_edges: vec![("A".into(), "B".into()), ("B".into(), "C".into())],
        };
        let density = CoboundaryNorm::per_bond_density(&poset, 1.0).unwrap();
        assert!((density - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_per_bond_density_negative() {
        let poset = FinitePoset {
            nodes: vec!["A".into(), "B".into()],
            covering_edges: vec![("A".into(), "B".into())],
        };
        assert!(CoboundaryNorm::per_bond_density(&poset, -1.0).is_err());
    }

    #[test]
    fn test_per_bond_density_empty() {
        let poset = FinitePoset {
            nodes: vec![],
            covering_edges: vec![],
        };
        assert_eq!(CoboundaryNorm::per_bond_density(&poset, 5.0).unwrap(), 0.0);
    }

    #[test]
    fn test_coboundary_matrix_triangle() {
        let s0: Vec<Simplex> = vec![vec![0], vec![1], vec![2]];
        let s1: Vec<Simplex> = vec![vec![0, 1], vec![0, 2], vec![1, 2]];

        let delta = coboundary_matrix(&s0, &s1);
        assert_eq!(delta.nrows(), 3);
        assert_eq!(delta.ncols(), 3);

        assert_eq!(delta[(0, 0)], -1.0); // face_pos=0 → (-1)^0 * ε, removing vertex 0 gives {1}
        assert_eq!(delta[(0, 1)], 1.0); // face_pos=1, removing vertex 1 gives {0}
    }

    #[test]
    fn test_d_squared_zero() {
        let s0: Vec<Simplex> = vec![vec![0], vec![1], vec![2]];
        let s1: Vec<Simplex> = vec![vec![0, 1], vec![0, 2], vec![1, 2]];
        let s2: Vec<Simplex> = vec![vec![0, 1, 2]];

        let d0 = coboundary_matrix(&s0, &s1);
        let d1 = coboundary_matrix(&s1, &s2);

        let (is_zero, max_entry) = verify_d_squared_zero(&d0, &d1);
        assert!(is_zero, "d² should be zero, max_entry = {}", max_entry);
    }

    #[test]
    fn test_betti_number_circle() {
        let s0: Vec<Simplex> = vec![vec![0], vec![1], vec![2]];
        let s1: Vec<Simplex> = vec![vec![0, 1], vec![0, 2], vec![1, 2]];

        let d0 = coboundary_matrix(&s0, &s1);

        let b0 = betti_number(&d0, None);
        assert_eq!(b0, 1, "β₀ should be 1 (connected)");

        let d1 = DMatrix::<f64>::zeros(0, 3);
        let b1 = betti_number(&d1, Some(&d0));
        assert_eq!(b1, 1, "β₁ should be 1 (one cycle)");
    }

    #[test]
    fn test_z2_bipartite_square() {
        let result = z2_cohomology(4, &[(0, 1), (1, 2), (2, 3), (3, 0)]);
        assert!(result.is_bipartite, "4-cycle should be bipartite");
        assert_eq!(result.min_parity_disagreement, 0);
        assert!((result.bipartite_quality - 1.0).abs() < 1e-10);
        assert_eq!(result.h1_dimension, 1); // β₁ = 4 - 4 + 1 = 1
    }

    #[test]
    fn test_z2_triangle_non_bipartite() {
        let result = z2_cohomology(3, &[(0, 1), (1, 2), (2, 0)]);
        assert!(!result.is_bipartite, "triangle should NOT be bipartite");
        assert!(result.min_parity_disagreement > 0);
        assert_eq!(result.h1_dimension, 1); // β₁ = 3 - 3 + 1 = 1
    }

    #[test]
    fn test_z2_chain_bipartite() {
        let result = z2_cohomology(3, &[(0, 1), (1, 2)]);
        assert!(result.is_bipartite);
        assert_eq!(result.h1_dimension, 0); // tree: β₁ = 2 - 3 + 1 = 0
    }

    #[test]
    fn test_z2_empty_graph() {
        let result = z2_cohomology(0, &[]);
        assert!(result.is_bipartite);
        assert_eq!(result.h1_dimension, 0);
    }

    #[test]
    fn test_z2_disconnected() {
        let result = z2_cohomology(4, &[(0, 1), (2, 3)]);
        assert!(result.is_bipartite);
        assert_eq!(result.connected_components, 2);
        assert_eq!(result.h1_dimension, 0); // β₁ = 2 - 4 + 2 = 0
    }

    #[test]
    fn test_holonomy_identity_is_zero() {
        let start = [0.0, 5.0];
        let identity = |v: &[f64]| v.to_vec();
        assert_eq!(holonomy_loop(&start, &[identity]), 0.0);
    }

    #[test]
    fn test_holonomy_drift() {
        let start = [0.0, 5.0];
        let add_one: fn(&[f64]) -> Vec<f64> = |v: &[f64]| v.iter().map(|x| x + 1.0).collect();
        let add_one2: fn(&[f64]) -> Vec<f64> = |v: &[f64]| v.iter().map(|x| x + 1.0).collect();
        assert_eq!(holonomy_loop(&start, &[add_one, add_one2]), 4.0);
    }

    #[test]
    fn test_holonomy_empty_morphisms() {
        let start = [1.0, 2.0, 3.0];
        let morphisms: Vec<fn(&[f64]) -> Vec<f64>> = vec![];
        assert_eq!(holonomy_loop(&start, &morphisms), 0.0);
    }

    #[test]
    fn test_holonomy_boxed() {
        let start = [0.0, 0.0];
        let morphisms: Vec<Box<dyn Fn(&[f64]) -> Vec<f64>>> =
            vec![Box::new(|v: &[f64]| v.iter().map(|x| x + 1.0).collect())];
        assert_eq!(holonomy_loop_boxed(&start, &morphisms), 2.0);
    }
}
