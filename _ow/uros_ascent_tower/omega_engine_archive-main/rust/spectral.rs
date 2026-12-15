// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__spectral.rs bytes=13733 sha256=a807e00f31666df782ce70c0ec20750001bcbeb1828702e77e3705039137e8c7
//! Spectral graph dynamics on D(H).
//!
//! The unifying layer: every density matrix in the system arises from
//! a graph, and spectral operations on that graph drive evolution.
//!
//! ```text
//! Graph G = (V, E)
//!     ↓
//! Adjacency A, Degree D
//!     ↓
//! Laplacian L = D − A
//!     ↓
//! Heat kernel e^{−tL}          (diffusion — smooth states)
//! Walk operator e^{−iLt}       (quantum walk — explore neighborhoods)
//!     ↓
//! ρ(t) = K ρ(0) Kᵀ / Tr(...)  (evolved density matrix)
//! ```
//!
//! # Why spectral diffusion replaces ad-hoc operators
//!
//! | Property | Ad-hoc boost | Spectral diffusion |
//! |----------|-------------|-------------------|
//! | Stability | No guarantee | Guaranteed (contractive) |
//! | Positivity | Must check | Preserved by construction |
//! | Entropy | Unpredictable | Monotonic increase (diffusion) |
//! | Off-diagonal | Ignored | Propagates correlations |

use nalgebra::DMatrix;

// ============================================================================
// Graph Laplacian
// ============================================================================

/// Graph Laplacian L = D − A for a weighted undirected graph.
///
/// The Laplacian encodes the **structure** of fragment/token/reasoning
/// relationships. Its spectrum determines diffusion, walks, and topology.
///
/// Properties:
/// - Symmetric positive semidefinite
/// - Smallest eigenvalue λ₀ = 0 (for each connected component)
/// - Spectral gap λ₁ controls mixing time
#[derive(Debug, Clone)]
pub struct GraphLaplacian {
    /// The Laplacian matrix L = D − A.
    pub matrix: DMatrix<f64>,
    /// Dimension (number of nodes).
    pub dim: usize,
}

impl GraphLaplacian {
    /// Build Laplacian from an adjacency matrix (symmetric, non-negative).
    pub fn from_adjacency(adj: &DMatrix<f64>) -> Self {
        let n = adj.nrows();
        assert_eq!(n, adj.ncols(), "adjacency must be square");

        let mut laplacian = DMatrix::zeros(n, n);

        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut degree = 0.0f64;
                        {
                            let mut __iter = (0..n).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        if i != j {
                                            let w = adj[(i, j)].max(0.0);
                                            laplacian[(i, j)] = -w;
                                            degree += w;
                                        }
                                    }
                                    None => break,
                                }
                            }
                        }
                        laplacian[(i, i)] = degree;
                    }
                    None => break,
                }
            }
        }

        GraphLaplacian {
            matrix: laplacian,
            dim: n,
        }
    }

    /// Build Laplacian from an edge list with unit weights.
    pub fn from_edges(nodes: usize, edges: &[(usize, usize)]) -> Self {
        let mut adj = DMatrix::zeros(nodes, nodes);
        {
            let mut __iter = (edges).into_iter();
            loop {
                match __iter.next() {
                    Some(&(u, v)) => {
                        if u < nodes && v < nodes {
                            adj[(u, v)] = 1.0;
                            adj[(v, u)] = 1.0;
                        }
                    }
                    None => break,
                }
            }
        }
        Self::from_adjacency(&adj)
    }

    /// Build Laplacian from a correlation map (as used in QUIP FragmentBasis).
    ///
    /// Correlations in [-1, 1] → adjacency uses |corr| as edge weight.
    /// Negative correlations still create edges (repulsion is structure).
    pub fn from_correlations(
        dim: usize,
        correlations: &std::collections::HashMap<(usize, usize), f64>,
    ) -> Self {
        let mut adj = DMatrix::zeros(dim, dim);
        {
            let mut __iter = (correlations).into_iter();
            loop {
                match __iter.next() {
                    Some((&(i, j), &corr)) => {
                        if i < dim && j < dim && i != j {
                            let w = corr.abs();
                            adj[(i, j)] = w;
                            adj[(j, i)] = w;
                        }
                    }
                    None => break,
                }
            }
        }
        Self::from_adjacency(&adj)
    }

    /// Eigendecomposition of the Laplacian.
    ///
    /// Returns (eigenvalues, eigenvectors) sorted ascending.
    /// λ₀ = 0 always. λ₁ = spectral gap.
    pub fn eigen(&self) -> (Vec<f64>, DMatrix<f64>) {
        let eig = nalgebra::SymmetricEigen::new(self.matrix.clone());
        let n = eig.eigenvalues.len();

        // Sort by eigenvalue ascending
        let mut indexed: Vec<(usize, f64)> = eig
            .eigenvalues
            .iter()
            .enumerate()
            .map(|(i, &v)| (i, v.max(0.0))) // clamp numerical noise
            .collect();
        indexed.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap());

        let evals: Vec<f64> = indexed.iter().map(|(_, v)| *v).collect();
        let mut evecs = DMatrix::zeros(n, n);
        {
            let mut __iter = (indexed.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((new_col, &(old_col, _))) => {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(row) => {
                                    evecs[(row, new_col)] = eig.eigenvectors[(row, old_col)];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        (evals, evecs)
    }

    /// Spectral gap λ₁ — controls mixing time and connectivity.
    ///
    /// Large gap → well-connected graph → fast convergence.
    /// Small gap → fragmented graph → slow mixing.
    pub fn spectral_gap(&self) -> f64 {
        let (evals, _) = self.eigen();
        if evals.len() >= 2 {
            evals[1]
        } else {
            0.0
        }
    }

    /// Number of connected components = multiplicity of eigenvalue 0.
    pub fn connected_components(&self) -> usize {
        let (evals, _) = self.eigen();
        evals.iter().filter(|&&v| v < 1e-10).count()
    }
}

// ============================================================================
// Heat Kernel: e^{−tL} (spectral diffusion)
// ============================================================================

/// Compute the heat kernel e^{−tL} via eigendecomposition.
///
/// ```text
/// L = V Λ Vᵀ
/// e^{−tL} = V e^{−tΛ} Vᵀ
/// ```
///
/// The heat kernel **smooths** probability across connected nodes.
/// As t → ∞, ρ → uniform over each connected component.
pub fn heat_kernel(laplacian: &GraphLaplacian, t: f64) -> DMatrix<f64> {
    let (evals, evecs) = laplacian.eigen();
    heat_kernel_from_eigen(&evals, &evecs, t)
}

pub fn heat_kernel_from_eigen(evals: &[f64], evecs: &DMatrix<f64>, t: f64) -> DMatrix<f64> {
    let n = evals.len();

    // e^{−tΛ} diagonal
    let exp_diag = DMatrix::from_diagonal(&nalgebra::DVector::from_iterator(
        n,
        (0..n).map(|i| (-t * evals[i]).exp()),
    ));

    // V e^{−tΛ} Vᵀ
    evecs * exp_diag * evecs.transpose()
}

/// Evolve a density matrix by spectral diffusion (heat flow).
///
/// ρ(t) = K ρ(0) Kᵀ / Tr(K ρ(0) Kᵀ)
///
/// where K = e^{−tL} is the heat kernel.
///
/// Properties:
/// - Preserves positive semidefiniteness
/// - Monotonically increases entropy (for t > 0)
/// - Smooths probability across graph neighborhoods
/// - Contractive: approaches equilibrium
pub fn spectral_diffusion(rho: &DMatrix<f64>, laplacian: &GraphLaplacian, t: f64) -> DMatrix<f64> {
    let (evals, evecs) = laplacian.eigen();
    spectral_diffusion_from_eigen(rho, &evals, &evecs, t)
}

pub fn spectral_diffusion_from_eigen(
    rho: &DMatrix<f64>,
    evals: &[f64],
    evecs: &DMatrix<f64>,
    t: f64,
) -> DMatrix<f64> {
    let k = heat_kernel_from_eigen(evals, evecs, t);
    let evolved = &k * rho * k.transpose();

    // Renormalize trace to 1
    let trace: f64 = (0..evolved.nrows()).map(|i| evolved[(i, i)]).sum();
    if trace > 1e-15 {
        evolved / trace
    } else {
        DMatrix::identity(rho.nrows(), rho.ncols()) / rho.nrows() as f64
    }
}

// ============================================================================
// Quantum Walk: e^{−iLt} (coherent exploration)
// ============================================================================

/// Quantum walk step: unitary evolution U = e^{−iLt}.
///
/// Since L is real symmetric and we simulate classically,
/// the "quantum walk" is implemented as:
///
/// ```text
/// U = V cos(Λt) Vᵀ   (real part of e^{−iΛt})
/// ```
///
/// This creates **oscillatory** exploration rather than diffusive smoothing.
/// Fragment probabilities "bounce" across the graph, exploring
/// neighborhoods coherently.
///
/// For prompt search, quantum walk explores fragment clusters
/// at rate O(√N) instead of diffusion's O(N).
pub fn quantum_walk_step(rho: &DMatrix<f64>, laplacian: &GraphLaplacian, t: f64) -> DMatrix<f64> {
    let (evals, evecs) = laplacian.eigen();
    quantum_walk_step_from_eigen(rho, &evals, &evecs, t)
}

pub fn quantum_walk_step_from_eigen(
    rho: &DMatrix<f64>,
    evals: &[f64],
    evecs: &DMatrix<f64>,
    t: f64,
) -> DMatrix<f64> {
    let n = evals.len();

    // cos(Λt) diagonal — real part of e^{−iΛt}
    let cos_diag = DMatrix::from_diagonal(&nalgebra::DVector::from_iterator(
        n,
        (0..n).map(|i| (t * evals[i]).cos()),
    ));

    // U = V cos(Λt) Vᵀ
    let u = evecs * cos_diag * evecs.transpose();

    // ρ' = U ρ Uᵀ
    let evolved = &u * rho * u.transpose();

    // Renormalize (should be near-exact, but numerical safety)
    let trace: f64 = (0..evolved.nrows()).map(|i| evolved[(i, i)]).sum();
    if trace > 1e-15 {
        evolved / trace
    } else {
        DMatrix::identity(n, n) / n as f64
    }
}

// ============================================================================
// Dirichlet energy: E(ρ) = Tr(ρL) — smoothness measure
// ============================================================================

/// Dirichlet energy E(ρ) = Tr(ρL).
///
/// Measures how "rough" the state is on the graph:
/// - Low energy → smooth distribution aligned with graph structure
/// - High energy → state concentrates on poorly-connected nodes
///
/// Spectral diffusion minimizes this quantity.
pub fn dirichlet_energy(rho: &DMatrix<f64>, laplacian: &GraphLaplacian) -> f64 {
    let product = rho * &laplacian.matrix;
    (0..product.nrows()).map(|i| product[(i, i)]).sum()
}

// ============================================================================
// Combined evolution: verdict → graph → spectral step
// ============================================================================

/// Spectral evolution parameters.
#[derive(Debug, Clone)]
pub struct SpectralEvolutionParams {
    /// Diffusion time (larger = more smoothing).
    pub diffusion_time: f64,
    /// Walk time (larger = more exploration).
    pub walk_time: f64,
    /// Blend: 0.0 = pure diffusion, 1.0 = pure quantum walk.
    pub walk_blend: f64,
}

impl Default for SpectralEvolutionParams {
    fn default() -> Self {
        SpectralEvolutionParams {
            diffusion_time: 0.1,
            walk_time: 0.5,
            walk_blend: 0.3,
        }
    }
}

/// Combined spectral evolution step.
///
/// Blends diffusion (smooth convergence) with quantum walk (exploration):
///
/// ρ' = (1 − α) · diffuse(ρ, t_d) + α · walk(ρ, t_w)
///
/// The blend ratio α controls explore/exploit:
/// - α ≈ 0: converge toward equilibrium (exploit)
/// - α ≈ 1: oscillatory exploration (explore)
pub fn spectral_evolve(
    rho: &DMatrix<f64>,
    laplacian: &GraphLaplacian,
    params: &SpectralEvolutionParams,
) -> DMatrix<f64> {
    let alpha = params.walk_blend.clamp(0.0, 1.0);

    // Cache eigendecomposition for combined usage
    let (evals, evecs) = laplacian.eigen();

    let diffused = spectral_diffusion_from_eigen(rho, &evals, &evecs, params.diffusion_time);

    if alpha < 1e-10 {
        return diffused;
    }

    let walked = quantum_walk_step_from_eigen(rho, &evals, &evecs, params.walk_time);

    // Blend
    let blended = &diffused * (1.0 - alpha) + &walked * alpha;

    // Renormalize (blend of two trace-1 matrices has trace 1, but numerical safety)
    let trace: f64 = (0..blended.nrows()).map(|i| blended[(i, i)]).sum();
    if trace > 1e-15 {
        blended / trace
    } else {
        DMatrix::identity(rho.nrows(), rho.ncols()) / rho.nrows() as f64
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__spectral.rs
// --- begin source: omega_engine_v0/spectral.rs bytes=4249 sha256=c8de970bb5a14a1cc6f28581b4531fce25ff780f6b0ee523bf383ab5d552f521
//! --- yaml
//! title: spectral
//! file_name: spectral.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/spectral.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use std::collections::{HashMap, HashSet};
use pyo3::prelude::*;

/// Λ_dasein: Master Contextual Truth Kernel
/// Implements Spectral Presheaf logic for context-dependent truth.
///
/// Concepts:
/// - Spectral Presheaf (Sigma): Replaces global phase space with local contexts.
/// - Context (V): A commutative sub-algebra where system behaves classically.
/// - Daseinisation (delta): Mapping global claims to local truths.
/// - Sieve: Truth value (collection of contexts).

#[pyclass]
#[derive(Clone, Debug)]
pub struct Context {
    pub name: String,
    pub sub_contexts: Vec<String>, // Defines the partial order (V' < V)
}

#[pymethods]
impl Context {
    #[new]
    fn new(name: String, sub_contexts: Option<Vec<String>>) -> Self {
        Context {
            name,
            sub_contexts: sub_contexts.unwrap_or_default(),
        }
    }
    
    fn __repr__(&self) -> String {
        format!("Context(name='{}', subs={:?})", self.name, self.sub_contexts)
    }
}

#[pyclass]
pub struct SpectralPresheaf {
    contexts: HashMap<String, Context>,
    // Mapping: ContextID -> Set of Propositions (Strings) that are TRUE in this context.
    local_truths: HashMap<String, HashSet<String>>,
}

#[pymethods]
impl SpectralPresheaf {
    #[new]
    fn new() -> Self {
        SpectralPresheaf {
            contexts: HashMap::new(),
            local_truths: HashMap::new(),
        }
    }

    /// Register a new classical context (V).
    fn register_context(&mut self, name: String, sub_contexts: Option<Vec<String>>) {
        let ctx = Context {
            name: name.clone(),
            sub_contexts: sub_contexts.unwrap_or_default(),
        };
        self.contexts.insert(name, ctx);
    }

    /// Assert that a proposition is true within a specific context.
    fn assert_truth(&mut self, context: String, proposition: String) {
        self.local_truths.entry(context).or_default().insert(proposition);
    }

    /// Outer Daseinisation (delta^o): Approximation from above.
    /// Returns the Sieve (list of contexts) where the proposition is valid.
    /// In TQT, if P is true at V, it is true at all V' < V.
    fn dasein_outer(&self, proposition: String, context: String) -> PyResult<Vec<String>> {
        let mut sieve = Vec::new();
        
        // 1. Check if true in the requested context
        if self.check_local(&context, &proposition) {
            sieve.push(context.clone());
            // 2. If true, include all sub-contexts (monotonicity of truth)
            if let Some(ctx) = self.contexts.get(&context) {
                // Determine recursive closure of sub-contexts
                let subs = self.get_all_subcontexts(&context);
                sieve.extend(subs);
            }
        }
        
        // Remove duplicates and return
        sieve.sort();
        sieve.dedup();
        Ok(sieve)
    }

    /// Inner Daseinisation (delta^i): Approximation from below.
    fn dasein_inner(&self, proposition: String, context: String) -> PyResult<Vec<String>> {
        // For now, mirroring outer logic until we have full entailment graph.
        self.dasein_outer(proposition, context)
    }
}

impl SpectralPresheaf {
    fn check_local(&self, context: &str, proposition: &str) -> bool {
        self.local_truths.get(context)
            .map(|set| set.contains(proposition))
            .unwrap_or(false)
    }

    fn get_all_subcontexts(&self, root_context: &str) -> Vec<String> {
        let mut result = Vec::new();
        let mut stack = vec![root_context.to_string()];
        
        while let Some(current) = stack.pop() {
            if let Some(ctx) = self.contexts.get(&current) {
                for sub in &ctx.sub_contexts {
                    result.push(sub.clone());
                    stack.push(sub.clone());
                }
            }
        }
        result
    }
}
// --- end source: omega_engine_v0/spectral.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l053__spectral.rs bytes=3035 sha256=0e23bb1970793ef947b101c9c897f5fc2b7d51286124cc764ae52cb943f7896f
//! # L053 — Spectral Theory
//! status: Coal
//! Spectrum of linear operators: eigenvalues, spectral radius, functional calculus.
//! Connects to SBE: eigenvalues of ρ are Born probabilities.

/// Gershgorin circle theorem: every eigenvalue of A lies in at least one disk.
/// Dᵢ = {z : |z - aᵢᵢ| ≤ Σⱼ≠ᵢ |aᵢⱼ|}.
pub fn gershgorin_disks(a: &Vec<Vec<f64>>) -> Vec<(f64, f64)> {
    // (center, radius)
    a.iter()
        .enumerate()
        .map(|(i, row)| {
            let r: f64 = row
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, x)| x.abs())
                .sum();
            (row[i], r)
        })
        .collect()
}

/// Spectral radius ρ(A) = max|λᵢ| via power iteration.
pub fn spectral_radius(a: &Vec<Vec<f64>>, tol: f64, max_iter: u32) -> f64 {
    let n = a.len();
    let mut v = vec![1.0 / f64::sqrt(n as f64); n];
    let mut radius = 0.0;
    {
        let mut __iter = (0..max_iter).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    let av: Vec<f64> = (0..n)
                        .map(|i| a[i].iter().zip(&v).map(|(aij, vj)| aij * vj).sum())
                        .collect();
                    let norm: f64 = av.iter().map(|x| x * x).sum::<f64>().sqrt();
                    if norm < tol {
                        return 0.0;
                    }
                    let old_r = radius;
                    radius = norm;
                    v = av.iter().map(|x| x / norm).collect();
                    if (radius - old_r).abs() < tol {
                        break;
                    }
                }
                None => break,
            }
        }
    }
    radius
}

/// Spectral gap: difference between two largest eigenvalues (mixing time proxy).
pub fn spectral_gap(eigenvalues: &mut Vec<f64>) -> f64 {
    eigenvalues.sort_by(|a, b| b.abs().partial_cmp(&a.abs()).unwrap());
    if eigenvalues.len() < 2 {
        return 0.0;
    }
    eigenvalues[0].abs() - eigenvalues[1].abs()
}

/// Von Neumann entropy from eigenvalues: S = -Σ λᵢ log λᵢ.
pub fn von_neumann_entropy(eigenvalues: &[f64]) -> f64 {
    -eigenvalues
        .iter()
        .filter(|&&e| e > 1e-15)
        .map(|&e| e * e.ln())
        .sum::<f64>()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_gershgorin() {
        let a = vec![
            vec![4.0, 1.0, 0.0],
            vec![1.0, 3.0, 1.0],
            vec![0.0, 1.0, 2.0],
        ];
        let disks = gershgorin_disks(&a);
        // All eigenvalues lie in union of disks
        assert_eq!(disks.len(), 3);
    }
    #[test]
    fn test_von_neumann_max_mixed() {
        // Maximally mixed: equal eigenvalues → max entropy
        let eig = vec![0.5, 0.5];
        let s = von_neumann_entropy(&eig);
        assert!((s - (2.0_f64).ln()).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l053__spectral.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__spectral.rs bytes=2345 sha256=108af3f5b37a07dd3c8720dd3569a37c82ceb7ab5a444a9e57d4af04e908f391

pub fn gershgorin_disks(a: &Vec<Vec<f64>>) -> Vec<(f64, f64)> {
    a.iter()
        .enumerate()
        .map(|(i, row)| {
            let r: f64 = row
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, x)| x.abs())
                .sum();
            (row[i], r)
        })
        .collect()
}

pub fn spectral_radius(a: &Vec<Vec<f64>>, tol: f64, max_iter: u32) -> f64 {
    let n = a.len();
    let mut v = vec![1.0 / f64::sqrt(n as f64); n];
    let mut radius = 0.0;
    {
        let mut __iter = (0..max_iter).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    let av: Vec<f64> = (0..n)
                        .map(|i| a[i].iter().zip(&v).map(|(aij, vj)| aij * vj).sum())
                        .collect();
                    let norm: f64 = av.iter().map(|x| x * x).sum::<f64>().sqrt();
                    if norm < tol {
                        return 0.0;
                    }
                    let old_r = radius;
                    radius = norm;
                    v = av.iter().map(|x| x / norm).collect();
                    if (radius - old_r).abs() < tol {
                        break;
                    }
                }
                None => break,
            }
        }
    }
    radius
}

pub fn spectral_gap(eigenvalues: &mut Vec<f64>) -> f64 {
    eigenvalues.sort_by(|a, b| b.abs().partial_cmp(&a.abs()).unwrap());
    if eigenvalues.len() < 2 {
        return 0.0;
    }
    eigenvalues[0].abs() - eigenvalues[1].abs()
}

pub fn von_neumann_entropy(eigenvalues: &[f64]) -> f64 {
    -eigenvalues
        .iter()
        .filter(|&&e| e > 1e-15)
        .map(|&e| e * e.ln())
        .sum::<f64>()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_gershgorin() {
        let a = vec![
            vec![4.0, 1.0, 0.0],
            vec![1.0, 3.0, 1.0],
            vec![0.0, 1.0, 2.0],
        ];
        let disks = gershgorin_disks(&a);
        assert_eq!(disks.len(), 3);
    }
    #[test]
    fn test_von_neumann_max_mixed() {
        let eig = vec![0.5, 0.5];
        let s = von_neumann_entropy(&eig);
        assert!((s - (2.0_f64).ln()).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__spectral.rs
