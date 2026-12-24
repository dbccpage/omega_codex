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
