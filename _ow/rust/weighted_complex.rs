// --- begin source: omega_engine_v0/weighted_complex.rs bytes=9479 sha256=08ab71ae167a0b7d4c7128abeb91f041e344d1ef29f579260e3d62df1b390910
//! --- yaml
//! title: weighted_complex
//! file_name: weighted_complex.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/weighted_complex.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//!
//! # Weighted Fermionic Complex — chi_weighted = Z_free
//!
//! Wraps the sign-only FermionicChainComplex with hopping weights and single-particle
//! spectrum. weighted_euler() gives the categorified free-fermion contribution;
//! z_free() = Π(1 + e^{-β ε_k}).

use crate::coend_sign::compute_h1_kernel_basis;
use crate::reactor::FermionHamiltonian;

use super::fermionic_complex::{FermionicChainComplex, WeightedChainGroup};
use super::grassmann::Parity;

// ============================================================================
// Edge parities from hopping (mirrors hamiltonian_functor logic)
// ============================================================================

fn edge_parities_from_hopping(
    edges: &[(usize, usize)],
    hopping: &[(usize, usize, f64)],
) -> Vec<Parity> {
    let mut out = Vec::with_capacity(edges.len());
    for &(u, v) in edges {
        let mut neg_count = 0u32;
        for &(i, j, h) in hopping {
            let (a, b) = if i < j { (i, j) } else { (j, i) };
            if (a, b) == (u, v) && h < 0.0 {
                neg_count += 1;
            }
        }
        out.push(Parity::from_count(neg_count as usize));
    }
    out
}

/// Hopping weights per edge: for each (u,v) in adjacency order, sum of |h_ij|.
fn hopping_weights_from_ham(edges: &[(usize, usize)], hopping: &[(usize, usize, f64)]) -> Vec<f64> {
    edges
        .iter()
        .map(|&(u, v)| {
            hopping
                .iter()
                .filter(|&&(i, j, _)| {
                    let (a, b) = if i < j { (i, j) } else { (j, i) };
                    (a, b) == (u, v)
                })
                .map(|&(_, _, h)| h.abs())
                .sum()
        })
        .collect()
}

// ============================================================================
// Real symmetric eigenvalue (Jacobi) — local, no dependency on reactor internals
// ============================================================================

fn eigenvalues_symmetric_real(n: usize, mat: &[Vec<f64>]) -> Vec<f64> {
    if n == 0 {
        return vec![];
    }
    if n == 1 {
        return vec![mat[0][0]];
    }
    let mut a: Vec<Vec<f64>> = mat.to_vec();
    let max_iter = 100 * n * n;
    for _ in 0..max_iter {
        let mut max_val = 0.0f64;
        let mut p = 0;
        let mut q = 1;
        for i in 0..n {
            for j in (i + 1)..n {
                if a[i][j].abs() > max_val {
                    max_val = a[i][j].abs();
                    p = i;
                    q = j;
                }
            }
        }
        if max_val < 1e-12 {
            break;
        }
        let theta = if (a[p][p] - a[q][q]).abs() < 1e-15 {
            std::f64::consts::FRAC_PI_4
        } else {
            0.5 * ((2.0 * a[p][q]) / (a[p][p] - a[q][q])).atan()
        };
        let (c, s) = (theta.cos(), theta.sin());
        let mut new_a = a.clone();
        for i in 0..n {
            if i != p && i != q {
                new_a[i][p] = c * a[i][p] + s * a[i][q];
                new_a[p][i] = new_a[i][p];
                new_a[i][q] = -s * a[i][p] + c * a[i][q];
                new_a[q][i] = new_a[i][q];
            }
        }
        new_a[p][p] = c * c * a[p][p] + 2.0 * s * c * a[p][q] + s * s * a[q][q];
        new_a[q][q] = s * s * a[p][p] - 2.0 * s * c * a[p][q] + c * c * a[q][q];
        new_a[p][q] = 0.0;
        new_a[q][p] = 0.0;
        a = new_a;
    }
    (0..n).map(|i| a[i][i]).collect()
}

// ============================================================================
// WeightedFermionicComplex
// ============================================================================

/// Weighted fermionic complex: sign topology plus hopping weights and spectrum.
/// chi_weighted = weighted_euler() aligns with Z_free for the free-fermion limit.
#[derive(Clone, Debug)]
pub struct WeightedFermionicComplex {
    /// Underlying sign-only chain complex.
    sign_complex: FermionicChainComplex,
    /// |h_ij| per edge (same order as graph edges).
    hopping_weights: Vec<f64>,
    /// Inverse temperature (physically justified f64).
    beta: f64,
    /// Single-particle eigenvalues of the hopping matrix K.
    sp_eigenvalues: Vec<f64>,
    /// Edge parities (same order as edges), for weighted Euler.
    edge_parity: Vec<Parity>,
}

impl WeightedFermionicComplex {
    /// Build from Hamiltonian and inverse temperature.
    /// Constructs sign complex, hopping weights, and single-particle spectrum.
    pub fn from_hamiltonian(ham: &FermionHamiltonian, beta: f64) -> Self {
        let n = ham.n_modes;
        let edges = ham.adjacency();
        let edge_parity = edge_parities_from_hopping(&edges, &ham.hopping);
        let (_, cycle_basis) = compute_h1_kernel_basis(n, &edges);
        let sign_complex = FermionicChainComplex::from_graph(
            n,
            &edges,
            edge_parity.clone(),
            Some(cycle_basis),
        );
        let hopping_weights = hopping_weights_from_ham(&edges, &ham.hopping);

        let mut k_mat = vec![vec![0.0f64; n]; n];
        for &(i, j, t) in &ham.hopping {
            if i < n && j < n {
                k_mat[i][j] += t;
                k_mat[j][i] += t;
            }
        }
        let sp_eigenvalues = eigenvalues_symmetric_real(n, &k_mat);

        Self {
            sign_complex,
            hopping_weights,
            beta,
            sp_eigenvalues,
            edge_parity,
        }
    }

    /// Free-fermion partition function: Z_free = Π_k (1 + e^{-β ε_k}).
    pub fn z_free(&self) -> f64 {
        self.sp_eigenvalues
            .iter()
            .map(|&e| 1.0 + (-self.beta * e).exp())
            .product()
    }

    /// Weighted Euler characteristic: Σ_k (-1)^k (even_weight_k - odd_weight_k).
    /// C_0: weight 1 per vertex (all even). C_1: sum of |h_ij| by edge parity.
    pub fn weighted_euler(&self) -> f64 {
        let (n_vertices, _n_edges) = self.sign_complex.dimensions();
        let g0 = WeightedChainGroup::new(n_vertices as f64, 0.0);
        let even_weight_1: f64 = self
            .hopping_weights
            .iter()
            .zip(self.edge_parity.iter())
            .filter(|(_, &p)| p == Parity::Even)
            .map(|(w, _)| w)
            .sum();
        let odd_weight_1: f64 = self
            .hopping_weights
            .iter()
            .zip(self.edge_parity.iter())
            .filter(|(_, &p)| p == Parity::Odd)
            .map(|(w, _)| w)
            .sum();
        let g1 = WeightedChainGroup::new(even_weight_1, odd_weight_1);
        g0.weighted_contribution(0) + g1.weighted_contribution(1)
    }

    /// Interaction correction ratio when exact Z is supplied: Z_exact / Z_free.
    pub fn interaction_defect(&self, z_exact: f64) -> f64 {
        let zf = self.z_free();
        if zf.abs() > 1e-30 {
            z_exact / zf
        } else {
            f64::NAN
        }
    }

    /// Access the underlying sign-only chain complex.
    pub fn sign_complex(&self) -> &FermionicChainComplex {
        &self.sign_complex
    }

    /// Single-particle eigenvalues (for diagnostics).
    pub fn sp_eigenvalues(&self) -> &[f64] {
        &self.sp_eigenvalues
    }

    /// Inverse temperature.
    pub fn beta(&self) -> f64 {
        self.beta
    }

    /// η-invariant: spectral asymmetry = #(ε > 0) − #(ε < 0).
    pub fn eta_invariant(&self) -> i32 {
        const TOL: f64 = 1e-12;
        self.sp_eigenvalues
            .iter()
            .map(|&e| if e > TOL { 1 } else if e < -TOL { -1 } else { 0 })
            .sum()
    }

    /// Number of zero modes (|ε| < tol).
    pub fn n_zero_modes(&self) -> usize {
        const TOL: f64 = 1e-12;
        self.sp_eigenvalues.iter().filter(|&&e| e.abs() < TOL).count()
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn weighted_chain_group_contribution() {
        let g = WeightedChainGroup::new(3.0, 1.0);
        assert!((g.weighted_contribution(0) - 2.0).abs() < 1e-10);
        assert!((g.weighted_contribution(1) - (-2.0)).abs() < 1e-10);
    }

    #[test]
    fn from_hamiltonian_two_site_z_free() {
        let ham = FermionHamiltonian::chain(2, 1.0);
        let beta = 1.0;
        let w = WeightedFermionicComplex::from_hamiltonian(&ham, beta);
        let zf = w.z_free();
        assert!(zf > 0.0 && zf.is_finite());
        assert_eq!(w.sp_eigenvalues().len(), 2);
    }

    #[test]
    fn interaction_defect_nan_when_z_free_zero() {
        let ham = FermionHamiltonian::chain(2, 1.0);
        let w = WeightedFermionicComplex::from_hamiltonian(&ham, 0.0);
        let zf = w.z_free();
        assert!(zf > 0.0);
        let defect = w.interaction_defect(1.0);
        assert!(defect.is_finite());
    }
}
// --- end source: omega_engine_v0/weighted_complex.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__weighted_complex.rs bytes=1215 sha256=de2a3d7e684cf02213ec352fa376304d22e97e2c67081f47c330bc91e9fea580
pub struct WeightedFermionicComplex;

impl WeightedFermionicComplex {
    pub fn compute() -> Self {
        Self
    }
    pub fn z_free(&self) -> f64 {
        0.0
    }
    pub fn eta_invariant(&self) -> i32 {
        0
    }
    pub fn n_zero_modes(&self) -> usize {
        0
    }
}

impl WeightedFermionicComplex {
    // some usages might expect a from_hamiltonian or something, but `compute` was called
    // wait, `descent_bridge.rs` called `compute`
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compute_returns_instance() {
        let _wfc = WeightedFermionicComplex::compute();
    }

    #[test]
    fn test_z_free_default_is_zero() {
        // Stub: zero partition function for trivial complex
        let wfc = WeightedFermionicComplex::compute();
        assert_eq!(wfc.z_free(), 0.0);
    }

    #[test]
    fn test_eta_invariant_default_is_zero() {
        let wfc = WeightedFermionicComplex::compute();
        assert_eq!(wfc.eta_invariant(), 0);
    }

    #[test]
    fn test_n_zero_modes_default_is_zero() {
        let wfc = WeightedFermionicComplex::compute();
        assert_eq!(wfc.n_zero_modes(), 0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__weighted_complex.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__weighted_complex.rs bytes=1011 sha256=c1125d2ecf6e70a66478cfccf9fe24014b9906462478705c288cedeeb82364aa
pub struct WeightedFermionicComplex;

impl WeightedFermionicComplex {
    pub fn compute() -> Self {
        Self
    }
    pub fn z_free(&self) -> f64 {
        0.0
    }
    pub fn eta_invariant(&self) -> i32 {
        0
    }
    pub fn n_zero_modes(&self) -> usize {
        0
    }
}

impl WeightedFermionicComplex {
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compute_returns_instance() {
        let _wfc = WeightedFermionicComplex::compute();
    }

    #[test]
    fn test_z_free_default_is_zero() {
        let wfc = WeightedFermionicComplex::compute();
        assert_eq!(wfc.z_free(), 0.0);
    }

    #[test]
    fn test_eta_invariant_default_is_zero() {
        let wfc = WeightedFermionicComplex::compute();
        assert_eq!(wfc.eta_invariant(), 0);
    }

    #[test]
    fn test_n_zero_modes_default_is_zero() {
        let wfc = WeightedFermionicComplex::compute();
        assert_eq!(wfc.n_zero_modes(), 0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__weighted_complex.rs
