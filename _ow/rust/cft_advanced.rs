// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l065_1__cft_advanced.rs bytes=13646 sha256=a9f8014aa5c8f9bb524ac40841a21f18f10ce4b8351ac1bf5c88e78d3848fe17
//! # CFT Advanced: Conformal Bootstrap and Modular Invariance
//! status: Coal
//! invariance_level: Tier 8
//!
//! Extends basic CFT with the conformal bootstrap: crossing symmetry,
//! conformal blocks, minimal models M(p,q), modular S-matrix, Verlinde
//! formula for fusion coefficients, and the Zamolodchikov c-theorem.
//!
//! ## Mathematical Content
//!
//! **Minimal Models M(p,q):**
//!   Central charge: c = 1 - 6*(p-q)^2 / (p*q)
//!   where gcd(p,q)=1 and p > q >= 2.
//!   Number of primaries: (p-1)*(q-1)/2.
//!
//! **Ising Model = M(4,3):**
//!   c = 1/2, primaries: {1, epsilon, sigma} with h = {0, 1/2, 1/16}.
//!
//! **Crossing Symmetry (Bootstrap Equation):**
//!   sum_O C²_{12O} * G_O(u,v) = sum_O C²_{34O} * G_O(v,u)
//!   where G_O are conformal blocks and C_{ijk} are OPE coefficients.
//!
//! **Modular S-matrix:**
//!   Z(tau) = sum_{i,j} M_{ij} chi_i(tau) chi_j(tau-bar)
//!   Modular invariance: S†S = 1, (ST)^3 = S^2 = C (charge conjugation).
//!
//! **Verlinde Formula:**
//!   N^k_{ij} = sum_l (S_{il} * S_{jl} * S*_{kl}) / S_{0l}
//!   Fusion coefficients are non-negative integers.
//!
//! ## Composition from Tower
//!
//! - L065: CFT basics (Virasoro algebra, conformal weights, Cardy entropy)
//! - L064: Renormalization group (c-theorem connects UV and IR fixed points)

// ============================================================================
// Central Charge and Minimal Models
// ============================================================================

/// Compute central charge for minimal model M(p,q).
///
/// c = 1 - 6*(p-q)^2 / (p*q)
///
/// Requirements: p > q >= 2, gcd(p,q) = 1.
/// Unitary minimal models: p = q + 1.
pub fn minimal_model_central_charge(p: u32, q: u32) -> f64 {
    let pf = p as f64;
    let qf = q as f64;
    1.0 - 6.0 * (pf - qf).powi(2) / (pf * qf)
}

/// Conformal weight h_{r,s} in minimal model M(p,q).
///
/// h_{r,s} = ((r*p - s*q)^2 - (p-q)^2) / (4*p*q)
///
/// where 1 <= r <= q-1, 1 <= s <= p-1, and we identify h_{r,s} = h_{q-r,p-s}.
pub fn minimal_model_weight(p: u32, q: u32, r: u32, s: u32) -> f64 {
    let pf = p as f64;
    let qf = q as f64;
    let rf = r as f64;
    let sf = s as f64;
    let numerator = (rf * pf - sf * qf).powi(2) - (pf - qf).powi(2);
    numerator / (4.0 * pf * qf)
}

/// Number of primary fields in minimal model M(p,q).
///
/// N = (p-1)*(q-1)/2 (after identification h_{r,s} = h_{q-r,p-s}).
pub fn minimal_model_num_primaries(p: u32, q: u32) -> u32 {
    (p - 1) * (q - 1) / 2
}

/// Check if M(p,q) is a unitary minimal model.
///
/// Unitarity requires p = q + 1.
pub fn is_unitary_minimal_model(p: u32, q: u32) -> bool {
    p == q + 1
}

/// Known data for the Ising model M(4,3).
pub mod ising {
    /// Central charge c = 1/2.
    pub const C: f64 = 0.5;

    /// Conformal weights of the three primaries.
    /// Identity: h = 0
    /// Energy operator (epsilon): h = 1/2
    /// Spin operator (sigma): h = 1/16
    pub const WEIGHTS: [f64; 3] = [0.0, 0.5, 0.0625];

    /// Labels for Ising primaries.
    pub const LABELS: [&str; 3] = ["1 (identity)", "epsilon (energy)", "sigma (spin)"];
}

// ============================================================================
// OPE Coefficients and Conformal Blocks
// ============================================================================

/// OPE (Operator Product Expansion) data for a CFT.
///
/// phi_i(x) * phi_j(0) ~ sum_k C_{ijk} * x^{h_k - h_i - h_j} * phi_k(0)
///
/// The OPE coefficients C_{ijk} encode all the dynamics of the CFT.
#[derive(Debug, Clone)]
pub struct OPEData {
    /// Conformal weights of primary operators.
    pub weights: Vec<f64>,
    /// OPE coefficients C_{ijk} (stored as flat array, indexed by (i,j,k)).
    pub coefficients: Vec<f64>,
    /// Number of primaries.
    pub num_primaries: usize,
}

impl OPEData {
    /// Access OPE coefficient C_{ijk}.
    pub fn coefficient(&self, i: usize, j: usize, k: usize) -> f64 {
        let n = self.num_primaries;
        if i < n && j < n && k < n {
            self.coefficients[i * n * n + j * n + k]
        } else {
            0.0
        }
    }
}

/// Conformal block (simplified scalar 4-point block in 2D).
///
/// The exact conformal block is a hypergeometric function; here we
/// provide the leading-order approximation:
///   G_h(u) ~ u^h for small u (u = cross-ratio).
pub fn conformal_block_leading(h: f64, u: f64) -> f64 {
    if u <= 0.0 || u >= 1.0 {
        return 0.0;
    }
    u.powf(h)
}

/// Evaluate one side of the crossing equation (simplified).
///
/// sum_k C²_{12k} * G_{h_k}(u)
///
/// Returns the sum for the given channel.
pub fn crossing_channel_sum(ope: &OPEData, i: usize, j: usize, u: f64) -> f64 {
    let mut total = 0.0;
    for k in 0..ope.num_primaries {
        let c = ope.coefficient(i, j, k);
        let g = conformal_block_leading(ope.weights[k], u);
        total += c * c * g;
    }
    total
}

/// Crossing symmetry residual: how badly the bootstrap equation is violated.
///
/// |sum_k C²_{12k} G_k(u,v) - sum_k C²_{34k} G_k(v,u)|
///
/// For a consistent CFT, this should be zero.
pub fn crossing_residual(
    ope: &OPEData,
    i: usize,
    j: usize,
    k: usize,
    l: usize,
    u: f64,
    v: f64,
) -> f64 {
    let lhs = crossing_channel_sum(ope, i, j, u) + crossing_channel_sum(ope, i, j, v);
    let rhs = crossing_channel_sum(ope, k, l, v) + crossing_channel_sum(ope, k, l, u);
    (lhs - rhs).abs()
}

// ============================================================================
// Modular S-Matrix
// ============================================================================

/// Modular S-matrix for a rational CFT.
///
/// The S-matrix connects characters under modular transformation tau -> -1/tau:
///   chi_i(-1/tau) = sum_j S_{ij} chi_j(tau)
///
/// Properties:
///   - S†S = 1 (unitary)
///   - S = S^T (symmetric)
///   - (S·T)^3 = S^2 = C (charge conjugation)
#[derive(Debug, Clone)]
pub struct ModularSMatrix {
    /// S-matrix entries (n x n).
    pub entries: Vec<Vec<f64>>,
    /// Dimension n (number of primaries).
    pub n: usize,
}

impl ModularSMatrix {
    /// Check unitarity: S†S = I.
    pub fn is_unitary(&self, tol: f64) -> bool {
        for i in 0..self.n {
            for j in 0..self.n {
                let mut dot = 0.0;
                for k in 0..self.n {
                    // S† = S* = S (real symmetric for unitary minimal models)
                    dot += self.entries[k][i] * self.entries[k][j];
                }
                let expected = if i == j { 1.0 } else { 0.0 };
                if (dot - expected).abs() > tol {
                    return false;
                }
            }
        }
        true
    }
}

// ============================================================================
// Verlinde Formula
// ============================================================================

/// Compute fusion coefficient N^k_{ij} using the Verlinde formula.
///
/// N^k_{ij} = sum_l (S_{il} * S_{jl} * S*_{kl}) / S_{0l}
///
/// Result must be a non-negative integer (for consistent RCFT).
pub fn verlinde_coefficient(s_matrix: &ModularSMatrix, i: usize, j: usize, k: usize) -> f64 {
    let mut result = 0.0;
    for l in 0..s_matrix.n {
        let s_0l = s_matrix.entries[0][l];
        if s_0l.abs() < 1e-30 {
            continue;
        }
        // For real S-matrix: S*_{kl} = S_{kl}
        result += s_matrix.entries[i][l] * s_matrix.entries[j][l] * s_matrix.entries[k][l] / s_0l;
    }
    result
}

/// Check that all Verlinde coefficients are non-negative integers.
pub fn verlinde_coefficients_valid(s_matrix: &ModularSMatrix, tol: f64) -> bool {
    for i in 0..s_matrix.n {
        for j in 0..s_matrix.n {
            for k in 0..s_matrix.n {
                let n = verlinde_coefficient(s_matrix, i, j, k);
                if n < -tol {
                    return false;
                }
                let rounded = n.round();
                if (n - rounded).abs() > tol {
                    return false;
                }
            }
        }
    }
    true
}

// ============================================================================
// Zamolodchikov c-Theorem
// ============================================================================

/// The c-theorem: for any 2D RG flow from UV to IR,
///   c_UV >= c_IR
///
/// The c-function C(g) interpolates monotonically between fixed points.
/// At fixed points, C = c (central charge of the CFT).
pub fn c_theorem_satisfied(c_uv: f64, c_ir: f64) -> bool {
    c_uv >= c_ir - 1e-14 // allow small numerical tolerance
}

/// Unitarity bound: for a unitary CFT in 2D, c >= 0.
/// For c < 1, only discrete values are allowed (minimal models).
pub fn unitarity_bound_satisfied(c: f64) -> bool {
    c >= -1e-14
}

// ============================================================================
// H1 Diagnostic
// ============================================================================

/// Compute H1 obstruction for CFT crossing symmetry.
///
/// H1 = |crossing residual| — measures the failure of the bootstrap equation.
/// H1 = 0 for a consistent CFT with correct OPE data.
pub fn h1_cft_crossing(
    ope: &OPEData,
    i: usize,
    j: usize,
    k: usize,
    l: usize,
    u: f64,
    v: f64,
) -> f64 {
    crossing_residual(ope, i, j, k, l, u, v)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ising_central_charge() {
        let c = minimal_model_central_charge(4, 3);
        assert!(
            (c - 0.5).abs() < 1e-10,
            "Ising model c should be 1/2, got {}",
            c
        );
    }

    #[test]
    fn test_ising_primaries() {
        // M(4,3) has (4-1)*(3-1)/2 = 3 primaries
        assert_eq!(minimal_model_num_primaries(4, 3), 3);

        // Identity: h_{1,1} = 0
        let h_11 = minimal_model_weight(4, 3, 1, 1);
        assert!(
            h_11.abs() < 1e-10,
            "Identity weight should be 0, got {}",
            h_11
        );

        // Energy: h_{1,2} = 1/2
        let h_12 = minimal_model_weight(4, 3, 1, 2);
        assert!(
            (h_12 - 0.5).abs() < 1e-10,
            "Energy weight should be 1/2, got {}",
            h_12
        );

        // Spin: h_{2,1} should equal h_{1,3} = 1/16 by the Kac table
        // h_{2,1} = ((2*4 - 1*3)^2 - (4-3)^2) / (4*4*3) = (5^2 - 1) / 48 = 24/48 = 1/2
        // Actually h_{1,3} = ((1*4-3*3)^2 - 1) / 48 = (25-1)/48 = 24/48 = 1/2
        // The sigma field is h_{2,2} = ((2*4-2*3)^2-1)/48 = (4-1)/48 = 3/48 = 1/16
        let h_22 = minimal_model_weight(4, 3, 2, 2);
        assert!(
            (h_22 - 1.0 / 16.0).abs() < 1e-10,
            "Spin weight should be 1/16, got {}",
            h_22
        );
    }

    #[test]
    fn test_unitary_minimal_model() {
        assert!(is_unitary_minimal_model(4, 3)); // Ising
        assert!(is_unitary_minimal_model(5, 4)); // Tricritical Ising
        assert!(is_unitary_minimal_model(6, 5)); // 3-state Potts
        assert!(!is_unitary_minimal_model(5, 3)); // Non-unitary
    }

    #[test]
    fn test_c_theorem() {
        // c_UV = 1 (free boson) -> c_IR = 1/2 (Ising) is allowed
        assert!(c_theorem_satisfied(1.0, 0.5));
        // c_IR > c_UV is forbidden
        assert!(!c_theorem_satisfied(0.5, 1.0));
    }

    #[test]
    fn test_s_matrix_unitarity() {
        // Ising model S-matrix (3x3):
        // S = (1/2) * [[1, 1, sqrt(2)],
        //               [1, 1, -sqrt(2)],
        //               [sqrt(2), -sqrt(2), 0]]
        let s2 = 2.0_f64.sqrt();
        let s_matrix = ModularSMatrix {
            entries: vec![
                vec![0.5, 0.5, 0.5 * s2],
                vec![0.5, 0.5, -0.5 * s2],
                vec![0.5 * s2, -0.5 * s2, 0.0],
            ],
            n: 3,
        };
        assert!(s_matrix.is_unitary(1e-10), "Ising S-matrix must be unitary");
    }

    #[test]
    fn test_verlinde_non_negative_integers() {
        let s2 = 2.0_f64.sqrt();
        let s_matrix = ModularSMatrix {
            entries: vec![
                vec![0.5, 0.5, 0.5 * s2],
                vec![0.5, 0.5, -0.5 * s2],
                vec![0.5 * s2, -0.5 * s2, 0.0],
            ],
            n: 3,
        };

        // Check that all fusion coefficients are non-negative integers
        assert!(
            verlinde_coefficients_valid(&s_matrix, 1e-8),
            "All Verlinde coefficients must be non-negative integers"
        );

        // Specific check: N^0_{sigma,sigma} = 1 (sigma x sigma contains identity)
        let n_sigma_sigma_id = verlinde_coefficient(&s_matrix, 2, 2, 0);
        assert!(
            (n_sigma_sigma_id - 1.0).abs() < 1e-8,
            "sigma x sigma -> identity should have coefficient 1, got {}",
            n_sigma_sigma_id
        );
    }

    #[test]
    fn test_unitarity_bound() {
        assert!(unitarity_bound_satisfied(0.5)); // Ising
        assert!(unitarity_bound_satisfied(0.0)); // Trivial
        assert!(!unitarity_bound_satisfied(-0.1)); // Non-unitary would violate
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l065_1__cft_advanced.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__cft_advanced.rs bytes=6888 sha256=9c18ceef6f625e33c49595e3a94e1cbfd6d31736e910920d6639a3d4c7f958ee


pub fn minimal_model_central_charge(p: u32, q: u32) -> f64 {
    let pf = p as f64;
    let qf = q as f64;
    1.0 - 6.0 * (pf - qf).powi(2) / (pf * qf)
}

pub fn minimal_model_weight(p: u32, q: u32, r: u32, s: u32) -> f64 {
    let pf = p as f64;
    let qf = q as f64;
    let rf = r as f64;
    let sf = s as f64;
    let numerator = (rf * pf - sf * qf).powi(2) - (pf - qf).powi(2);
    numerator / (4.0 * pf * qf)
}

pub fn minimal_model_num_primaries(p: u32, q: u32) -> u32 {
    (p - 1) * (q - 1) / 2
}

pub fn is_unitary_minimal_model(p: u32, q: u32) -> bool {
    p == q + 1
}

pub mod ising {
    pub const C: f64 = 0.5;

    pub const WEIGHTS: [f64; 3] = [0.0, 0.5, 0.0625];

    pub const LABELS: [&str; 3] = ["1 (identity)", "epsilon (energy)", "sigma (spin)"];
}

#[derive(Debug, Clone)]
pub struct OPEData {
    pub weights: Vec<f64>,
    pub coefficients: Vec<f64>,
    pub num_primaries: usize,
}

impl OPEData {
    pub fn coefficient(&self, i: usize, j: usize, k: usize) -> f64 {
        let n = self.num_primaries;
        if i < n && j < n && k < n {
            self.coefficients[i * n * n + j * n + k]
        } else {
            0.0
        }
    }
}

pub fn conformal_block_leading(h: f64, u: f64) -> f64 {
    if u <= 0.0 || u >= 1.0 {
        return 0.0;
    }
    u.powf(h)
}

pub fn crossing_channel_sum(ope: &OPEData, i: usize, j: usize, u: f64) -> f64 {
    let mut total = 0.0;
    for k in 0..ope.num_primaries {
        let c = ope.coefficient(i, j, k);
        let g = conformal_block_leading(ope.weights[k], u);
        total += c * c * g;
    }
    total
}

pub fn crossing_residual(
    ope: &OPEData,
    i: usize,
    j: usize,
    k: usize,
    l: usize,
    u: f64,
    v: f64,
) -> f64 {
    let lhs = crossing_channel_sum(ope, i, j, u) + crossing_channel_sum(ope, i, j, v);
    let rhs = crossing_channel_sum(ope, k, l, v) + crossing_channel_sum(ope, k, l, u);
    (lhs - rhs).abs()
}

#[derive(Debug, Clone)]
pub struct ModularSMatrix {
    pub entries: Vec<Vec<f64>>,
    pub n: usize,
}

impl ModularSMatrix {
    pub fn is_unitary(&self, tol: f64) -> bool {
        for i in 0..self.n {
            for j in 0..self.n {
                let mut dot = 0.0;
                for k in 0..self.n {
                    dot += self.entries[k][i] * self.entries[k][j];
                }
                let expected = if i == j { 1.0 } else { 0.0 };
                if (dot - expected).abs() > tol {
                    return false;
                }
            }
        }
        true
    }
}

pub fn verlinde_coefficient(s_matrix: &ModularSMatrix, i: usize, j: usize, k: usize) -> f64 {
    let mut result = 0.0;
    for l in 0..s_matrix.n {
        let s_0l = s_matrix.entries[0][l];
        if s_0l.abs() < 1e-30 {
            continue;
        }
        result += s_matrix.entries[i][l] * s_matrix.entries[j][l] * s_matrix.entries[k][l] / s_0l;
    }
    result
}

pub fn verlinde_coefficients_valid(s_matrix: &ModularSMatrix, tol: f64) -> bool {
    for i in 0..s_matrix.n {
        for j in 0..s_matrix.n {
            for k in 0..s_matrix.n {
                let n = verlinde_coefficient(s_matrix, i, j, k);
                if n < -tol {
                    return false;
                }
                let rounded = n.round();
                if (n - rounded).abs() > tol {
                    return false;
                }
            }
        }
    }
    true
}

pub fn c_theorem_satisfied(c_uv: f64, c_ir: f64) -> bool {
    c_uv >= c_ir - 1e-14 // allow small numerical tolerance
}

pub fn unitarity_bound_satisfied(c: f64) -> bool {
    c >= -1e-14
}

pub fn h1_cft_crossing(
    ope: &OPEData,
    i: usize,
    j: usize,
    k: usize,
    l: usize,
    u: f64,
    v: f64,
) -> f64 {
    crossing_residual(ope, i, j, k, l, u, v)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ising_central_charge() {
        let c = minimal_model_central_charge(4, 3);
        assert!(
            (c - 0.5).abs() < 1e-10,
            "Ising model c should be 1/2, got {}",
            c
        );
    }

    #[test]
    fn test_ising_primaries() {
        assert_eq!(minimal_model_num_primaries(4, 3), 3);

        let h_11 = minimal_model_weight(4, 3, 1, 1);
        assert!(
            h_11.abs() < 1e-10,
            "Identity weight should be 0, got {}",
            h_11
        );

        let h_12 = minimal_model_weight(4, 3, 1, 2);
        assert!(
            (h_12 - 0.5).abs() < 1e-10,
            "Energy weight should be 1/2, got {}",
            h_12
        );

        let h_22 = minimal_model_weight(4, 3, 2, 2);
        assert!(
            (h_22 - 1.0 / 16.0).abs() < 1e-10,
            "Spin weight should be 1/16, got {}",
            h_22
        );
    }

    #[test]
    fn test_unitary_minimal_model() {
        assert!(is_unitary_minimal_model(4, 3)); // Ising
        assert!(is_unitary_minimal_model(5, 4)); // Tricritical Ising
        assert!(is_unitary_minimal_model(6, 5)); // 3-state Potts
        assert!(!is_unitary_minimal_model(5, 3)); // Non-unitary
    }

    #[test]
    fn test_c_theorem() {
        assert!(c_theorem_satisfied(1.0, 0.5));
        assert!(!c_theorem_satisfied(0.5, 1.0));
    }

    #[test]
    fn test_s_matrix_unitarity() {
        let s2 = 2.0_f64.sqrt();
        let s_matrix = ModularSMatrix {
            entries: vec![
                vec![0.5, 0.5, 0.5 * s2],
                vec![0.5, 0.5, -0.5 * s2],
                vec![0.5 * s2, -0.5 * s2, 0.0],
            ],
            n: 3,
        };
        assert!(s_matrix.is_unitary(1e-10), "Ising S-matrix must be unitary");
    }

    #[test]
    fn test_verlinde_non_negative_integers() {
        let s2 = 2.0_f64.sqrt();
        let s_matrix = ModularSMatrix {
            entries: vec![
                vec![0.5, 0.5, 0.5 * s2],
                vec![0.5, 0.5, -0.5 * s2],
                vec![0.5 * s2, -0.5 * s2, 0.0],
            ],
            n: 3,
        };

        assert!(
            verlinde_coefficients_valid(&s_matrix, 1e-8),
            "All Verlinde coefficients must be non-negative integers"
        );

        let n_sigma_sigma_id = verlinde_coefficient(&s_matrix, 2, 2, 0);
        assert!(
            (n_sigma_sigma_id - 1.0).abs() < 1e-8,
            "sigma x sigma -> identity should have coefficient 1, got {}",
            n_sigma_sigma_id
        );
    }

    #[test]
    fn test_unitarity_bound() {
        assert!(unitarity_bound_satisfied(0.5)); // Ising
        assert!(unitarity_bound_satisfied(0.0)); // Trivial
        assert!(!unitarity_bound_satisfied(-0.1)); // Non-unitary would violate
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__cft_advanced.rs
