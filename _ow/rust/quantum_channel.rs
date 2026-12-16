//! Quantum Channel — Kraus-like operator model for reasoning step transitions.
//!
//! Models CoT steps as PSD-preserving stochastic linear operators:
//!   ρ_{t+1} = Σ K_i ρ_t K_iᵀ  (real-valued, transpose, NOT conjugate transpose)
//!
//! This is NOT a true CPTP quantum channel — it uses real-valued Kraus
//! operators with transpose instead of Hermitian adjoint, and applies
//! post-hoc symmetrization + trace renormalization.
//!
//! CORRECT CLASSIFICATION: quantum-inspired linear operator system.
//! Each channel captures a single reasoning transition ρ_t → ρ_{t+1}.

use crate::obstruction_engine::constants::numeric_constants::EPSILON_QUANTUM_EIGEN;
use crate::obstruction_engine::types::quip::quantum_types::DensityMatrix;
use nalgebra::{DMatrix, DVector};

/// A quantum channel defined by a set of Kraus operators.
pub struct QuantumChannel {
    kraus_ops: Vec<DMatrix<f64>>,
}

impl QuantumChannel {
    /// Construct a rank-1 channel from a single state transition |ψ_t⟩ → |ψ_{t+1}⟩.
    /// The resulting channel maps ρ_t toward ρ_{t+1} = |ψ_{t+1}⟩⟨ψ_{t+1}|.
    pub fn from_transition(psi_t: &[f64], psi_next: &[f64]) -> Option<Self> {
        if psi_t.len() != psi_next.len() || psi_t.is_empty() {
            return None;
        }
        let dim = psi_t.len();
        let v_t = DVector::from_vec(psi_t.to_vec());
        let v_next = DVector::from_vec(psi_next.to_vec());

        let norm_t = v_t.dot(&v_t).sqrt();
        let norm_next = v_next.dot(&v_next).sqrt();

        if norm_t < EPSILON_QUANTUM_EIGEN || norm_next < EPSILON_QUANTUM_EIGEN {
            return None;
        }

        let psi_t_n = &v_t / norm_t;
        let psi_next_n = &v_next / norm_next;

        // K = |ψ_next⟩⟨ψ_t| — rank-1 Kraus operator
        let k = &psi_next_n * psi_t_n.transpose();

        // Compute K†K to check/normalize trace preservation
        let ktk = k.transpose() * &k;
        let ktk_trace = ktk.trace();

        let normalized_k = if ktk_trace > EPSILON_QUANTUM_EIGEN {
            k / ktk_trace.sqrt()
        } else {
            DMatrix::identity(dim, dim) / (dim as f64).sqrt()
        };

        Some(Self {
            kraus_ops: vec![normalized_k],
        })
    }

    /// Construct an identity (do-nothing) channel.
    pub fn identity(dim: usize) -> Self {
        Self {
            kraus_ops: vec![DMatrix::identity(dim, dim)],
        }
    }

    /// Construct a depolarizing channel: ρ → (1-p)ρ + p·I/d.
    /// Models noise / information loss during a reasoning step.
    pub fn depolarizing(dim: usize, noise_level: f64) -> Self {
        let p = noise_level.clamp(0.0, 1.0);
        let coherent_weight = (1.0 - p).sqrt();
        let noise_weight = (p / dim as f64).sqrt();

        let mut ops = Vec::with_capacity(1 + dim * dim);

        // Coherent part: √(1-p) · I
        ops.push(DMatrix::identity(dim, dim) * coherent_weight);

        // Depolarizing part: √(p/d²) · E_{ij} for each basis element
        for i in 0..dim {
            for j in 0..dim {
                let mut e = DMatrix::zeros(dim, dim);
                e[(i, j)] = noise_weight;
                ops.push(e);
            }
        }

        Self { kraus_ops: ops }
    }

    /// Apply the channel to a density matrix: ρ' = Σ K_i ρ K_i^T.
    /// Result is symmetrized and trace-normalized.
    pub fn apply(&self, rho: &DensityMatrix) -> DensityMatrix {
        let dim = rho.rho.nrows();
        let mut evolved = DMatrix::zeros(dim, dim);

        for k in &self.kraus_ops {
            if k.nrows() != dim || k.ncols() != dim {
                continue;
            }
            evolved += k * &rho.rho * k.transpose();
        }

        // Symmetrize
        evolved = (&evolved + evolved.transpose()) * 0.5;

        // Normalize trace
        let trace = evolved.trace();
        if trace > EPSILON_QUANTUM_EIGEN {
            evolved /= trace;
        } else {
            evolved = DMatrix::identity(dim, dim) / dim as f64;
        }

        DensityMatrix { rho: evolved }
    }

    /// Check approximate trace preservation: Σ K_i^T K_i ≈ I.
    pub fn is_trace_preserving(&self, tolerance: f64) -> bool {
        if self.kraus_ops.is_empty() {
            return false;
        }
        let dim = self.kraus_ops[0].nrows();
        let mut sum_ktk = DMatrix::zeros(dim, dim);

        for k in &self.kraus_ops {
            sum_ktk += k.transpose() * k;
        }

        let identity = DMatrix::identity(dim, dim);
        let diff = &sum_ktk - &identity;
        let max_entry = diff.iter().map(|x| x.abs()).fold(0.0_f64, f64::max);
        max_entry < tolerance
    }

    /// Number of Kraus operators in this channel.
    pub fn rank(&self) -> usize {
        self.kraus_ops.len()
    }
}

/// State annotated with topological obstruction scalars, representing
/// a candidate distribution over reasoning repairs.
pub struct ObstructionAnnotatedState {
    pub rho: DensityMatrix,
    pub phi1: f64,
    pub gamma2: f64,
    pub xi: f64,
    pub entropy: f64,
    pub purity: f64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AcceptDecision {
    AcceptPhi,
    AcceptGamma,
    AcceptXi,
    Reject,
}

/// Evaluator supremacy: Accept or reject a quantum layer proposal
/// strictly based on topological obstruction descent.
pub fn lexicographic_accept(
    old: &ObstructionAnnotatedState,
    new: &ObstructionAnnotatedState,
    rcl_max: f64,
    eps: f64,
) -> AcceptDecision {
    // R_cl uses eps-smoothed division to avoid discontinuity at φ₁→0.
    // Without smoothing, phi1→0 causes R_cl to jump to 0 artificially,
    // biasing acceptance toward low-φ₁ states.
    let old_rcl = old.gamma2 / (old.phi1 + eps);
    let new_rcl = new.gamma2 / (new.phi1 + eps);

    if new_rcl > rcl_max {
        return AcceptDecision::Reject;
    }

    if new.phi1 < old.phi1 - eps {
        return AcceptDecision::AcceptPhi;
    }

    if (new.phi1 - old.phi1).abs() <= eps && new.gamma2 < old.gamma2 - eps {
        return AcceptDecision::AcceptGamma;
    }

    if (new.phi1 - old.phi1).abs() <= eps
        && (new.gamma2 - old.gamma2).abs() <= eps
        && new.xi < old.xi - eps
    {
        return AcceptDecision::AcceptXi;
    }

    AcceptDecision::Reject
}

// ============================================================================
// Operator Constraint — pre-filter K before application
// ============================================================================

/// Parameters for constraining operator proposals via obstruction structure.
///
/// Instead of applying K freely and filtering after the fact,
/// this enables rejecting operator proposals BEFORE application
/// based on predicted obstruction behavior.
///
/// ALGEBRAIC STATUS:
///   - PROVEN: sign flips and local variation are explicitly controlled.
///   - MODELING ASSUMPTION: fewer sign flips → better reasoning traces.
///   - NOT PROVEN: that constraining operators improves training outcomes.
#[derive(Debug, Clone)]
pub struct OperatorConstraintParams {
    /// Maximum allowed sign-flip penalty (0.0 = no flips, 1.0 = allow one flip)
    pub max_flip_penalty: f64,
    /// Maximum allowed local variation |a_pred - a_prev|
    pub max_local_variation: f64,
}

impl Default for OperatorConstraintParams {
    fn default() -> Self {
        Self {
            max_flip_penalty: 1.0,    // soft default: allow one flip
            max_local_variation: 0.8, // allow moderate structural changes
        }
    }
}

/// Predict the obstruction coordinate for a candidate next state.
///
/// Uses the v2/v3 skip-step similarity + entropy sign to predict
/// what a[t] would be if we applied the operator.
pub fn predict_obstruction(
    rho_prev: &crate::obstruction_engine::types::quip::quantum_types::DensityMatrix,
    rho_curr: &crate::obstruction_engine::types::quip::quantum_types::DensityMatrix,
    rho_candidate: &crate::obstruction_engine::types::quip::quantum_types::DensityMatrix,
) -> f64 {
    use crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine;

    let f_local = QuantumDensityEngine::hs_fidelity(rho_curr, rho_candidate);
    let f_skip = QuantumDensityEngine::hs_fidelity(rho_prev, rho_candidate);

    let magnitude = 0.6 * (1.0 - f_local) + 0.4 * (1.0 - f_skip);

    let dim = rho_curr.rho.nrows() as f64;
    let log_dim = dim.ln().max(1e-12);
    let s_curr = QuantumDensityEngine::von_neumann_entropy(rho_curr) / log_dim;
    let s_cand = QuantumDensityEngine::von_neumann_entropy(rho_candidate) / log_dim;
    let delta_s = s_cand - s_curr;

    if delta_s.abs() < 1e-8 {
        magnitude
    } else {
        (magnitude * delta_s.signum()).clamp(-1.0, 1.0)
    }
}

/// Check whether an operator proposal satisfies obstruction constraints.
///
/// Evaluates the candidate next state against the current trace history
/// to determine if applying the operator would introduce undesirable
/// structural artifacts (sign flips, excessive variation).
///
/// This is a SOFT constraint — use penalty thresholds to tune strictness.
pub fn allow_operator(
    rho_prev: &crate::obstruction_engine::types::quip::quantum_types::DensityMatrix,
    rho_curr: &crate::obstruction_engine::types::quip::quantum_types::DensityMatrix,
    rho_candidate: &crate::obstruction_engine::types::quip::quantum_types::DensityMatrix,
    prev_a: f64,
    params: &OperatorConstraintParams,
) -> bool {
    let a_pred = predict_obstruction(rho_prev, rho_curr, rho_candidate);

    // Sign flip penalty: 1.0 if direction reversal, 0.0 otherwise
    let flip = if prev_a.signum() != a_pred.signum() && prev_a.abs() > 1e-12 && a_pred.abs() > 1e-12
    {
        1.0
    } else {
        0.0
    };

    let variation = (a_pred - prev_a).abs();

    flip <= params.max_flip_penalty && variation <= params.max_local_variation
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_channel_preserves_state() {
        let ch = QuantumChannel::identity(3);
        let states = vec![vec![1.0, 0.0, 0.0]];
        let dm = crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine::from_states(&states).unwrap();
        let evolved = ch.apply(&dm);
        let diff: f64 = dm
            .rho
            .iter()
            .zip(evolved.rho.iter())
            .map(|(a, b)| (a - b).abs())
            .sum();
        assert!(diff < 1e-10, "Identity channel should preserve state");
    }

    #[test]
    fn test_depolarizing_increases_entropy() {
        let states = vec![vec![1.0, 0.0, 0.0]];
        let dm = crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine::from_states(&states).unwrap();
        let ch = QuantumChannel::depolarizing(3, 0.5);
        let evolved = ch.apply(&dm);

        let purity_before =
            crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine::purity(
                &dm,
            );
        let purity_after =
            crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine::purity(
                &evolved,
            );
        assert!(
            purity_after < purity_before,
            "Depolarizing should reduce purity"
        );
    }

    #[test]
    fn test_transition_channel_trace_is_one() {
        let ch = QuantumChannel::from_transition(&[1.0, 0.0], &[0.0, 1.0]).unwrap();
        let states = vec![vec![1.0, 0.0]];
        let dm = crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine::from_states(&states).unwrap();
        let evolved = ch.apply(&dm);
        let trace = evolved.rho.trace();
        assert!(
            (trace - 1.0).abs() < 1e-10,
            "Evolved state must have trace 1"
        );
    }
}
