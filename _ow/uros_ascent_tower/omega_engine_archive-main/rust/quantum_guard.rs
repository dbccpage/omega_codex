// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l090__quantum_guard.rs bytes=17199 sha256=81439bcc5730cb1e220209edf1dd7caba13244471d4663929ea1a11ca6b6e74f
//! --- yaml
//! title: Quantum Execution Guard
//! file_name: quantum_guard.rs
//! lambda: L090
//! tower_address: ascent/algebra/lambdas/l090/quantum_guard.rs
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Quantum Channel Theory (CPTP Maps)
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L090 Quantum Execution Guard
//!
//! Maps execution traces to quantum probability spaces and enforces
//! quantum-mechanical security constraints over classical code.
//!
//! ## Mathematical Framework
//!
//! **Channel Presheaf**: Q: ExecutionGraph^op → CPTP
//! - Objects: execution states (density matrices ρ ∈ D(ℋ))
//! - Morphisms: quantum channels Φ: D(ℋ) → D(ℋ') (CPTP maps)
//! - Naturality: Φⱼ ∘ Φᵢ = Φ_{i→k} (triangle composition)
//!
//! **Security Invariants**:
//! 1. Unitarity bounds: ||Φ - U·U†|| < ε (reversibility)
//! 2. Entropy non-decrease: S(Φ(ρ)) ≥ S(ρ) (information loss detection)
//! 3. Purity degradation: γ(Φ(ρ)) ≤ γ(ρ) within threshold
//! 4. Trace preservation: Tr(Φ(ρ)) = Tr(ρ) = 1
//!
//! **Coboundary Diagnostic**:
//! ||δQ||₁ = Σ_{triangles} ||Φⱼ ∘ Φᵢ − Φ_{i→k}||_diamond
//!
//! ## Verdicts
//!
//! - **Diamond** (||δσ||₁ = 0): Perfect presheaf consistency
//! - **Gold** (||δσ||₁ < 0.1): Minor violations, auto-repairable
//! - **Silver** (||δσ||₁ < 1.0): Structural issues, manual review
//! - **Coal** (||δσ||₁ ≥ 1.0): Critical violations, quarantine

use crate::ascent::algebra::lambdas::l097::quantum_density::DensityMatrix;
use crate::ascent::theory::ontology::quantum_execution_guard::{
    ChannelPresheaf, ExecutionFingerprint, QuantumChannel, QuantumExecutionState,
    QuantumSecurityVerdict, SecurityThresholds,
};
use nalgebra::DMatrix;

/// L090 Quantum Execution Guard: Maps execution traces to quantum channels
/// and computes security verdicts.
///
/// This is the main lambda entry point that wraps the ontology types
/// and provides a clean API for:
/// - Registering execution states as density matrices
/// - Inferring quantum channels from state transitions
/// - Computing security verdicts via coboundary analysis
pub struct QuantumExecutionGuard {
    /// Security thresholds for violation detection
    pub thresholds: SecurityThresholds,
    /// Accumulated channel presheaf during audit
    presheaf: ChannelPresheaf,
    /// Monotonic state counter
    state_counter: usize,
}

impl QuantumExecutionGuard {
    /// Create a new guard with default thresholds.
    #[must_use]
    pub fn new() -> Self {
        Self {
            thresholds: SecurityThresholds::default(),
            presheaf: ChannelPresheaf::empty(),
            state_counter: 0,
        }
    }

    /// Create a guard with custom thresholds.
    #[must_use]
    pub fn with_thresholds(thresholds: SecurityThresholds) -> Self {
        Self {
            thresholds,
            presheaf: ChannelPresheaf::empty(),
            state_counter: 0,
        }
    }

    /// Register an execution state from a L097 DensityMatrix.
    ///
    /// # Arguments
    /// * `dm` - The density matrix representing the quantum state
    /// * `label` - Human-readable label for debugging
    ///
    /// # Returns
    /// The state index assigned to this state.
    pub fn register_state(&mut self, dm: &DensityMatrix, label: &str) -> usize {
        let fingerprint = ExecutionFingerprint {
            hash: self.state_counter as u64,
            label: label.to_string(),
            timestamp: std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_millis() as u64)
                .unwrap_or(0),
        };

        let qe_state = QuantumExecutionState::from_density_matrix(dm.rho.clone(), fingerprint);
        self.presheaf.add_state(qe_state);

        let idx = self.state_counter;
        self.state_counter += 1;
        idx
    }

    /// Register a quantum channel between two execution states.
    ///
    /// # Arguments
    /// * `from` - Source state index
    /// * `to` - Target state index
    /// * `channel` - The quantum channel (CPTP map)
    pub fn register_channel(&mut self, channel: QuantumChannel) {
        self.presheaf.add_channel(channel);
    }

    /// Create and register an identity channel between two states.
    ///
    /// # Arguments
    /// * `from` - Source state index
    /// * `to` - Target state index
    /// * `dim` - Hilbert space dimension
    pub fn register_identity_channel(&mut self, from: usize, to: usize, dim: usize) {
        let channel = QuantumChannel::identity(dim, (from, to));
        self.presheaf.add_channel(channel);
    }

    /// Create and register a unitary channel between two states.
    ///
    /// # Arguments
    /// * `from` - Source state index
    /// * `to` - Target state index
    /// * `unitary` - The unitary matrix U (must satisfy U†U = I)
    ///
    /// # Returns
    /// Ok(()) if the channel was registered, Err if the matrix is not unitary.
    pub fn register_unitary_channel(
        &mut self,
        from: usize,
        to: usize,
        unitary: DMatrix<f64>,
    ) -> Result<(), String> {
        match QuantumChannel::unitary(unitary, (from, to)) {
            Ok(channel) => {
                self.presheaf.add_channel(channel);
                Ok(())
            }
            Err(e) => Err(format!("Failed to create unitary channel: {:?}", e)),
        }
    }

    /// Apply a channel to a density matrix.
    ///
    /// Wraps L097's DensityMatrix for channel application.
    #[must_use]
    pub fn apply_channel(channel: &QuantumChannel, dm: &DensityMatrix) -> Option<DensityMatrix> {
        match channel.apply(&dm.rho) {
            Ok(result) => Some(DensityMatrix { rho: result }),
            Err(_) => None,
        }
    }

    /// Compute the security verdict for the accumulated presheaf.
    ///
    /// This is the main audit function that:
    /// 1. Computes the coboundary norm ||δQ||₁
    /// 2. Checks all security constraints (purity, entropy, unitarity)
    /// 3. Returns a comprehensive verdict
    pub fn audit(&mut self) -> QuantumSecurityVerdict {
        // Ensure coboundary is computed
        self.presheaf.compute_coboundary();

        // Generate verdict from the presheaf and thresholds
        QuantumSecurityVerdict::from_metrics(&self.presheaf, &self.thresholds)
    }

    /// Get the current coboundary norm without a full audit.
    #[must_use]
    pub fn coboundary_norm(&mut self) -> f64 {
        self.presheaf.compute_coboundary()
    }

    /// Get the number of registered states.
    #[must_use]
    pub fn n_states(&self) -> usize {
        self.presheaf.states.len()
    }

    /// Get the number of registered channels.
    #[must_use]
    pub fn n_channels(&self) -> usize {
        self.presheaf.channels.len()
    }

    /// Reset the guard for a new audit session.
    pub fn reset(&mut self) {
        self.presheaf = ChannelPresheaf::empty();
        self.state_counter = 0;
    }

    /// Generate a markdown report from the latest audit.
    #[must_use]
    pub fn render_report(&mut self) -> String {
        let verdict = self.audit();
        verdict.render_markdown()
    }
}

impl Default for QuantumExecutionGuard {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// CONVENIENCE CONSTRUCTORS FOR COMMON CHANNELS
// ============================================================================

/// Create a depolarizing channel with parameter p ∈ [0, 1].
///
/// Φ_p(ρ) = (1-p)ρ + p·I/d
///
/// This channel mixes the state with the maximally mixed state.
/// p=0: identity, p=1: complete depolarization.
#[must_use]
pub fn depolarizing_channel(dim: usize, p: f64, edge: (usize, usize)) -> Option<QuantumChannel> {
    if p < 0.0 || p > 1.0 {
        return None;
    }

    // Kraus representation:
    // A_0 = sqrt(1-p)·I
    // A_k = sqrt(p/d²)·E_{ij} for k = d·i + j (generalized Pauli-like operators)
    //
    // For simplicity, use the Choi representation and convert back.
    // Here we use an approximate Kraus set for small systems.

    let mut kraus_ops = Vec::new();

    // A_0 = sqrt(1-p) * I
    let a0 = DMatrix::identity(dim, dim) * (1.0 - p).sqrt();
    kraus_ops.push(a0);

    // For the depolarizing part, we need d² - 1 additional operators
    // Simplified: use a set of matrix units scaled appropriately
    let scale = (p / (dim * dim) as f64).sqrt();
    for i in 0..dim {
        for j in 0..dim {
            let mut e_ij = DMatrix::zeros(dim, dim);
            e_ij[(i, j)] = scale;
            kraus_ops.push(e_ij);
        }
    }

    QuantumChannel::from_kraus(kraus_ops, edge).ok()
}

/// Create an amplitude damping channel with parameter γ ∈ [0, 1].
///
/// Models energy decay to ground state (T1 relaxation).
/// γ=0: no decay, γ=1: complete decay to |0⟩.
#[must_use]
pub fn amplitude_damping_channel(gamma: f64, edge: (usize, usize)) -> Option<QuantumChannel> {
    if gamma < 0.0 || gamma > 1.0 {
        return None;
    }

    // Two Kraus operators:
    // A_0 = |0⟩⟨0| + sqrt(1-γ)|1⟩⟨1|
    // A_1 = sqrt(γ)|0⟩⟨1|

    let a0 = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, (1.0 - gamma).sqrt()]);
    let a1 = DMatrix::from_row_slice(2, 2, &[0.0, gamma.sqrt(), 0.0, 0.0]);

    QuantumChannel::from_kraus(vec![a0, a1], edge).ok()
}

/// Create a phase damping channel with parameter λ ∈ [0, 1].
///
/// Models dephasing without energy exchange (T2 relaxation).
/// λ=0: no dephasing, λ=1: complete dephasing.
#[must_use]
pub fn phase_damping_channel(lambda: f64, edge: (usize, usize)) -> Option<QuantumChannel> {
    if lambda < 0.0 || lambda > 1.0 {
        return None;
    }

    // Two Kraus operators:
    // A_0 = sqrt(1-λ)·I
    // A_1 = sqrt(λ)·Z = sqrt(λ)·diag(1, -1)

    let a0 = DMatrix::from_row_slice(
        2,
        2,
        &[(1.0 - lambda).sqrt(), 0.0, 0.0, (1.0 - lambda).sqrt()],
    );
    let a1 = DMatrix::from_row_slice(2, 2, &[lambda.sqrt(), 0.0, 0.0, -lambda.sqrt()]);

    QuantumChannel::from_kraus(vec![a0, a1], edge).ok()
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::theory::ontology::tier_presheaf::PresheafVerdict;

    fn make_pure_state(dim: usize, idx: usize) -> DensityMatrix {
        let mut v = vec![0.0; dim];
        v[idx] = 1.0;
        DensityMatrix::from_states(&[v]).unwrap()
    }

    #[test]
    fn test_guard_creation() {
        let guard = QuantumExecutionGuard::new();
        assert_eq!(guard.n_states(), 0);
        assert_eq!(guard.n_channels(), 0);
    }

    #[test]
    fn test_register_state() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);
        let idx = guard.register_state(&dm, "state_0");
        assert_eq!(idx, 0);
        assert_eq!(guard.n_states(), 1);
    }

    #[test]
    fn test_register_identity_channel() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);
        guard.register_state(&dm, "s0");
        guard.register_state(&dm, "s1");
        guard.register_identity_channel(0, 1, 2);
        assert_eq!(guard.n_channels(), 1);
    }

    #[test]
    fn test_register_unitary_channel() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);
        guard.register_state(&dm, "s0");
        guard.register_state(&dm, "s1");

        // Hadamard gate
        let h = 1.0 / 2.0_f64.sqrt();
        let hadamard = DMatrix::from_row_slice(2, 2, &[h, h, h, -h]);

        let result = guard.register_unitary_channel(0, 1, hadamard);
        assert!(result.is_ok());
        assert_eq!(guard.n_channels(), 1);
    }

    #[test]
    fn test_audit_diamond_verdict() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);

        guard.register_state(&dm, "s0");
        guard.register_state(&dm, "s1");
        guard.register_identity_channel(0, 1, 2);

        let verdict = guard.audit();
        // With identity channel and identical states, should be Diamond
        assert!(
            matches!(verdict.verdict, PresheafVerdict::Diamond),
            "Expected Diamond verdict, got {:?}",
            verdict.verdict
        );
    }

    #[test]
    fn test_audit_detects_purity_drop() {
        let mut guard = QuantumExecutionGuard::with_thresholds(SecurityThresholds {
            purity_tau: 0.1, // Low threshold to trigger violation
            ..Default::default()
        });

        let dm_pure = make_pure_state(2, 0);
        let dm_mixed = DensityMatrix::maximally_mixed(2);

        guard.register_state(&dm_pure, "pure");
        guard.register_state(&dm_mixed, "mixed");
        guard.register_identity_channel(0, 1, 2);

        let verdict = guard.audit();
        assert!(
            verdict.max_purity_drop > 0.4,
            "Should detect large purity drop, got {}",
            verdict.max_purity_drop
        );
        assert!(!verdict.violations.is_empty(), "Should have violations");
    }

    #[test]
    fn test_coboundary_norm_triangle() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);

        // Create three states
        guard.register_state(&dm, "s0");
        guard.register_state(&dm, "s1");
        guard.register_state(&dm, "s2");

        // Create consistent triangle: 0→1, 1→2, 0→2
        guard.register_identity_channel(0, 1, 2);
        guard.register_identity_channel(1, 2, 2);
        guard.register_identity_channel(0, 2, 2);

        let norm = guard.coboundary_norm();
        assert!(
            norm < 1e-10,
            "Identity triangle should have zero coboundary, got {}",
            norm
        );
    }

    #[test]
    fn test_apply_channel() {
        let dm = make_pure_state(2, 0);
        let channel = QuantumChannel::identity(2, (0, 1));

        let result = QuantumExecutionGuard::apply_channel(&channel, &dm).unwrap();
        assert!((result.purity() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_reset() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);
        guard.register_state(&dm, "test");
        assert_eq!(guard.n_states(), 1);

        guard.reset();
        assert_eq!(guard.n_states(), 0);
        assert_eq!(guard.n_channels(), 0);
    }

    #[test]
    fn test_render_report() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);
        guard.register_state(&dm, "test");

        let report = guard.render_report();
        assert!(report.contains("Quantum Execution Security Audit"));
    }

    #[test]
    fn test_amplitude_damping_channel() {
        // Full decay γ=1 should be valid
        let channel = amplitude_damping_channel(1.0, (0, 1));
        assert!(channel.is_some());

        // Apply to |1⟩⟨1|
        let dm = make_pure_state(2, 1);
        let result = QuantumExecutionGuard::apply_channel(&channel.unwrap(), &dm).unwrap();
        // Should decay to |0⟩⟨0|
        assert!(
            (result.rho[(0, 0)] - 1.0).abs() < 1e-10,
            "Full amplitude damping should give |0⟩"
        );
    }

    #[test]
    fn test_phase_damping_channel() {
        // Partial dephasing
        let channel = phase_damping_channel(0.5, (0, 1));
        assert!(channel.is_some());

        // Create superposition |+⟩ = (|0⟩ + |1⟩)/√2
        let v = vec![1.0 / 2.0_f64.sqrt(), 1.0 / 2.0_f64.sqrt()];
        let dm = DensityMatrix::from_states(&[v]).unwrap();

        let result = QuantumExecutionGuard::apply_channel(&channel.unwrap(), &dm).unwrap();
        // Off-diagonal elements should be reduced
        assert!(
            result.rho[(0, 1)].abs() < dm.rho[(0, 1)].abs(),
            "Phase damping should reduce coherence"
        );
    }

    #[test]
    fn test_depolarizing_channel() {
        // Partial depolarization
        let channel = depolarizing_channel(2, 0.5, (0, 1));
        assert!(channel.is_some());
    }

    #[test]
    fn test_invalid_channel_parameters() {
        // Out of range parameters should return None
        assert!(amplitude_damping_channel(-0.1, (0, 1)).is_none());
        assert!(amplitude_damping_channel(1.1, (0, 1)).is_none());
        assert!(phase_damping_channel(-0.1, (0, 1)).is_none());
        assert!(depolarizing_channel(2, 1.1, (0, 1)).is_none());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l090__quantum_guard.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__quantum_guard.rs bytes=10979 sha256=23f15b36e44c867c40a08031e6fd7ced934d34e2b23287acea75131640e657f5

use crate::ascent::algebra::lambdas::l097::quantum_density::DensityMatrix;
use crate::ascent::theory::ontology::quantum_execution_guard::{
    ChannelPresheaf, ExecutionFingerprint, QuantumChannel, QuantumExecutionState,
    QuantumSecurityVerdict, SecurityThresholds,
};
use nalgebra::DMatrix;

pub struct QuantumExecutionGuard {
    pub thresholds: SecurityThresholds,
    presheaf: ChannelPresheaf,
    state_counter: usize,
}

impl QuantumExecutionGuard {
    #[must_use]
    pub fn new() -> Self {
        Self {
            thresholds: SecurityThresholds::default(),
            presheaf: ChannelPresheaf::empty(),
            state_counter: 0,
        }
    }

    #[must_use]
    pub fn with_thresholds(thresholds: SecurityThresholds) -> Self {
        Self {
            thresholds,
            presheaf: ChannelPresheaf::empty(),
            state_counter: 0,
        }
    }

    pub fn register_state(&mut self, dm: &DensityMatrix, label: &str) -> usize {
        let fingerprint = ExecutionFingerprint {
            hash: self.state_counter as u64,
            label: label.to_string(),
            timestamp: std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_millis() as u64)
                .unwrap_or(0),
        };

        let qe_state = QuantumExecutionState::from_density_matrix(dm.rho.clone(), fingerprint);
        self.presheaf.add_state(qe_state);

        let idx = self.state_counter;
        self.state_counter += 1;
        idx
    }

    pub fn register_channel(&mut self, channel: QuantumChannel) {
        self.presheaf.add_channel(channel);
    }

    pub fn register_identity_channel(&mut self, from: usize, to: usize, dim: usize) {
        let channel = QuantumChannel::identity(dim, (from, to));
        self.presheaf.add_channel(channel);
    }

    pub fn register_unitary_channel(
        &mut self,
        from: usize,
        to: usize,
        unitary: DMatrix<f64>,
    ) -> Result<(), String> {
        match QuantumChannel::unitary(unitary, (from, to)) {
            Ok(channel) => {
                self.presheaf.add_channel(channel);
                Ok(())
            }
            Err(e) => Err(format!("Failed to create unitary channel: {:?}", e)),
        }
    }

    #[must_use]
    pub fn apply_channel(channel: &QuantumChannel, dm: &DensityMatrix) -> Option<DensityMatrix> {
        match channel.apply(&dm.rho) {
            Ok(result) => Some(DensityMatrix { rho: result }),
            Err(_) => None,
        }
    }

    pub fn audit(&mut self) -> QuantumSecurityVerdict {
        self.presheaf.compute_coboundary();

        QuantumSecurityVerdict::from_metrics(&self.presheaf, &self.thresholds)
    }

    #[must_use]
    pub fn coboundary_norm(&mut self) -> f64 {
        self.presheaf.compute_coboundary()
    }

    #[must_use]
    pub fn n_states(&self) -> usize {
        self.presheaf.states.len()
    }

    #[must_use]
    pub fn n_channels(&self) -> usize {
        self.presheaf.channels.len()
    }

    pub fn reset(&mut self) {
        self.presheaf = ChannelPresheaf::empty();
        self.state_counter = 0;
    }

    #[must_use]
    pub fn render_report(&mut self) -> String {
        let verdict = self.audit();
        verdict.render_markdown()
    }
}

impl Default for QuantumExecutionGuard {
    fn default() -> Self {
        Self::new()
    }
}

#[must_use]
pub fn depolarizing_channel(dim: usize, p: f64, edge: (usize, usize)) -> Option<QuantumChannel> {
    if p < 0.0 || p > 1.0 {
        return None;
    }

    let mut kraus_ops = Vec::new();

    let a0 = DMatrix::identity(dim, dim) * (1.0 - p).sqrt();
    kraus_ops.push(a0);

    let scale = (p / (dim * dim) as f64).sqrt();
    for i in 0..dim {
        for j in 0..dim {
            let mut e_ij = DMatrix::zeros(dim, dim);
            e_ij[(i, j)] = scale;
            kraus_ops.push(e_ij);
        }
    }

    QuantumChannel::from_kraus(kraus_ops, edge).ok()
}

#[must_use]
pub fn amplitude_damping_channel(gamma: f64, edge: (usize, usize)) -> Option<QuantumChannel> {
    if gamma < 0.0 || gamma > 1.0 {
        return None;
    }

    let a0 = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, (1.0 - gamma).sqrt()]);
    let a1 = DMatrix::from_row_slice(2, 2, &[0.0, gamma.sqrt(), 0.0, 0.0]);

    QuantumChannel::from_kraus(vec![a0, a1], edge).ok()
}

#[must_use]
pub fn phase_damping_channel(lambda: f64, edge: (usize, usize)) -> Option<QuantumChannel> {
    if lambda < 0.0 || lambda > 1.0 {
        return None;
    }

    let a0 = DMatrix::from_row_slice(
        2,
        2,
        &[(1.0 - lambda).sqrt(), 0.0, 0.0, (1.0 - lambda).sqrt()],
    );
    let a1 = DMatrix::from_row_slice(2, 2, &[lambda.sqrt(), 0.0, 0.0, -lambda.sqrt()]);

    QuantumChannel::from_kraus(vec![a0, a1], edge).ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::theory::ontology::tier_presheaf::PresheafVerdict;

    fn make_pure_state(dim: usize, idx: usize) -> DensityMatrix {
        let mut v = vec![0.0; dim];
        v[idx] = 1.0;
        DensityMatrix::from_states(&[v]).unwrap()
    }

    #[test]
    fn test_guard_creation() {
        let guard = QuantumExecutionGuard::new();
        assert_eq!(guard.n_states(), 0);
        assert_eq!(guard.n_channels(), 0);
    }

    #[test]
    fn test_register_state() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);
        let idx = guard.register_state(&dm, "state_0");
        assert_eq!(idx, 0);
        assert_eq!(guard.n_states(), 1);
    }

    #[test]
    fn test_register_identity_channel() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);
        guard.register_state(&dm, "s0");
        guard.register_state(&dm, "s1");
        guard.register_identity_channel(0, 1, 2);
        assert_eq!(guard.n_channels(), 1);
    }

    #[test]
    fn test_register_unitary_channel() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);
        guard.register_state(&dm, "s0");
        guard.register_state(&dm, "s1");

        let h = 1.0 / 2.0_f64.sqrt();
        let hadamard = DMatrix::from_row_slice(2, 2, &[h, h, h, -h]);

        let result = guard.register_unitary_channel(0, 1, hadamard);
        assert!(result.is_ok());
        assert_eq!(guard.n_channels(), 1);
    }

    #[test]
    fn test_audit_diamond_verdict() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);

        guard.register_state(&dm, "s0");
        guard.register_state(&dm, "s1");
        guard.register_identity_channel(0, 1, 2);

        let verdict = guard.audit();
        assert!(
            matches!(verdict.verdict, PresheafVerdict::Diamond),
            "Expected Diamond verdict, got {:?}",
            verdict.verdict
        );
    }

    #[test]
    fn test_audit_detects_purity_drop() {
        let mut guard = QuantumExecutionGuard::with_thresholds(SecurityThresholds {
            purity_tau: 0.1, // Low threshold to trigger violation
            ..Default::default()
        });

        let dm_pure = make_pure_state(2, 0);
        let dm_mixed = DensityMatrix::maximally_mixed(2);

        guard.register_state(&dm_pure, "pure");
        guard.register_state(&dm_mixed, "mixed");
        guard.register_identity_channel(0, 1, 2);

        let verdict = guard.audit();
        assert!(
            verdict.max_purity_drop > 0.4,
            "Should detect large purity drop, got {}",
            verdict.max_purity_drop
        );
        assert!(!verdict.violations.is_empty(), "Should have violations");
    }

    #[test]
    fn test_coboundary_norm_triangle() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);

        guard.register_state(&dm, "s0");
        guard.register_state(&dm, "s1");
        guard.register_state(&dm, "s2");

        guard.register_identity_channel(0, 1, 2);
        guard.register_identity_channel(1, 2, 2);
        guard.register_identity_channel(0, 2, 2);

        let norm = guard.coboundary_norm();
        assert!(
            norm < 1e-10,
            "Identity triangle should have zero coboundary, got {}",
            norm
        );
    }

    #[test]
    fn test_apply_channel() {
        let dm = make_pure_state(2, 0);
        let channel = QuantumChannel::identity(2, (0, 1));

        let result = QuantumExecutionGuard::apply_channel(&channel, &dm).unwrap();
        assert!((result.purity() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_reset() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);
        guard.register_state(&dm, "test");
        assert_eq!(guard.n_states(), 1);

        guard.reset();
        assert_eq!(guard.n_states(), 0);
        assert_eq!(guard.n_channels(), 0);
    }

    #[test]
    fn test_render_report() {
        let mut guard = QuantumExecutionGuard::new();
        let dm = make_pure_state(2, 0);
        guard.register_state(&dm, "test");

        let report = guard.render_report();
        assert!(report.contains("Quantum Execution Security Audit"));
    }

    #[test]
    fn test_amplitude_damping_channel() {
        let channel = amplitude_damping_channel(1.0, (0, 1));
        assert!(channel.is_some());

        let dm = make_pure_state(2, 1);
        let result = QuantumExecutionGuard::apply_channel(&channel.unwrap(), &dm).unwrap();
        assert!(
            (result.rho[(0, 0)] - 1.0).abs() < 1e-10,
            "Full amplitude damping should give |0⟩"
        );
    }

    #[test]
    fn test_phase_damping_channel() {
        let channel = phase_damping_channel(0.5, (0, 1));
        assert!(channel.is_some());

        let v = vec![1.0 / 2.0_f64.sqrt(), 1.0 / 2.0_f64.sqrt()];
        let dm = DensityMatrix::from_states(&[v]).unwrap();

        let result = QuantumExecutionGuard::apply_channel(&channel.unwrap(), &dm).unwrap();
        assert!(
            result.rho[(0, 1)].abs() < dm.rho[(0, 1)].abs(),
            "Phase damping should reduce coherence"
        );
    }

    #[test]
    fn test_depolarizing_channel() {
        let channel = depolarizing_channel(2, 0.5, (0, 1));
        assert!(channel.is_some());
    }

    #[test]
    fn test_invalid_channel_parameters() {
        assert!(amplitude_damping_channel(-0.1, (0, 1)).is_none());
        assert!(amplitude_damping_channel(1.1, (0, 1)).is_none());
        assert!(phase_damping_channel(-0.1, (0, 1)).is_none());
        assert!(depolarizing_channel(2, 1.1, (0, 1)).is_none());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__quantum_guard.rs
