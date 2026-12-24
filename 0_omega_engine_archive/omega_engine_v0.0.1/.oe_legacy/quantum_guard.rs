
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
