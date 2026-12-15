//! Adaptive safety controller for obstruction runtime steps.
//!
//! The controller adjusts cycle-correction strength (`alpha`) and Hamiltonian
//! step size (`delta_t`) from the current obstruction metrics. It is deliberately
//! deterministic so the selected controls can be replayed and audited.
//!
//! v0.4 hardening:
//! - full metric range validation (not just finiteness)
//! - NaN-safe control clamping
//! - α·δt coupling bound enforcement
//! - typed `SafetyReason` enum (no free-form strings)
//! - typed `SafetyConfigError` enum (no String errors)
//! - `allow_step` flag for quarantine halt semantics
//! - differentiated Gamma2 vs Xi soft-limit control responses
//! - signed drift/delta semantics (Option B)
//! - infeasible coupling bound rejection
//! - metric validation delegated to `ObstructionMetrics::is_valid()`

use crate::obstruction_engine::runtime::obstruction_runtime::ObstructionMetrics;

/// Mutable runtime controls constrained by [`SafetyBounds`].
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct SafetyControls {
    pub alpha: f64,
    pub delta_t: f64,
}

impl SafetyControls {
    pub fn new(alpha: f64, delta_t: f64) -> Self {
        Self { alpha, delta_t }
    }

    /// Returns true if both control values are finite.
    pub fn is_finite(&self) -> bool {
        self.alpha.is_finite() && self.delta_t.is_finite()
    }

    /// The coupling product α·δt.
    pub fn coupling(&self) -> f64 {
        self.alpha * self.delta_t
    }
}

/// Policy bounds for adaptive obstruction runtime controls.
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct SafetyBounds {
    pub alpha_min: f64,
    pub alpha_max: f64,
    pub delta_t_min: f64,
    pub delta_t_max: f64,
    pub gamma2_soft_limit: f64,
    pub gamma2_hard_limit: f64,
    pub noether_drift_limit: f64,
    pub xi_soft_floor: f64,
    /// Maximum allowable product α·δt. Enforces convergence/stability coupling.
    pub coupling_max: f64,
}

impl Default for SafetyBounds {
    fn default() -> Self {
        Self {
            alpha_min: 0.0,
            alpha_max: 1.0,
            delta_t_min: 1e-4,
            delta_t_max: 1.0,
            gamma2_soft_limit: 0.75,
            gamma2_hard_limit: 1.5,
            noether_drift_limit: 1e-3,
            xi_soft_floor: 0.35,
            coupling_max: 1.0,
        }
    }
}

/// Typed errors for safety configuration validation.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum SafetyConfigError {
    NonFiniteBounds,
    InvalidAlphaBounds,
    InvalidDeltaTBounds,
    InvalidGamma2Bounds,
    InvalidNoetherDriftLimit,
    InvalidXiSoftFloor,
    InvalidCouplingMax,
    InfeasibleCouplingBounds,
    InvalidShrinkFactor,
    InvalidGrowthFactor,
}

impl std::fmt::Display for SafetyConfigError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NonFiniteBounds => write!(f, "safety bounds must be finite"),
            Self::InvalidAlphaBounds => write!(f, "alpha bounds must satisfy 0 <= min <= max"),
            Self::InvalidDeltaTBounds => write!(f, "delta_t bounds must satisfy 0 < min <= max"),
            Self::InvalidGamma2Bounds => write!(f, "gamma2 bounds must satisfy 0 <= soft <= hard"),
            Self::InvalidNoetherDriftLimit => write!(f, "noether drift limit must be non-negative"),
            Self::InvalidXiSoftFloor => write!(f, "xi soft floor must be in [0, 1]"),
            Self::InvalidCouplingMax => write!(f, "coupling_max must be positive"),
            Self::InfeasibleCouplingBounds => {
                write!(f, "infeasible bounds: alpha_min * delta_t_min exceeds coupling_max")
            }
            Self::InvalidShrinkFactor => write!(f, "shrink factor must be finite and in (0, 1)"),
            Self::InvalidGrowthFactor => write!(f, "growth factor must be finite and >= 1"),
        }
    }
}

impl std::error::Error for SafetyConfigError {}

impl SafetyBounds {
    pub fn validate(&self) -> Result<(), SafetyConfigError> {
        if ![
            self.alpha_min,
            self.alpha_max,
            self.delta_t_min,
            self.delta_t_max,
            self.gamma2_soft_limit,
            self.gamma2_hard_limit,
            self.noether_drift_limit,
            self.xi_soft_floor,
            self.coupling_max,
        ]
        .iter()
        .all(|value| value.is_finite())
        {
            return Err(SafetyConfigError::NonFiniteBounds);
        }

        if self.alpha_min < 0.0 || self.alpha_min > self.alpha_max {
            return Err(SafetyConfigError::InvalidAlphaBounds);
        }
        if self.delta_t_min <= 0.0 || self.delta_t_min > self.delta_t_max {
            return Err(SafetyConfigError::InvalidDeltaTBounds);
        }
        if self.gamma2_soft_limit < 0.0 || self.gamma2_soft_limit > self.gamma2_hard_limit {
            return Err(SafetyConfigError::InvalidGamma2Bounds);
        }
        if self.noether_drift_limit < 0.0 {
            return Err(SafetyConfigError::InvalidNoetherDriftLimit);
        }
        if !(0.0..=1.0).contains(&self.xi_soft_floor) {
            return Err(SafetyConfigError::InvalidXiSoftFloor);
        }
        if self.coupling_max <= 0.0 {
            return Err(SafetyConfigError::InvalidCouplingMax);
        }

        // Infeasible coupling: if min controls already exceed the bound,
        // no feasible control exists and the system is misconfigured.
        if self.alpha_min * self.delta_t_min > self.coupling_max {
            return Err(SafetyConfigError::InfeasibleCouplingBounds);
        }

        Ok(())
    }

    /// Clamps controls to bounds, handling NaN inputs safely, then enforces
    /// the α·δt coupling bound.
    pub fn clamp_controls(&self, controls: SafetyControls) -> SafetyControls {
        // NaN-safe: if a control is non-finite, fall back to minimum
        let alpha = if controls.alpha.is_finite() {
            controls.alpha
        } else {
            self.alpha_min
        };

        let delta_t = if controls.delta_t.is_finite() {
            controls.delta_t
        } else {
            self.delta_t_min
        };

        let mut clamped = SafetyControls {
            alpha: alpha.clamp(self.alpha_min, self.alpha_max),
            delta_t: delta_t.clamp(self.delta_t_min, self.delta_t_max),
        };

        // Enforce coupling bound: α·δt ≤ coupling_max
        let product = clamped.alpha * clamped.delta_t;
        if product > self.coupling_max && product > 0.0 {
            let scale = (self.coupling_max / product).sqrt();
            clamped.alpha = (clamped.alpha * scale).clamp(self.alpha_min, self.alpha_max);
            clamped.delta_t = (clamped.delta_t * scale).clamp(self.delta_t_min, self.delta_t_max);
        }

        clamped
    }
}

/// Delegates to `ObstructionMetrics::is_valid()` for single-source-of-truth
/// metric validation.
fn metrics_in_valid_range(metrics: &ObstructionMetrics) -> bool {
    metrics.is_valid()
}

/// Safety classification used by review and replay logs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum SafetyRegime {
    Nominal,
    Stabilize,
    Quarantine,
}

/// Typed reason for the safety decision. Replaces free-form strings for
/// deterministic replay and test assertions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum SafetyReason {
    /// All metrics are inside the nominal safety envelope.
    NominalEnvelope,
    /// Γ₂ exceeded soft limit — dynamical instability.
    Gamma2SoftLimit,
    /// Ξ dropped below soft floor — structural incoherence.
    XiSoftFloor,
    /// Both Γ₂ soft limit and Ξ soft floor violated simultaneously.
    Gamma2AndXiSoftLimit,
    /// Γ₂ exceeded hard limit — quarantine.
    Gamma2HardLimit,
    /// Noether drift exceeded safety limit — quarantine.
    NoetherDriftLimit,
    /// Metrics are non-finite or out of valid physical range.
    InvalidMetrics,
}

/// Decision emitted after adapting controls for one metric snapshot.
#[derive(Debug, Clone, Copy, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct SafetyDecision {
    pub regime: SafetyRegime,
    pub controls: SafetyControls,
    /// Whether the engine is allowed to take a step with these controls.
    /// `false` under Quarantine means "halt, do not advance state".
    pub allow_step: bool,
    pub reason: SafetyReason,
}

/// Deterministic adaptive controller.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct AdaptiveSafetyController {
    pub bounds: SafetyBounds,
    pub shrink_factor: f64,
    pub growth_factor: f64,
}

impl Default for AdaptiveSafetyController {
    fn default() -> Self {
        Self {
            bounds: SafetyBounds::default(),
            shrink_factor: 0.5,
            growth_factor: 1.1,
        }
    }
}

impl AdaptiveSafetyController {
    pub fn new(
        bounds: SafetyBounds,
        shrink_factor: f64,
        growth_factor: f64,
    ) -> Result<Self, SafetyConfigError> {
        bounds.validate()?;
        if !shrink_factor.is_finite() || shrink_factor <= 0.0 || shrink_factor >= 1.0 {
            return Err(SafetyConfigError::InvalidShrinkFactor);
        }
        if !growth_factor.is_finite() || growth_factor < 1.0 {
            return Err(SafetyConfigError::InvalidGrowthFactor);
        }

        Ok(Self {
            bounds,
            shrink_factor,
            growth_factor,
        })
    }

    /// Returns quarantine controls: minimum alpha, minimum delta_t, step disallowed.
    fn quarantine(&self, reason: SafetyReason) -> SafetyDecision {
        SafetyDecision {
            regime: SafetyRegime::Quarantine,
            controls: SafetyControls {
                alpha: self.bounds.alpha_min,
                delta_t: self.bounds.delta_t_min,
            },
            allow_step: false,
            reason,
        }
    }

    pub fn adapt(&self, metrics: &ObstructionMetrics, controls: SafetyControls) -> SafetyDecision {
        let controls = self.bounds.clamp_controls(controls);

        // Gate 1: metric validity (range + finiteness)
        if !metrics_in_valid_range(metrics) {
            return self.quarantine(SafetyReason::InvalidMetrics);
        }

        // Gate 2: hard Γ₂ limit
        if metrics.gamma_2 >= self.bounds.gamma2_hard_limit {
            return self.quarantine(SafetyReason::Gamma2HardLimit);
        }

        // Gate 3: Noether drift
        if metrics
            .noether_drift
            .map(|drift| drift.abs() >= self.bounds.noether_drift_limit)
            .unwrap_or(false)
        {
            return self.quarantine(SafetyReason::NoetherDriftLimit);
        }

        // Gate 4: soft limits — differentiated Gamma2 vs Xi responses
        //
        // Gamma2 problem → reduce dynamical step size, keep alpha stable.
        //   (alpha controls cycle-correction; growing it during instability is risky)
        // Xi problem → increase structural repair (alpha), reduce step size.
        // Both → increase alpha + reduce step size (Xi repair takes priority).
        let gamma2_soft = metrics.gamma_2 >= self.bounds.gamma2_soft_limit;
        let xi_soft = metrics.xi < self.bounds.xi_soft_floor;

        if gamma2_soft || xi_soft {
            let (reason, adapted_alpha, adapted_delta_t) = match (gamma2_soft, xi_soft) {
                (true, true) => (
                    SafetyReason::Gamma2AndXiSoftLimit,
                    controls.alpha * self.growth_factor,
                    controls.delta_t * self.shrink_factor,
                ),
                (true, false) => (
                    SafetyReason::Gamma2SoftLimit,
                    controls.alpha,  // keep alpha stable
                    controls.delta_t * self.shrink_factor,
                ),
                (false, true) => (
                    SafetyReason::XiSoftFloor,
                    controls.alpha * self.growth_factor,
                    controls.delta_t * self.shrink_factor,
                ),
                (false, false) => unreachable!(),
            };

            return SafetyDecision {
                regime: SafetyRegime::Stabilize,
                controls: self.bounds.clamp_controls(SafetyControls {
                    alpha: adapted_alpha,
                    delta_t: adapted_delta_t,
                }),
                allow_step: true,
                reason,
            };
        }

        // Nominal: grow both within bounds
        SafetyDecision {
            regime: SafetyRegime::Nominal,
            controls: self.bounds.clamp_controls(SafetyControls {
                alpha: controls.alpha * self.growth_factor,
                delta_t: controls.delta_t * self.growth_factor,
            }),
            allow_step: true,
            reason: SafetyReason::NominalEnvelope,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn controller() -> AdaptiveSafetyController {
        AdaptiveSafetyController::new(
            SafetyBounds {
                alpha_min: 0.05,
                alpha_max: 1.0,
                delta_t_min: 0.01,
                delta_t_max: 1.0,
                gamma2_soft_limit: 1.0,
                gamma2_hard_limit: 2.0,
                noether_drift_limit: 0.25,
                xi_soft_floor: 0.5,
                coupling_max: 1.0,
            },
            0.5,
            1.2,
        )
        .unwrap()
    }

    #[test]
    fn nominal_regime_expands_controls_within_bounds() {
        let decision = controller().adapt(
            &ObstructionMetrics::new(0.2, 0.1, 0.9),
            SafetyControls::new(0.5, 0.5),
        );

        assert_eq!(decision.regime, SafetyRegime::Nominal);
        assert_eq!(decision.reason, SafetyReason::NominalEnvelope);
        assert!(decision.allow_step);
        assert_eq!(decision.controls, SafetyControls::new(0.6, 0.6));
    }

    #[test]
    fn stabilize_regime_on_gamma2_soft() {
        let decision = controller().adapt(
            &ObstructionMetrics::new(0.2, 1.2, 0.9),
            SafetyControls::new(0.5, 0.5),
        );

        assert_eq!(decision.regime, SafetyRegime::Stabilize);
        assert_eq!(decision.reason, SafetyReason::Gamma2SoftLimit);
        assert!(decision.allow_step);
        // Gamma2-only: alpha stays same, delta_t shrinks
        assert_eq!(decision.controls, SafetyControls::new(0.5, 0.25));
    }

    #[test]
    fn stabilize_regime_on_low_xi() {
        let decision = controller().adapt(
            &ObstructionMetrics::new(0.2, 0.1, 0.2),
            SafetyControls::new(0.5, 0.5),
        );

        assert_eq!(decision.regime, SafetyRegime::Stabilize);
        assert_eq!(decision.reason, SafetyReason::XiSoftFloor);
        assert!(decision.allow_step);
        assert!(decision.controls.alpha >= 0.5);
        assert!(decision.controls.delta_t <= 0.5);
    }

    #[test]
    fn stabilize_regime_on_gamma2_and_xi() {
        let decision = controller().adapt(
            &ObstructionMetrics::new(0.2, 1.5, 0.3),
            SafetyControls::new(0.5, 0.5),
        );

        assert_eq!(decision.regime, SafetyRegime::Stabilize);
        assert_eq!(decision.reason, SafetyReason::Gamma2AndXiSoftLimit);
    }

    #[test]
    fn quarantine_regime_clamps_to_minimum_and_halts() {
        let decision = controller().adapt(
            &ObstructionMetrics::new(0.2, 2.5, 0.9),
            SafetyControls::new(0.5, 0.5),
        );

        assert_eq!(decision.regime, SafetyRegime::Quarantine);
        assert_eq!(decision.reason, SafetyReason::Gamma2HardLimit);
        assert!(!decision.allow_step);
        assert_eq!(decision.controls, SafetyControls::new(0.05, 0.01));
    }

    #[test]
    fn nan_controls_are_clamped_to_safe_values() {
        let decision = controller().adapt(
            &ObstructionMetrics::new(0.2, 0.1, 0.9),
            SafetyControls::new(f64::NAN, f64::NAN),
        );

        assert!(decision.controls.alpha.is_finite());
        assert!(decision.controls.delta_t.is_finite());
        assert_eq!(decision.regime, SafetyRegime::Nominal);
    }

    #[test]
    fn invalid_xi_quarantines() {
        let decision = controller().adapt(
            &ObstructionMetrics::new(0.2, 0.1, 2.0),
            SafetyControls::new(0.5, 0.5),
        );

        assert_eq!(decision.regime, SafetyRegime::Quarantine);
        assert_eq!(decision.reason, SafetyReason::InvalidMetrics);
        assert!(!decision.allow_step);
    }

    #[test]
    fn negative_phi_quarantines() {
        let decision = controller().adapt(
            &ObstructionMetrics::new(-1.0, 0.1, 0.9),
            SafetyControls::new(0.5, 0.5),
        );

        assert_eq!(decision.regime, SafetyRegime::Quarantine);
        assert_eq!(decision.reason, SafetyReason::InvalidMetrics);
    }

    #[test]
    fn nan_metrics_quarantine() {
        let decision = controller().adapt(
            &ObstructionMetrics::new(f64::NAN, 0.1, 0.9),
            SafetyControls::new(0.5, 0.5),
        );

        assert_eq!(decision.regime, SafetyRegime::Quarantine);
        assert_eq!(decision.reason, SafetyReason::InvalidMetrics);
        assert!(!decision.allow_step);
    }

    #[test]
    fn coupling_bound_is_enforced() {
        let mut bounds = SafetyBounds::default();
        bounds.alpha_max = 10.0;
        bounds.delta_t_max = 10.0;
        bounds.coupling_max = 1.0;

        let controls = bounds.clamp_controls(SafetyControls::new(10.0, 10.0));

        assert!(
            controls.coupling() <= 1.0 + 1e-9,
            "coupling {} exceeds bound",
            controls.coupling()
        );
    }

    #[test]
    fn coupling_bound_not_triggered_when_within() {
        let bounds = SafetyBounds::default();
        let controls = bounds.clamp_controls(SafetyControls::new(0.1, 0.1));
        assert!((controls.alpha - 0.1).abs() < 1e-10);
        assert!((controls.delta_t - 0.1).abs() < 1e-10);
    }

    #[test]
    fn noether_drift_quarantines() {
        let decision = controller().adapt(
            &ObstructionMetrics::new(0.2, 0.1, 0.9).with_noether_drift(0.5),
            SafetyControls::new(0.5, 0.5),
        );

        assert_eq!(decision.regime, SafetyRegime::Quarantine);
        assert_eq!(decision.reason, SafetyReason::NoetherDriftLimit);
        assert!(!decision.allow_step);
    }

    #[test]
    fn infeasible_coupling_bounds_are_rejected() {
        let mut bounds = SafetyBounds::default();
        bounds.alpha_min = 2.0;
        bounds.alpha_max = 3.0;
        bounds.delta_t_min = 2.0;
        bounds.delta_t_max = 3.0;
        bounds.coupling_max = 1.0;

        assert_eq!(
            bounds.validate(),
            Err(SafetyConfigError::InfeasibleCouplingBounds)
        );
    }

    #[test]
    fn negative_noether_drift_quarantines_by_absolute_value() {
        let decision = controller().adapt(
            &ObstructionMetrics::new(0.2, 0.1, 0.9).with_noether_drift(-0.5),
            SafetyControls::new(0.5, 0.5),
        );

        assert_eq!(decision.regime, SafetyRegime::Quarantine);
        assert_eq!(decision.reason, SafetyReason::NoetherDriftLimit);
        assert!(!decision.allow_step);
    }

    #[test]
    fn gamma_soft_only_shrinks_delta_t_without_growing_alpha() {
        let decision = controller().adapt(
            &ObstructionMetrics::new(0.2, 1.2, 0.9),
            SafetyControls::new(0.5, 0.5),
        );

        assert_eq!(decision.reason, SafetyReason::Gamma2SoftLimit);
        // Alpha stays the same (not grown)
        assert!(
            (decision.controls.alpha - 0.5).abs() < 1e-10,
            "gamma-only should not grow alpha: got {}",
            decision.controls.alpha
        );
        // Delta_t shrinks
        assert!(
            decision.controls.delta_t < 0.5,
            "gamma-only should shrink delta_t: got {}",
            decision.controls.delta_t
        );
    }
}
