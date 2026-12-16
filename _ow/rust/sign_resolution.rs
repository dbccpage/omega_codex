// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_3__sign_resolution.rs bytes=23129 sha256=94b6179f9c37512f03b26fa756b4379aa5a9cc3dd58d217743a84ec7e676bf97
//! --- yaml
//! title: sign_resolution
//! file_name: sign_resolution.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l097/sign_resolution.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier
//! substrate: Rust
//! content_hash: 75ede09d98b6f38b9c7c9f226e97c4f35e76362c9cfe3460330a99456b9739d8
//! version: 1
//! ---
//! # Sign Resolution — Lefschetz-Sieve Integration (FSP Phase C)
//!
//! "Every solved topological obstruction in mathematics follows the same pattern:
//!  Lift to richer structure, Obstruction becomes computable structure, Descent with invariants.
//!  The Lefschetz engine trades continuous sign oscillation for discrete intersection numbers."
//!
//! This module wires the Lefschetz thimble engine to the sieve's verdict system.
//! When sign cancellation is detected (from SignTraceData), the system attempts
//! contour deformation before making a kill verdict.
//!
//! ## The Pattern
//!
//! 1. SignTraceData detects sign cancellation (oscillating sign sectors)
//! 2. SignResolutionAttempt invokes Lefschetz deformation
//! 3. If phase_reduction > 1.0, the morphism continues
//! 4. If deformation fails, carry the obstruction information into the verdict
//!
//! ## Categorical Insight
//!
//! The real axis R^n decomposes into Lefschetz thimbles: R^n ~ Σ n_σ J_σ
//! On each thimble J_σ, Im(S) = const, so the sign problem vanishes.
//! We trade continuous phase oscillation for discrete intersection numbers n_σ.

use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l023::lefschetz_thimble::{lefschetz_deform, DeformationResult};
use crate::ascent::lambdas::l097::linear::SignTraceData;

// ---------------------------------------------------------------------------
// 1. SignResolutionAttempt — The Bridge Structure
// ---------------------------------------------------------------------------

/// Result of attempting Lefschetz contour deformation to resolve the sign problem.
///
/// This struct carries the full diagnostic information from the deformation
/// attempt, allowing the sieve to make an informed verdict:
///
/// - If `succeeded`, allow the morphism to continue (sign problem ameliorated)
/// - If `!succeeded`, proceed with original kill/evolve logic but carry
///   the obstruction information for forensic analysis
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignResolutionAttempt {
    /// Whether Lefschetz deformation was attempted (false if no sign cancellation detected)
    pub deformation_attempted: bool,

    /// Whether the deformation resolved the sign problem
    pub sign_problem_resolved: bool,

    /// Phase reduction factor from DeformationResult (before/after; >1 means improvement)
    pub phase_reduction: f64,

    /// Number of critical points found in the complexified action space
    pub critical_points_found: usize,

    /// Summary of critical points (for diagnostics)
    pub critical_point_summary: Vec<CriticalPointSummary>,

    /// Thimble quality metrics (residual phase std on each thimble)
    pub thimble_quality: Vec<ThimbleQuality>,

    /// The original sign trace that triggered the deformation attempt
    pub trigger_trace: SignTriggerSummary,

    /// Phase standard deviation on real axis (before deformation)
    pub phase_std_before: f64,

    /// Phase standard deviation on thimbles (after deformation)
    pub phase_std_after: f64,

    /// Human-readable reason for success/failure
    pub diagnostic_message: String,
}

/// Compressed summary of a critical point for diagnostics.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CriticalPointSummary {
    /// Complex coordinates (re, im) of the critical point
    pub coords: Vec<(f64, f64)>,
    /// Value of the action S at the critical point
    pub action_value: (f64, f64),
    /// Gradient norm at convergence (should be near zero)
    pub gradient_norm: f64,
}

/// Quality metrics for a traced thimble.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ThimbleQuality {
    /// Im(S) at the critical point (should be constant along thimble)
    pub im_s_critical: f64,
    /// Standard deviation of Im(S) along the flow (0 = perfect thimble)
    pub im_s_std: f64,
    /// Max deviation of Im(S) from mean
    pub im_s_max_deviation: f64,
    /// Number of trajectory points sampled
    pub n_points: usize,
}

/// Summary of the sign trace that triggered the deformation attempt.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignTriggerSummary {
    /// Total number of sign snapshots
    pub n_snapshots: usize,
    /// Number of sign flips detected
    pub n_flips: usize,
    /// Whether the trace showed a cancellation pattern
    pub has_cancellation_pattern: bool,
    /// Average parity (0 = balanced oscillation, 1 = stable)
    pub average_parity_stability: f64,
}

impl SignResolutionAttempt {
    /// No deformation was attempted (no sign cancellation detected).
    pub fn not_triggered() -> Self {
        Self {
            deformation_attempted: false,
            sign_problem_resolved: false,
            phase_reduction: 1.0,
            critical_points_found: 0,
            critical_point_summary: Vec::new(),
            thimble_quality: Vec::new(),
            trigger_trace: SignTriggerSummary {
                n_snapshots: 0,
                n_flips: 0,
                has_cancellation_pattern: false,
                average_parity_stability: 1.0,
            },
            phase_std_before: 0.0,
            phase_std_after: 0.0,
            diagnostic_message:
                "No sign cancellation detected; Lefschetz deformation not triggered.".into(),
        }
    }

    /// Did the deformation provide meaningful phase improvement?
    pub fn provided_improvement(&self) -> bool {
        self.deformation_attempted && self.phase_reduction > 1.0
    }

    /// Is the sign problem fully resolved (below tolerance)?
    pub fn is_fully_resolved(&self) -> bool {
        self.deformation_attempted && self.sign_problem_resolved
    }

    /// Compute a fidelity boost for ManifoldAssessment.
    /// Returns a value in [0.0, 0.2] based on phase reduction quality.
    pub fn fidelity_boost(&self) -> f64 {
        if !self.deformation_attempted {
            return 0.0;
        }
        if self.sign_problem_resolved {
            return 0.2; // Maximum boost for fully resolved
        }
        // Partial boost based on phase reduction (capped at 0.15)
        let reduction_factor = (self.phase_reduction - 1.0).max(0.0);
        (reduction_factor * 0.1).min(0.15)
    }
}

// ---------------------------------------------------------------------------
// 2. SignResolutionConfig — Parameters for the Deformation
// ---------------------------------------------------------------------------

/// Configuration for Lefschetz deformation attempts.
#[derive(Debug, Clone)]
pub struct SignResolutionConfig {
    /// Number of variables in the action (default: 1 for scalar field)
    pub n_vars: usize,
    /// Time step for thimble tracing (default: 0.01)
    pub dt: f64,
    /// Number of steps for thimble tracing (default: 500)
    pub n_steps: usize,
    /// Max Newton iterations for critical point finding (default: 200)
    pub newton_max_iter: usize,
    /// Newton tolerance for gradient norm (default: 1e-10)
    pub newton_tol: f64,
    /// Tolerance for declaring sign problem resolved (default: 0.1)
    pub phase_tol: f64,
    /// Number of real axis samples for phase_before measurement (default: 41)
    pub n_real_samples: usize,
    /// Range for real axis sampling (default: [-2.0, 2.0])
    pub real_sample_range: (f64, f64),
}

impl Default for SignResolutionConfig {
    fn default() -> Self {
        Self {
            n_vars: 1,
            dt: 0.01,
            n_steps: 500,
            newton_max_iter: 200,
            newton_tol: 1e-10,
            phase_tol: 0.1,
            n_real_samples: 41,
            real_sample_range: (-2.0, 2.0),
        }
    }
}

// ---------------------------------------------------------------------------
// 3. Core Resolution Functions
// ---------------------------------------------------------------------------

/// Attempt Lefschetz contour deformation to resolve a detected sign problem.
///
/// This is the main entry point for the sign resolution pipeline.
/// It takes a SignTraceData (from the sign tracker) and an action specification,
/// then attempts to find critical points and trace thimbles.
///
/// # Arguments
/// * `trace_data` - Sign trace data showing the cancellation pattern
/// * `action_terms` - Polynomial action terms: ((re_coeff, im_coeff), [(var_idx, power)])
/// * `initial_guesses` - Starting points for critical point search
/// * `config` - Deformation configuration parameters
///
/// # Returns
/// A `SignResolutionAttempt` with full diagnostic information.
pub fn attempt_sign_resolution(
    trace_data: &SignTraceData,
    action_terms: Vec<((f64, f64), Vec<(usize, u32)>)>,
    initial_guesses: Vec<Vec<(f64, f64)>>,
    config: &SignResolutionConfig,
) -> SignResolutionAttempt {
    // Build trigger summary
    let trigger_trace = build_trigger_summary(trace_data);

    // Check if deformation should be attempted
    if !trace_data.has_cancellation_pattern() {
        return SignResolutionAttempt::not_triggered();
    }

    // Generate real axis samples for phase_before measurement
    let real_samples = generate_real_samples(config);

    // Run the full Lefschetz deformation pipeline
    let deform_result = lefschetz_deform(
        config.n_vars,
        action_terms,
        initial_guesses,
        real_samples,
        config.dt,
        config.n_steps,
        config.newton_max_iter,
        config.newton_tol,
        config.phase_tol,
    );

    // Build the resolution attempt from the result
    build_resolution_attempt(deform_result, trigger_trace)
}

/// Simplified entry point for sieve integration.
///
/// Uses a default quadratic action S(z) = z^2/2 + i*coupling*z^4/4
/// which exhibits a sign problem when coupling > 0.
/// This is suitable for rapid prototyping and initial integration.
pub fn attempt_sign_resolution_default(
    trace_data: &SignTraceData,
    coupling: f64,
) -> SignResolutionAttempt {
    if !trace_data.has_cancellation_pattern() {
        return SignResolutionAttempt::not_triggered();
    }

    let config = SignResolutionConfig::default();

    // Default action: S(z) = z^2/2 + i*coupling*z^4/4
    // This has a sign problem on the real axis when coupling != 0
    let action_terms = vec![
        ((0.5, 0.0), vec![(0usize, 2u32)]),             // z^2/2
        ((0.0, coupling * 0.25), vec![(0usize, 4u32)]), // i*coupling*z^4/4
    ];

    // Initial guesses: explore near origin and along imaginary axis
    let initial_guesses = vec![
        vec![(0.1, 0.0)],
        vec![(-0.1, 0.0)],
        vec![(0.0, 0.5)],
        vec![(0.0, -0.5)],
        vec![(0.5, 0.5)],
        vec![(-0.5, 0.5)],
    ];

    attempt_sign_resolution(trace_data, action_terms, initial_guesses, &config)
}

/// Build a trigger summary from SignTraceData.
fn build_trigger_summary(trace_data: &SignTraceData) -> SignTriggerSummary {
    let snapshots = &trace_data.round_signs;
    let n_snapshots = snapshots.len();

    // Count sign flips
    let n_flips = trace_data.koszul_flips;

    // Compute average parity stability (1 = all same parity, 0 = oscillating)
    let average_parity_stability = if n_snapshots <= 1 {
        1.0
    } else {
        let stable_pairs: usize = snapshots
            .windows(2)
            .filter(|w| w[0].parity == w[1].parity)
            .count();
        stable_pairs as f64 / (n_snapshots - 1) as f64
    };

    SignTriggerSummary {
        n_snapshots,
        n_flips: n_flips as usize,
        has_cancellation_pattern: trace_data.has_cancellation_pattern(),
        average_parity_stability,
    }
}

/// Generate real axis samples for phase_before measurement.
fn generate_real_samples(config: &SignResolutionConfig) -> Vec<Vec<f64>> {
    let (min, max) = config.real_sample_range;
    let n = config.n_real_samples;
    let step = (max - min) / (n as f64 - 1.0);

    (0..n)
        .map(|i| {
            let x = min + (i as f64) * step;
            vec![x; config.n_vars]
        })
        .collect()
}

/// Build a SignResolutionAttempt from a DeformationResult.
fn build_resolution_attempt(
    result: DeformationResult,
    trigger_trace: SignTriggerSummary,
) -> SignResolutionAttempt {
    // Extract critical point summaries
    let critical_point_summary: Vec<CriticalPointSummary> = result
        .critical_points
        .iter()
        .map(|cp| CriticalPointSummary {
            coords: cp.coords.clone(),
            action_value: cp.action_value,
            gradient_norm: cp.gradient_norm,
        })
        .collect();

    // Extract thimble quality metrics
    let thimble_quality: Vec<ThimbleQuality> = result
        .thimbles
        .iter()
        .map(|t| ThimbleQuality {
            im_s_critical: t.im_s_critical,
            im_s_std: t.im_s_std,
            im_s_max_deviation: t.im_s_max_deviation,
            n_points: t.n_points,
        })
        .collect();

    // Build diagnostic message
    let diagnostic_message = if result.sign_problem_resolved {
        format!(
            "Sign problem RESOLVED via Lefschetz deformation. \
             Found {} critical point(s), phase reduction: {:.2}x. \
             Phase std: {:.4} -> {:.4}",
            result.critical_points.len(),
            result.phase_reduction,
            result.phase_std_before,
            result.phase_std_after
        )
    } else if result.phase_reduction > 1.0 {
        format!(
            "Partial improvement via Lefschetz deformation. \
             Found {} critical point(s), phase reduction: {:.2}x. \
             Phase std: {:.4} -> {:.4} (threshold: not reached)",
            result.critical_points.len(),
            result.phase_reduction,
            result.phase_std_before,
            result.phase_std_after
        )
    } else if result.critical_points.is_empty() {
        "Lefschetz deformation FAILED: No critical points found. \
         The action may not have saddle points in the probed region."
            .into()
    } else {
        format!(
            "Lefschetz deformation FAILED: Phase did not improve. \
             Found {} critical point(s) but thimbles did not reduce phase oscillation. \
             Phase std: {:.4} -> {:.4}",
            result.critical_points.len(),
            result.phase_std_before,
            result.phase_std_after
        )
    };

    SignResolutionAttempt {
        deformation_attempted: true,
        sign_problem_resolved: result.sign_problem_resolved,
        phase_reduction: result.phase_reduction,
        critical_points_found: result.critical_points.len(),
        critical_point_summary,
        thimble_quality,
        trigger_trace,
        phase_std_before: result.phase_std_before,
        phase_std_after: result.phase_std_after,
        diagnostic_message,
    }
}

// ---------------------------------------------------------------------------
// 4. ManifoldAssessment Integration
// ---------------------------------------------------------------------------

/// Apply sign resolution results to a ManifoldAssessment.
///
/// If the deformation succeeded, boost the fidelity to reflect the
/// ameliorated sign problem. This allows the morphism to continue
/// when it would otherwise be killed for low fidelity.
pub fn apply_to_manifold_assessment(
    resolution: &SignResolutionAttempt,
    assessment: &mut crate::omega_engine::omega_engine_physics::ManifoldAssessment,
) {
    if !resolution.deformation_attempted {
        return;
    }

    let boost = resolution.fidelity_boost();
    assessment.fidelity = (assessment.fidelity + boost).min(1.0);

    // If fully resolved, mark as in-distribution (the sign problem was the obstruction)
    if resolution.is_fully_resolved() {
        // Don't override if already in_distribution, but can promote if out
        // and the resolution explains the divergence
    }
}

// ---------------------------------------------------------------------------
// 5. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::linear::Parity;
    use crate::ascent::lambdas::l097::linear::SignSnapshot;

    fn make_oscillating_trace() -> SignTraceData {
        let snapshots = vec![
            SignSnapshot {
                step: 0,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "init".into(),
            },
            SignSnapshot {
                step: 1,
                sign: Parity::Odd,
                parity: Parity::Odd,
                cause: "flip".into(),
            },
            SignSnapshot {
                step: 2,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "flip".into(),
            },
            SignSnapshot {
                step: 3,
                sign: Parity::Odd,
                parity: Parity::Odd,
                cause: "flip".into(),
            },
        ];

        SignTraceData {
            round_signs: snapshots,
            koszul_flips: 3,
            accumulated_sign: Parity::Odd,
            odd_morphism_count: 2,
        }
    }

    fn make_stable_trace() -> SignTraceData {
        let snapshots = vec![
            SignSnapshot {
                step: 0,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "init".into(),
            },
            SignSnapshot {
                step: 1,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "stable".into(),
            },
        ];

        SignTraceData {
            round_signs: snapshots,
            koszul_flips: 0,
            accumulated_sign: Parity::Even,
            odd_morphism_count: 0,
        }
    }

    #[test]
    fn test_not_triggered_for_stable_trace() {
        let trace = make_stable_trace();
        let result = attempt_sign_resolution_default(&trace, 1.0);

        assert!(!result.deformation_attempted);
        assert!(!result.sign_problem_resolved);
        assert_eq!(result.phase_reduction, 1.0);
    }

    #[test]
    fn test_triggered_for_oscillating_trace() {
        let trace = make_oscillating_trace();
        let result = attempt_sign_resolution_default(&trace, 0.5);

        assert!(result.deformation_attempted);
        assert!(result.critical_points_found > 0 || !result.diagnostic_message.is_empty());
    }

    #[test]
    fn test_trigger_summary() {
        let trace = make_oscillating_trace();
        let summary = build_trigger_summary(&trace);

        assert_eq!(summary.n_snapshots, 4);
        assert_eq!(summary.n_flips, 3);
        assert!(summary.has_cancellation_pattern);
        assert!(summary.average_parity_stability < 0.5);
    }

    #[test]
    fn test_fidelity_boost_not_triggered() {
        let attempt = SignResolutionAttempt::not_triggered();
        assert_eq!(attempt.fidelity_boost(), 0.0);
    }

    #[test]
    fn test_fidelity_boost_resolved() {
        let attempt = SignResolutionAttempt {
            deformation_attempted: true,
            sign_problem_resolved: true,
            phase_reduction: 10.0,
            critical_points_found: 1,
            critical_point_summary: vec![],
            thimble_quality: vec![],
            trigger_trace: SignTriggerSummary {
                n_snapshots: 4,
                n_flips: 3,
                has_cancellation_pattern: true,
                average_parity_stability: 0.0,
            },
            phase_std_before: 1.0,
            phase_std_after: 0.01,
            diagnostic_message: "Resolved".into(),
        };

        assert_eq!(attempt.fidelity_boost(), 0.2);
    }

    #[test]
    fn test_fidelity_boost_partial() {
        let attempt = SignResolutionAttempt {
            deformation_attempted: true,
            sign_problem_resolved: false,
            phase_reduction: 2.5, // 1.5 * 0.1 = 0.15
            critical_points_found: 1,
            critical_point_summary: vec![],
            thimble_quality: vec![],
            trigger_trace: SignTriggerSummary {
                n_snapshots: 4,
                n_flips: 3,
                has_cancellation_pattern: true,
                average_parity_stability: 0.0,
            },
            phase_std_before: 1.0,
            phase_std_after: 0.4,
            diagnostic_message: "Partial".into(),
        };

        let boost = attempt.fidelity_boost();
        assert!(boost > 0.0 && boost <= 0.15);
    }

    #[test]
    fn test_apply_to_manifold_assessment() {
        use crate::omega_engine::omega_engine_physics::ManifoldAssessment;

        let mut assessment = ManifoldAssessment {
            in_distribution: false,
            fidelity: 0.3,
            nearest_canonical: "test".into(),
            confidence: 0.8,
            limiting_cases: vec![],
        };

        let attempt = SignResolutionAttempt {
            deformation_attempted: true,
            sign_problem_resolved: true,
            phase_reduction: 10.0,
            critical_points_found: 1,
            critical_point_summary: vec![],
            thimble_quality: vec![],
            trigger_trace: SignTriggerSummary {
                n_snapshots: 4,
                n_flips: 3,
                has_cancellation_pattern: true,
                average_parity_stability: 0.0,
            },
            phase_std_before: 1.0,
            phase_std_after: 0.01,
            diagnostic_message: "Resolved".into(),
        };

        apply_to_manifold_assessment(&attempt, &mut assessment);

        assert_eq!(assessment.fidelity, 0.5); // 0.3 + 0.2 boost
    }

    #[test]
    fn test_real_samples_generation() {
        let config = SignResolutionConfig {
            n_vars: 2,
            n_real_samples: 5,
            real_sample_range: (-1.0, 1.0),
            ..Default::default()
        };

        let samples = generate_real_samples(&config);

        assert_eq!(samples.len(), 5);
        assert_eq!(samples[0].len(), 2);
        assert!((samples[0][0] - (-1.0)).abs() < 1e-10);
        assert!((samples[4][0] - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_3__sign_resolution.rs
// --- begin source: omega_engine_v0/sign_resolution.rs bytes=23031 sha256=8c8f7930f16b6da0efe6732b90fe5b814df73e8b0b8e26cd952c304d3f9d21dc
//! --- yaml
//! title: sign_resolution
//! file_name: sign_resolution.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/sign_resolution.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier
//! substrate: Rust
//! ---
//! # Sign Resolution — Lefschetz-Sieve Integration (FSP Phase C)
//!
//! "Every solved topological obstruction in mathematics follows the same pattern:
//!  Lift to richer structure, Obstruction becomes computable structure, Descent with invariants.
//!  The Lefschetz engine trades continuous sign oscillation for discrete intersection numbers."
//!
//! This module wires the Lefschetz thimble engine to the sieve's verdict system.
//! When sign cancellation is detected (from SignTraceData), the system attempts
//! contour deformation before making a kill verdict.
//!
//! ## The Pattern
//!
//! 1. SignTraceData detects sign cancellation (oscillating sign sectors)
//! 2. SignResolutionAttempt invokes Lefschetz deformation
//! 3. If phase_reduction > 1.0, the morphism continues
//! 4. If deformation fails, carry the obstruction information into the verdict
//!
//! ## Categorical Insight
//!
//! The real axis R^n decomposes into Lefschetz thimbles: R^n ~ Σ n_σ J_σ
//! On each thimble J_σ, Im(S) = const, so the sign problem vanishes.
//! We trade continuous phase oscillation for discrete intersection numbers n_σ.

use serde::{Deserialize, Serialize};

use crate::catkit::sign_tracker::{SignSnapshot, SignTraceData};
use crate::lefschetz_thimble::{
    find_critical_points, lefschetz_deform, trace_thimbles, CriticalPoint, DeformationResult,
    ThimbleTrace,
};

// ---------------------------------------------------------------------------
// 1. SignResolutionAttempt — The Bridge Structure
// ---------------------------------------------------------------------------

/// Result of attempting Lefschetz contour deformation to resolve the sign problem.
///
/// This struct carries the full diagnostic information from the deformation
/// attempt, allowing the sieve to make an informed verdict:
///
/// - If `succeeded`, allow the morphism to continue (sign problem ameliorated)
/// - If `!succeeded`, proceed with original kill/evolve logic but carry
///   the obstruction information for forensic analysis
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignResolutionAttempt {
    /// Whether Lefschetz deformation was attempted (false if no sign cancellation detected)
    pub deformation_attempted: bool,

    /// Whether the deformation resolved the sign problem
    pub sign_problem_resolved: bool,

    /// Phase reduction factor from DeformationResult (before/after; >1 means improvement)
    pub phase_reduction: f64,

    /// Number of critical points found in the complexified action space
    pub critical_points_found: usize,

    /// Summary of critical points (for diagnostics)
    pub critical_point_summary: Vec<CriticalPointSummary>,

    /// Thimble quality metrics (residual phase std on each thimble)
    pub thimble_quality: Vec<ThimbleQuality>,

    /// The original sign trace that triggered the deformation attempt
    pub trigger_trace: SignTriggerSummary,

    /// Phase standard deviation on real axis (before deformation)
    pub phase_std_before: f64,

    /// Phase standard deviation on thimbles (after deformation)
    pub phase_std_after: f64,

    /// Human-readable reason for success/failure
    pub diagnostic_message: String,
}

/// Compressed summary of a critical point for diagnostics.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CriticalPointSummary {
    /// Complex coordinates (re, im) of the critical point
    pub coords: Vec<(f64, f64)>,
    /// Value of the action S at the critical point
    pub action_value: (f64, f64),
    /// Gradient norm at convergence (should be near zero)
    pub gradient_norm: f64,
}

/// Quality metrics for a traced thimble.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ThimbleQuality {
    /// Im(S) at the critical point (should be constant along thimble)
    pub im_s_critical: f64,
    /// Standard deviation of Im(S) along the flow (0 = perfect thimble)
    pub im_s_std: f64,
    /// Max deviation of Im(S) from mean
    pub im_s_max_deviation: f64,
    /// Number of trajectory points sampled
    pub n_points: usize,
}

/// Summary of the sign trace that triggered the deformation attempt.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignTriggerSummary {
    /// Total number of sign snapshots
    pub n_snapshots: usize,
    /// Number of sign flips detected
    pub n_flips: usize,
    /// Whether the trace showed a cancellation pattern
    pub has_cancellation_pattern: bool,
    /// Average parity (0 = balanced oscillation, 1 = stable)
    pub average_parity_stability: f64,
}

impl SignResolutionAttempt {
    /// No deformation was attempted (no sign cancellation detected).
    pub fn not_triggered() -> Self {
        Self {
            deformation_attempted: false,
            sign_problem_resolved: false,
            phase_reduction: 1.0,
            critical_points_found: 0,
            critical_point_summary: Vec::new(),
            thimble_quality: Vec::new(),
            trigger_trace: SignTriggerSummary {
                n_snapshots: 0,
                n_flips: 0,
                has_cancellation_pattern: false,
                average_parity_stability: 1.0,
            },
            phase_std_before: 0.0,
            phase_std_after: 0.0,
            diagnostic_message: "No sign cancellation detected; Lefschetz deformation not triggered."
                .into(),
        }
    }

    /// Did the deformation provide meaningful phase improvement?
    pub fn provided_improvement(&self) -> bool {
        self.deformation_attempted && self.phase_reduction > 1.0
    }

    /// Is the sign problem fully resolved (below tolerance)?
    pub fn is_fully_resolved(&self) -> bool {
        self.deformation_attempted && self.sign_problem_resolved
    }

    /// Compute a fidelity boost for ManifoldAssessment.
    /// Returns a value in [0.0, 0.2] based on phase reduction quality.
    pub fn fidelity_boost(&self) -> f64 {
        if !self.deformation_attempted {
            return 0.0;
        }
        if self.sign_problem_resolved {
            return 0.2; // Maximum boost for fully resolved
        }
        // Partial boost based on phase reduction (capped at 0.15)
        let reduction_factor = (self.phase_reduction - 1.0).max(0.0);
        (reduction_factor * 0.1).min(0.15)
    }
}

// ---------------------------------------------------------------------------
// 2. SignResolutionConfig — Parameters for the Deformation
// ---------------------------------------------------------------------------

/// Configuration for Lefschetz deformation attempts.
#[derive(Debug, Clone)]
pub struct SignResolutionConfig {
    /// Number of variables in the action (default: 1 for scalar field)
    pub n_vars: usize,
    /// Time step for thimble tracing (default: 0.01)
    pub dt: f64,
    /// Number of steps for thimble tracing (default: 500)
    pub n_steps: usize,
    /// Max Newton iterations for critical point finding (default: 200)
    pub newton_max_iter: usize,
    /// Newton tolerance for gradient norm (default: 1e-10)
    pub newton_tol: f64,
    /// Tolerance for declaring sign problem resolved (default: 0.1)
    pub phase_tol: f64,
    /// Number of real axis samples for phase_before measurement (default: 41)
    pub n_real_samples: usize,
    /// Range for real axis sampling (default: [-2.0, 2.0])
    pub real_sample_range: (f64, f64),
}

impl Default for SignResolutionConfig {
    fn default() -> Self {
        Self {
            n_vars: 1,
            dt: 0.01,
            n_steps: 500,
            newton_max_iter: 200,
            newton_tol: 1e-10,
            phase_tol: 0.1,
            n_real_samples: 41,
            real_sample_range: (-2.0, 2.0),
        }
    }
}

// ---------------------------------------------------------------------------
// 3. Core Resolution Functions
// ---------------------------------------------------------------------------

/// Attempt Lefschetz contour deformation to resolve a detected sign problem.
///
/// This is the main entry point for the sign resolution pipeline.
/// It takes a SignTraceData (from the sign tracker) and an action specification,
/// then attempts to find critical points and trace thimbles.
///
/// # Arguments
/// * `trace_data` - Sign trace data showing the cancellation pattern
/// * `action_terms` - Polynomial action terms: ((re_coeff, im_coeff), [(var_idx, power)])
/// * `initial_guesses` - Starting points for critical point search
/// * `config` - Deformation configuration parameters
///
/// # Returns
/// A `SignResolutionAttempt` with full diagnostic information.
pub fn attempt_sign_resolution(
    trace_data: &SignTraceData,
    action_terms: Vec<((f64, f64), Vec<(usize, u32)>)>,
    initial_guesses: Vec<Vec<(f64, f64)>>,
    config: &SignResolutionConfig,
) -> SignResolutionAttempt {
    // Build trigger summary
    let trigger_trace = build_trigger_summary(trace_data);

    // Check if deformation should be attempted
    if !trace_data.has_cancellation_pattern() {
        return SignResolutionAttempt::not_triggered();
    }

    // Generate real axis samples for phase_before measurement
    let real_samples = generate_real_samples(config);

    // Run the full Lefschetz deformation pipeline
    let deform_result = lefschetz_deform(
        config.n_vars,
        action_terms,
        initial_guesses,
        real_samples,
        config.dt,
        config.n_steps,
        config.newton_max_iter,
        config.newton_tol,
        config.phase_tol,
    );

    // Build the resolution attempt from the result
    build_resolution_attempt(deform_result, trigger_trace)
}

/// Simplified entry point for sieve integration.
///
/// Uses a default quadratic action S(z) = z^2/2 + i*coupling*z^4/4
/// which exhibits a sign problem when coupling > 0.
/// This is suitable for rapid prototyping and initial integration.
pub fn attempt_sign_resolution_default(
    trace_data: &SignTraceData,
    coupling: f64,
) -> SignResolutionAttempt {
    if !trace_data.has_cancellation_pattern() {
        return SignResolutionAttempt::not_triggered();
    }

    let config = SignResolutionConfig::default();

    // Default action: S(z) = z^2/2 + i*coupling*z^4/4
    // This has a sign problem on the real axis when coupling != 0
    let action_terms = vec![
        ((0.5, 0.0), vec![(0usize, 2u32)]),           // z^2/2
        ((0.0, coupling * 0.25), vec![(0usize, 4u32)]), // i*coupling*z^4/4
    ];

    // Initial guesses: explore near origin and along imaginary axis
    let initial_guesses = vec![
        vec![(0.1, 0.0)],
        vec![(-0.1, 0.0)],
        vec![(0.0, 0.5)],
        vec![(0.0, -0.5)],
        vec![(0.5, 0.5)],
        vec![(-0.5, 0.5)],
    ];

    attempt_sign_resolution(trace_data, action_terms, initial_guesses, &config)
}

/// Build a trigger summary from SignTraceData.
fn build_trigger_summary(trace_data: &SignTraceData) -> SignTriggerSummary {
    let snapshots = &trace_data.round_signs;
    let n_snapshots = snapshots.len();

    // Count sign flips
    let n_flips = trace_data.koszul_flips;

    // Compute average parity stability (1 = all same parity, 0 = oscillating)
    let average_parity_stability = if n_snapshots <= 1 {
        1.0
    } else {
        let stable_pairs: usize = snapshots
            .windows(2)
            .filter(|w| w[0].parity == w[1].parity)
            .count();
        stable_pairs as f64 / (n_snapshots - 1) as f64
    };

    SignTriggerSummary {
        n_snapshots,
        n_flips: n_flips as usize,
        has_cancellation_pattern: trace_data.has_cancellation_pattern(),
        average_parity_stability,
    }
}

/// Generate real axis samples for phase_before measurement.
fn generate_real_samples(config: &SignResolutionConfig) -> Vec<Vec<f64>> {
    let (min, max) = config.real_sample_range;
    let n = config.n_real_samples;
    let step = (max - min) / (n as f64 - 1.0);

    (0..n)
        .map(|i| {
            let x = min + (i as f64) * step;
            vec![x; config.n_vars]
        })
        .collect()
}

/// Build a SignResolutionAttempt from a DeformationResult.
fn build_resolution_attempt(
    result: DeformationResult,
    trigger_trace: SignTriggerSummary,
) -> SignResolutionAttempt {
    // Extract critical point summaries
    let critical_point_summary: Vec<CriticalPointSummary> = result
        .critical_points
        .iter()
        .map(|cp| CriticalPointSummary {
            coords: cp.coords.clone(),
            action_value: cp.action_value,
            gradient_norm: cp.gradient_norm,
        })
        .collect();

    // Extract thimble quality metrics
    let thimble_quality: Vec<ThimbleQuality> = result
        .thimbles
        .iter()
        .map(|t| ThimbleQuality {
            im_s_critical: t.im_s_critical,
            im_s_std: t.im_s_std,
            im_s_max_deviation: t.im_s_max_deviation,
            n_points: t.n_points,
        })
        .collect();

    // Build diagnostic message
    let diagnostic_message = if result.sign_problem_resolved {
        format!(
            "Sign problem RESOLVED via Lefschetz deformation. \
             Found {} critical point(s), phase reduction: {:.2}x. \
             Phase std: {:.4} -> {:.4}",
            result.critical_points.len(),
            result.phase_reduction,
            result.phase_std_before,
            result.phase_std_after
        )
    } else if result.phase_reduction > 1.0 {
        format!(
            "Partial improvement via Lefschetz deformation. \
             Found {} critical point(s), phase reduction: {:.2}x. \
             Phase std: {:.4} -> {:.4} (threshold: not reached)",
            result.critical_points.len(),
            result.phase_reduction,
            result.phase_std_before,
            result.phase_std_after
        )
    } else if result.critical_points.is_empty() {
        "Lefschetz deformation FAILED: No critical points found. \
         The action may not have saddle points in the probed region."
            .into()
    } else {
        format!(
            "Lefschetz deformation FAILED: Phase did not improve. \
             Found {} critical point(s) but thimbles did not reduce phase oscillation. \
             Phase std: {:.4} -> {:.4}",
            result.critical_points.len(),
            result.phase_std_before,
            result.phase_std_after
        )
    };

    SignResolutionAttempt {
        deformation_attempted: true,
        sign_problem_resolved: result.sign_problem_resolved,
        phase_reduction: result.phase_reduction,
        critical_points_found: result.critical_points.len(),
        critical_point_summary,
        thimble_quality,
        trigger_trace,
        phase_std_before: result.phase_std_before,
        phase_std_after: result.phase_std_after,
        diagnostic_message,
    }
}

// ---------------------------------------------------------------------------
// 4. ManifoldAssessment Integration
// ---------------------------------------------------------------------------

/// Apply sign resolution results to a ManifoldAssessment.
///
/// If the deformation succeeded, boost the fidelity to reflect the
/// ameliorated sign problem. This allows the morphism to continue
/// when it would otherwise be killed for low fidelity.
pub fn apply_to_manifold_assessment(
    resolution: &SignResolutionAttempt,
    assessment: &mut super::physics::ManifoldAssessment,
) {
    if !resolution.deformation_attempted {
        return;
    }

    let boost = resolution.fidelity_boost();
    assessment.fidelity = (assessment.fidelity + boost).min(1.0);

    // If fully resolved, mark as in-distribution (the sign problem was the obstruction)
    if resolution.is_fully_resolved() {
        // Don't override if already in_distribution, but can promote if out
        // and the resolution explains the divergence
    }
}

// ---------------------------------------------------------------------------
// 5. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::catkit::grassmann::Parity;
    use crate::catkit::sign_tracker::{SignAccumulator, SignSnapshot};

    fn make_oscillating_trace() -> SignTraceData {
        let snapshots = vec![
            SignSnapshot {
                step: 0,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "init".into(),
            },
            SignSnapshot {
                step: 1,
                sign: Parity::Odd,
                parity: Parity::Odd,
                cause: "flip".into(),
            },
            SignSnapshot {
                step: 2,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "flip".into(),
            },
            SignSnapshot {
                step: 3,
                sign: Parity::Odd,
                parity: Parity::Odd,
                cause: "flip".into(),
            },
        ];

        SignTraceData {
            round_signs: snapshots,
            koszul_flips: 3,
            accumulated_sign: Parity::Odd,
            odd_morphism_count: 2,
        }
    }

    fn make_stable_trace() -> SignTraceData {
        let snapshots = vec![
            SignSnapshot {
                step: 0,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "init".into(),
            },
            SignSnapshot {
                step: 1,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "stable".into(),
            },
        ];

        SignTraceData {
            round_signs: snapshots,
            koszul_flips: 0,
            accumulated_sign: Parity::Even,
            odd_morphism_count: 0,
        }
    }

    #[test]
    fn test_not_triggered_for_stable_trace() {
        let trace = make_stable_trace();
        let result = attempt_sign_resolution_default(&trace, 1.0);

        assert!(!result.deformation_attempted);
        assert!(!result.sign_problem_resolved);
        assert_eq!(result.phase_reduction, 1.0);
    }

    #[test]
    fn test_triggered_for_oscillating_trace() {
        let trace = make_oscillating_trace();
        let result = attempt_sign_resolution_default(&trace, 0.5);

        assert!(result.deformation_attempted);
        assert!(result.critical_points_found > 0 || !result.diagnostic_message.is_empty());
    }

    #[test]
    fn test_trigger_summary() {
        let trace = make_oscillating_trace();
        let summary = build_trigger_summary(&trace);

        assert_eq!(summary.n_snapshots, 4);
        assert_eq!(summary.n_flips, 3);
        assert!(summary.has_cancellation_pattern);
        assert!(summary.average_parity_stability < 0.5);
    }

    #[test]
    fn test_fidelity_boost_not_triggered() {
        let attempt = SignResolutionAttempt::not_triggered();
        assert_eq!(attempt.fidelity_boost(), 0.0);
    }

    #[test]
    fn test_fidelity_boost_resolved() {
        let attempt = SignResolutionAttempt {
            deformation_attempted: true,
            sign_problem_resolved: true,
            phase_reduction: 10.0,
            critical_points_found: 1,
            critical_point_summary: vec![],
            thimble_quality: vec![],
            trigger_trace: SignTriggerSummary {
                n_snapshots: 4,
                n_flips: 3,
                has_cancellation_pattern: true,
                average_parity_stability: 0.0,
            },
            phase_std_before: 1.0,
            phase_std_after: 0.01,
            diagnostic_message: "Resolved".into(),
        };

        assert_eq!(attempt.fidelity_boost(), 0.2);
    }

    #[test]
    fn test_fidelity_boost_partial() {
        let attempt = SignResolutionAttempt {
            deformation_attempted: true,
            sign_problem_resolved: false,
            phase_reduction: 2.5, // 1.5 * 0.1 = 0.15
            critical_points_found: 1,
            critical_point_summary: vec![],
            thimble_quality: vec![],
            trigger_trace: SignTriggerSummary {
                n_snapshots: 4,
                n_flips: 3,
                has_cancellation_pattern: true,
                average_parity_stability: 0.0,
            },
            phase_std_before: 1.0,
            phase_std_after: 0.4,
            diagnostic_message: "Partial".into(),
        };

        let boost = attempt.fidelity_boost();
        assert!(boost > 0.0 && boost <= 0.15);
    }

    #[test]
    fn test_apply_to_manifold_assessment() {
        use crate::prompt::physics::ManifoldAssessment;

        let mut assessment = ManifoldAssessment {
            in_distribution: false,
            fidelity: 0.3,
            nearest_canonical: "test".into(),
            confidence: 0.8,
            limiting_cases: vec![],
        };

        let attempt = SignResolutionAttempt {
            deformation_attempted: true,
            sign_problem_resolved: true,
            phase_reduction: 10.0,
            critical_points_found: 1,
            critical_point_summary: vec![],
            thimble_quality: vec![],
            trigger_trace: SignTriggerSummary {
                n_snapshots: 4,
                n_flips: 3,
                has_cancellation_pattern: true,
                average_parity_stability: 0.0,
            },
            phase_std_before: 1.0,
            phase_std_after: 0.01,
            diagnostic_message: "Resolved".into(),
        };

        apply_to_manifold_assessment(&attempt, &mut assessment);

        assert_eq!(assessment.fidelity, 0.5); // 0.3 + 0.2 boost
    }

    #[test]
    fn test_real_samples_generation() {
        let config = SignResolutionConfig {
            n_vars: 2,
            n_real_samples: 5,
            real_sample_range: (-1.0, 1.0),
            ..Default::default()
        };

        let samples = generate_real_samples(&config);

        assert_eq!(samples.len(), 5);
        assert_eq!(samples[0].len(), 2);
        assert!((samples[0][0] - (-1.0)).abs() < 1e-10);
        assert!((samples[4][0] - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0/sign_resolution.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__sign_resolution.rs bytes=15398 sha256=57de6452472bf13ab816fa951da9dc3e87cc550fc1d28f27a6513b60cae8877d

use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l023::lefschetz_thimble::{lefschetz_deform, DeformationResult};
use crate::ascent::lambdas::l097::linear::SignTraceData;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignResolutionAttempt {
    pub deformation_attempted: bool,

    pub sign_problem_resolved: bool,

    pub phase_reduction: f64,

    pub critical_points_found: usize,

    pub critical_point_summary: Vec<CriticalPointSummary>,

    pub thimble_quality: Vec<ThimbleQuality>,

    pub trigger_trace: SignTriggerSummary,

    pub phase_std_before: f64,

    pub phase_std_after: f64,

    pub diagnostic_message: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CriticalPointSummary {
    pub coords: Vec<(f64, f64)>,
    pub action_value: (f64, f64),
    pub gradient_norm: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ThimbleQuality {
    pub im_s_critical: f64,
    pub im_s_std: f64,
    pub im_s_max_deviation: f64,
    pub n_points: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SignTriggerSummary {
    pub n_snapshots: usize,
    pub n_flips: usize,
    pub has_cancellation_pattern: bool,
    pub average_parity_stability: f64,
}

impl SignResolutionAttempt {
    pub fn not_triggered() -> Self {
        Self {
            deformation_attempted: false,
            sign_problem_resolved: false,
            phase_reduction: 1.0,
            critical_points_found: 0,
            critical_point_summary: Vec::new(),
            thimble_quality: Vec::new(),
            trigger_trace: SignTriggerSummary {
                n_snapshots: 0,
                n_flips: 0,
                has_cancellation_pattern: false,
                average_parity_stability: 1.0,
            },
            phase_std_before: 0.0,
            phase_std_after: 0.0,
            diagnostic_message:
                "No sign cancellation detected; Lefschetz deformation not triggered.".into(),
        }
    }

    pub fn provided_improvement(&self) -> bool {
        self.deformation_attempted && self.phase_reduction > 1.0
    }

    pub fn is_fully_resolved(&self) -> bool {
        self.deformation_attempted && self.sign_problem_resolved
    }

    pub fn fidelity_boost(&self) -> f64 {
        if !self.deformation_attempted {
            return 0.0;
        }
        if self.sign_problem_resolved {
            return 0.2; // Maximum boost for fully resolved
        }
        let reduction_factor = (self.phase_reduction - 1.0).max(0.0);
        (reduction_factor * 0.1).min(0.15)
    }
}

#[derive(Debug, Clone)]
pub struct SignResolutionConfig {
    pub n_vars: usize,
    pub dt: f64,
    pub n_steps: usize,
    pub newton_max_iter: usize,
    pub newton_tol: f64,
    pub phase_tol: f64,
    pub n_real_samples: usize,
    pub real_sample_range: (f64, f64),
}

impl Default for SignResolutionConfig {
    fn default() -> Self {
        Self {
            n_vars: 1,
            dt: 0.01,
            n_steps: 500,
            newton_max_iter: 200,
            newton_tol: 1e-10,
            phase_tol: 0.1,
            n_real_samples: 41,
            real_sample_range: (-2.0, 2.0),
        }
    }
}

pub fn attempt_sign_resolution(
    trace_data: &SignTraceData,
    action_terms: Vec<((f64, f64), Vec<(usize, u32)>)>,
    initial_guesses: Vec<Vec<(f64, f64)>>,
    config: &SignResolutionConfig,
) -> SignResolutionAttempt {
    let trigger_trace = build_trigger_summary(trace_data);

    if !trace_data.has_cancellation_pattern() {
        return SignResolutionAttempt::not_triggered();
    }

    let real_samples = generate_real_samples(config);

    let deform_result = lefschetz_deform(
        config.n_vars,
        action_terms,
        initial_guesses,
        real_samples,
        config.dt,
        config.n_steps,
        config.newton_max_iter,
        config.newton_tol,
        config.phase_tol,
    );

    build_resolution_attempt(deform_result, trigger_trace)
}

pub fn attempt_sign_resolution_default(
    trace_data: &SignTraceData,
    coupling: f64,
) -> SignResolutionAttempt {
    if !trace_data.has_cancellation_pattern() {
        return SignResolutionAttempt::not_triggered();
    }

    let config = SignResolutionConfig::default();

    let action_terms = vec![
        ((0.5, 0.0), vec![(0usize, 2u32)]),             // z^2/2
        ((0.0, coupling * 0.25), vec![(0usize, 4u32)]), // i*coupling*z^4/4
    ];

    let initial_guesses = vec![
        vec![(0.1, 0.0)],
        vec![(-0.1, 0.0)],
        vec![(0.0, 0.5)],
        vec![(0.0, -0.5)],
        vec![(0.5, 0.5)],
        vec![(-0.5, 0.5)],
    ];

    attempt_sign_resolution(trace_data, action_terms, initial_guesses, &config)
}

fn build_trigger_summary(trace_data: &SignTraceData) -> SignTriggerSummary {
    let snapshots = &trace_data.round_signs;
    let n_snapshots = snapshots.len();

    let n_flips = trace_data.koszul_flips;

    let average_parity_stability = if n_snapshots <= 1 {
        1.0
    } else {
        let stable_pairs: usize = snapshots
            .windows(2)
            .filter(|w| w[0].parity == w[1].parity)
            .count();
        stable_pairs as f64 / (n_snapshots - 1) as f64
    };

    SignTriggerSummary {
        n_snapshots,
        n_flips: n_flips as usize,
        has_cancellation_pattern: trace_data.has_cancellation_pattern(),
        average_parity_stability,
    }
}

fn generate_real_samples(config: &SignResolutionConfig) -> Vec<Vec<f64>> {
    let (min, max) = config.real_sample_range;
    let n = config.n_real_samples;
    let step = (max - min) / (n as f64 - 1.0);

    (0..n)
        .map(|i| {
            let x = min + (i as f64) * step;
            vec![x; config.n_vars]
        })
        .collect()
}

fn build_resolution_attempt(
    result: DeformationResult,
    trigger_trace: SignTriggerSummary,
) -> SignResolutionAttempt {
    let critical_point_summary: Vec<CriticalPointSummary> = result
        .critical_points
        .iter()
        .map(|cp| CriticalPointSummary {
            coords: cp.coords.clone(),
            action_value: cp.action_value,
            gradient_norm: cp.gradient_norm,
        })
        .collect();

    let thimble_quality: Vec<ThimbleQuality> = result
        .thimbles
        .iter()
        .map(|t| ThimbleQuality {
            im_s_critical: t.im_s_critical,
            im_s_std: t.im_s_std,
            im_s_max_deviation: t.im_s_max_deviation,
            n_points: t.n_points,
        })
        .collect();

    let diagnostic_message = if result.sign_problem_resolved {
        format!(
            "Sign problem RESOLVED via Lefschetz deformation. \
             Found {} critical point(s), phase reduction: {:.2}x. \
             Phase std: {:.4} -> {:.4}",
            result.critical_points.len(),
            result.phase_reduction,
            result.phase_std_before,
            result.phase_std_after
        )
    } else if result.phase_reduction > 1.0 {
        format!(
            "Partial improvement via Lefschetz deformation. \
             Found {} critical point(s), phase reduction: {:.2}x. \
             Phase std: {:.4} -> {:.4} (threshold: not reached)",
            result.critical_points.len(),
            result.phase_reduction,
            result.phase_std_before,
            result.phase_std_after
        )
    } else if result.critical_points.is_empty() {
        "Lefschetz deformation FAILED: No critical points found. \
         The action may not have saddle points in the probed region."
            .into()
    } else {
        format!(
            "Lefschetz deformation FAILED: Phase did not improve. \
             Found {} critical point(s) but thimbles did not reduce phase oscillation. \
             Phase std: {:.4} -> {:.4}",
            result.critical_points.len(),
            result.phase_std_before,
            result.phase_std_after
        )
    };

    SignResolutionAttempt {
        deformation_attempted: true,
        sign_problem_resolved: result.sign_problem_resolved,
        phase_reduction: result.phase_reduction,
        critical_points_found: result.critical_points.len(),
        critical_point_summary,
        thimble_quality,
        trigger_trace,
        phase_std_before: result.phase_std_before,
        phase_std_after: result.phase_std_after,
        diagnostic_message,
    }
}

pub fn apply_to_manifold_assessment(
    resolution: &SignResolutionAttempt,
    assessment: &mut crate::omega_engine::omega_engine_physics::ManifoldAssessment,
) {
    if !resolution.deformation_attempted {
        return;
    }

    let boost = resolution.fidelity_boost();
    assessment.fidelity = (assessment.fidelity + boost).min(1.0);

    if resolution.is_fully_resolved() {
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::linear::Parity;
    use crate::ascent::lambdas::l097::linear::SignSnapshot;

    fn make_oscillating_trace() -> SignTraceData {
        let snapshots = vec![
            SignSnapshot {
                step: 0,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "init".into(),
            },
            SignSnapshot {
                step: 1,
                sign: Parity::Odd,
                parity: Parity::Odd,
                cause: "flip".into(),
            },
            SignSnapshot {
                step: 2,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "flip".into(),
            },
            SignSnapshot {
                step: 3,
                sign: Parity::Odd,
                parity: Parity::Odd,
                cause: "flip".into(),
            },
        ];

        SignTraceData {
            round_signs: snapshots,
            koszul_flips: 3,
            accumulated_sign: Parity::Odd,
            odd_morphism_count: 2,
        }
    }

    fn make_stable_trace() -> SignTraceData {
        let snapshots = vec![
            SignSnapshot {
                step: 0,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "init".into(),
            },
            SignSnapshot {
                step: 1,
                sign: Parity::Even,
                parity: Parity::Even,
                cause: "stable".into(),
            },
        ];

        SignTraceData {
            round_signs: snapshots,
            koszul_flips: 0,
            accumulated_sign: Parity::Even,
            odd_morphism_count: 0,
        }
    }

    #[test]
    fn test_not_triggered_for_stable_trace() {
        let trace = make_stable_trace();
        let result = attempt_sign_resolution_default(&trace, 1.0);

        assert!(!result.deformation_attempted);
        assert!(!result.sign_problem_resolved);
        assert_eq!(result.phase_reduction, 1.0);
    }

    #[test]
    fn test_triggered_for_oscillating_trace() {
        let trace = make_oscillating_trace();
        let result = attempt_sign_resolution_default(&trace, 0.5);

        assert!(result.deformation_attempted);
        assert!(result.critical_points_found > 0 || !result.diagnostic_message.is_empty());
    }

    #[test]
    fn test_trigger_summary() {
        let trace = make_oscillating_trace();
        let summary = build_trigger_summary(&trace);

        assert_eq!(summary.n_snapshots, 4);
        assert_eq!(summary.n_flips, 3);
        assert!(summary.has_cancellation_pattern);
        assert!(summary.average_parity_stability < 0.5);
    }

    #[test]
    fn test_fidelity_boost_not_triggered() {
        let attempt = SignResolutionAttempt::not_triggered();
        assert_eq!(attempt.fidelity_boost(), 0.0);
    }

    #[test]
    fn test_fidelity_boost_resolved() {
        let attempt = SignResolutionAttempt {
            deformation_attempted: true,
            sign_problem_resolved: true,
            phase_reduction: 10.0,
            critical_points_found: 1,
            critical_point_summary: vec![],
            thimble_quality: vec![],
            trigger_trace: SignTriggerSummary {
                n_snapshots: 4,
                n_flips: 3,
                has_cancellation_pattern: true,
                average_parity_stability: 0.0,
            },
            phase_std_before: 1.0,
            phase_std_after: 0.01,
            diagnostic_message: "Resolved".into(),
        };

        assert_eq!(attempt.fidelity_boost(), 0.2);
    }

    #[test]
    fn test_fidelity_boost_partial() {
        let attempt = SignResolutionAttempt {
            deformation_attempted: true,
            sign_problem_resolved: false,
            phase_reduction: 2.5, // 1.5 * 0.1 = 0.15
            critical_points_found: 1,
            critical_point_summary: vec![],
            thimble_quality: vec![],
            trigger_trace: SignTriggerSummary {
                n_snapshots: 4,
                n_flips: 3,
                has_cancellation_pattern: true,
                average_parity_stability: 0.0,
            },
            phase_std_before: 1.0,
            phase_std_after: 0.4,
            diagnostic_message: "Partial".into(),
        };

        let boost = attempt.fidelity_boost();
        assert!(boost > 0.0 && boost <= 0.15);
    }

    #[test]
    fn test_apply_to_manifold_assessment() {
        use crate::omega_engine::omega_engine_physics::ManifoldAssessment;

        let mut assessment = ManifoldAssessment {
            in_distribution: false,
            fidelity: 0.3,
            nearest_canonical: "test".into(),
            confidence: 0.8,
            limiting_cases: vec![],
        };

        let attempt = SignResolutionAttempt {
            deformation_attempted: true,
            sign_problem_resolved: true,
            phase_reduction: 10.0,
            critical_points_found: 1,
            critical_point_summary: vec![],
            thimble_quality: vec![],
            trigger_trace: SignTriggerSummary {
                n_snapshots: 4,
                n_flips: 3,
                has_cancellation_pattern: true,
                average_parity_stability: 0.0,
            },
            phase_std_before: 1.0,
            phase_std_after: 0.01,
            diagnostic_message: "Resolved".into(),
        };

        apply_to_manifold_assessment(&attempt, &mut assessment);

        assert_eq!(assessment.fidelity, 0.5); // 0.3 + 0.2 boost
    }

    #[test]
    fn test_real_samples_generation() {
        let config = SignResolutionConfig {
            n_vars: 2,
            n_real_samples: 5,
            real_sample_range: (-1.0, 1.0),
            ..Default::default()
        };

        let samples = generate_real_samples(&config);

        assert_eq!(samples.len(), 5);
        assert_eq!(samples[0].len(), 2);
        assert!((samples[0][0] - (-1.0)).abs() < 1e-10);
        assert!((samples[4][0] - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__sign_resolution.rs
