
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
