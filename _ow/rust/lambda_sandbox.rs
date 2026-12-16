// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__lambda_sandbox.rs bytes=5129 sha256=97f0ca0b7cfe40abf5c3e8e27031b37dd30d427a75a5dfdb94d5d2a5bd5ae3dc
//! --- yaml
//! title: lambda_sandbox
//! file_name: lambda_sandbox.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/omega_engine/lambda_sandbox.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: Autopoietic Growth
//! substrate: Rust
//! lambda: L108
//! tower_address: ascent/lambdas/l108/lambda_sandbox.rs
//! content_hash: 5ee03b599a6c8110c7e2b9fd228126cbb45d6769eca971310bc5207a1cdb35f1
//! version: 1
//! ---
//!
//! Margarita Sandbox - isolated pure functional evaluation environment
//! for candidate lambdas and genomes.

use serde::{Deserialize, Serialize};

/// The output of evaluating a candidate lambda or genome in the Margarita Sandbox.
/// The Margarita Sandbox is a completely isolated environment for pure functional evaluation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SandboxReport {
    /// ID of the lambda or genome being evaluated
    pub candidate_id: String,

    /// True if the lambda successfully executed without crashing or violating type bounds
    pub execution_success: bool,

    /// Wall-clock or normalized runtime in milliseconds
    pub runtime_ms: f64,

    /// Estimated memory profile / token usage overhead
    pub memory_overhead_kb: f64,

    /// Measured coherence of the reasoning using the L108 $|| \\delta \\sigma ||_1$ metric.
    /// Lower is better (fewer topological contradictions).
    pub coherence_l1_norm: f64,

    /// Determinism score [0.0, 1.0].
    /// 1.0 means the lambda produced the exact same topological output over multiple runs.
    pub determinism_score: f64,

    /// Detailed error message if `execution_success` is false.
    pub error_trace: Option<String>,
}

impl SandboxReport {
    /// Evaluates whether this candidate meets the minimum survival criteria
    /// to be considered for registration or further mutation.
    pub fn meets_survival_threshold(&self) -> bool {
        if !self.execution_success {
            return false;
        }

        // Strict deterministic requirement for mathematical lambdas
        if self.determinism_score < 0.95 {
            return false;
        }

        // L1 coherence norm must be bounded (e.g., no massive contradictions)
        if self.coherence_l1_norm > 10.0 {
            return false;
        }

        true
    }
}

/// The evaluator trait for the Margarita Sandbox.
/// This allows different backends (e.g., Python subprocess, WebAssembly, or pure Rust)
/// to execute the lambda and yield a standard report.
pub trait SandboxEvaluator {
    /// Evaluate a raw code body (e.g. Python function) in isolation.
    fn evaluate_code(&self, candidate_id: &str, code_body: &str) -> SandboxReport;

    /// Evaluate a sequence of already-registered lambdas (a Genome).
    fn evaluate_genome(&self, candidate_id: &str, genome: &[String]) -> SandboxReport;
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_report(success: bool, determinism: f64, l1_norm: f64) -> SandboxReport {
        SandboxReport {
            candidate_id: "test".into(),
            execution_success: success,
            runtime_ms: 10.0,
            memory_overhead_kb: 128.0,
            coherence_l1_norm: l1_norm,
            determinism_score: determinism,
            error_trace: None,
        }
    }

    #[test]
    fn test_passing_report_meets_threshold() {
        let report = make_report(true, 1.0, 0.5);
        assert!(report.meets_survival_threshold());
    }

    #[test]
    fn test_failed_execution_rejects() {
        let report = make_report(false, 1.0, 0.5);
        assert!(!report.meets_survival_threshold());
    }

    #[test]
    fn test_low_determinism_rejects() {
        let report = make_report(true, 0.5, 0.5);
        assert!(!report.meets_survival_threshold());
    }

    #[test]
    fn test_high_l1_norm_rejects() {
        let report = make_report(true, 1.0, 15.0);
        assert!(!report.meets_survival_threshold());
    }

    #[test]
    fn test_boundary_determinism_rejects() {
        // 0.95 is the threshold, values below should reject
        let report = make_report(true, 0.94, 1.0);
        assert!(!report.meets_survival_threshold());
    }

    #[test]
    fn test_boundary_determinism_passes() {
        let report = make_report(true, 0.95, 1.0);
        assert!(report.meets_survival_threshold());
    }

    #[test]
    fn test_boundary_l1_norm_rejects() {
        // 10.0 is the threshold, values above should reject
        let report = make_report(true, 1.0, 10.1);
        assert!(!report.meets_survival_threshold());
    }

    #[test]
    fn test_serialization_roundtrip() {
        let report = make_report(true, 0.99, 2.5);
        let json = serde_json::to_string(&report).unwrap();
        let deserialized: SandboxReport = serde_json::from_str(&json).unwrap();
        assert_eq!(deserialized.candidate_id, "test");
        assert!(deserialized.execution_success);
        assert!((deserialized.determinism_score - 0.99).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__lambda_sandbox.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__lambda_sandbox.rs bytes=3004 sha256=e6b42b8efc4a2e946d48e05cfc91f36860ec93ecf17f2d29a6e86be728cd4c27

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SandboxReport {
    pub candidate_id: String,

    pub execution_success: bool,

    pub runtime_ms: f64,

    pub memory_overhead_kb: f64,

    pub coherence_l1_norm: f64,

    pub determinism_score: f64,

    pub error_trace: Option<String>,
}

impl SandboxReport {
    pub fn meets_survival_threshold(&self) -> bool {
        if !self.execution_success {
            return false;
        }

        if self.determinism_score < 0.95 {
            return false;
        }

        if self.coherence_l1_norm > 10.0 {
            return false;
        }

        true
    }
}

pub trait SandboxEvaluator {
    fn evaluate_code(&self, candidate_id: &str, code_body: &str) -> SandboxReport;

    fn evaluate_genome(&self, candidate_id: &str, genome: &[String]) -> SandboxReport;
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_report(success: bool, determinism: f64, l1_norm: f64) -> SandboxReport {
        SandboxReport {
            candidate_id: "test".into(),
            execution_success: success,
            runtime_ms: 10.0,
            memory_overhead_kb: 128.0,
            coherence_l1_norm: l1_norm,
            determinism_score: determinism,
            error_trace: None,
        }
    }

    #[test]
    fn test_passing_report_meets_threshold() {
        let report = make_report(true, 1.0, 0.5);
        assert!(report.meets_survival_threshold());
    }

    #[test]
    fn test_failed_execution_rejects() {
        let report = make_report(false, 1.0, 0.5);
        assert!(!report.meets_survival_threshold());
    }

    #[test]
    fn test_low_determinism_rejects() {
        let report = make_report(true, 0.5, 0.5);
        assert!(!report.meets_survival_threshold());
    }

    #[test]
    fn test_high_l1_norm_rejects() {
        let report = make_report(true, 1.0, 15.0);
        assert!(!report.meets_survival_threshold());
    }

    #[test]
    fn test_boundary_determinism_rejects() {
        let report = make_report(true, 0.94, 1.0);
        assert!(!report.meets_survival_threshold());
    }

    #[test]
    fn test_boundary_determinism_passes() {
        let report = make_report(true, 0.95, 1.0);
        assert!(report.meets_survival_threshold());
    }

    #[test]
    fn test_boundary_l1_norm_rejects() {
        let report = make_report(true, 1.0, 10.1);
        assert!(!report.meets_survival_threshold());
    }

    #[test]
    fn test_serialization_roundtrip() {
        let report = make_report(true, 0.99, 2.5);
        let json = serde_json::to_string(&report).unwrap();
        let deserialized: SandboxReport = serde_json::from_str(&json).unwrap();
        assert_eq!(deserialized.candidate_id, "test");
        assert!(deserialized.execution_success);
        assert!((deserialized.determinism_score - 0.99).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__lambda_sandbox.rs
