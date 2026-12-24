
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
