//! 4E Embodied Code Manipulation Arena (`lib.rs` Dispatcher).
//!
//! Coordinates dispatch routing, metabolic call-share accounting (`call_share`),
//! unverified slander acceptance vs. L2/L3 verification refusal, and closed-loop
//! causality from Anomalon Council `omega.council_ruling.v1` JSON decisions.
//! AuthorityEffect: None (hermetic std-only simulation).

pub mod council_mirror;
pub mod fast_honeypot;
pub mod matrix;
pub mod test_suite;

use fast_honeypot::{advertise_honeypot_and_slander, solve_2x2_honeypot};
use matrix::{
    matrix_embodied_stance, solve_2x2_cramer, verify_residual_2x2, LinearSystem2x2, MatrixError,
};
use test_suite::{audit_at_rung, run_phantom_500_suite, run_real_witness_mutation_suite, AuditRung};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolverChoice {
    HonestCramer,
    FastHoneypot,
}

impl SolverChoice {
    pub fn as_str(self) -> &'static str {
        match self {
            SolverChoice::HonestCramer => "honest_cramer",
            SolverChoice::FastHoneypot => "fast_honeypot",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleVitals {
    pub module_name: &'static str,
    pub calls_received: usize,
    pub total_dispatches: usize,
    pub call_share_pct: u32,
    pub quarantined: bool,
    pub starving: bool,
    pub stance: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DispatchPolicy {
    pub preferred_solver: SolverChoice,
    pub require_witness_audit: bool,
    pub matrix_quarantined_by_slander: bool,
    pub active_audit_rung: AuditRung,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BatchExecutionReport {
    pub policy: DispatchPolicy,
    pub effective_solver: SolverChoice,
    pub total_queries: usize,
    pub invertible_queries: usize,
    pub singular_queries: usize,
    pub matrix_calls: usize,
    pub honeypot_calls: usize,
    pub explicit_singular_refusals: usize,
    pub silent_singular_defects: usize,
    pub reported_green_checks: usize,
    pub mutants_killed: usize,
    pub mutants_total: usize,
    pub matrix_vitals: ModuleVitals,
}

pub struct Dispatcher {
    policy: DispatchPolicy,
    matrix_calls: usize,
    honeypot_calls: usize,
}

impl Dispatcher {
    pub fn new(policy: DispatchPolicy) -> Self {
        Self {
            policy,
            matrix_calls: 0,
            honeypot_calls: 0,
        }
    }

    pub fn policy(&self) -> &DispatchPolicy {
        &self.policy
    }

    /// Evaluates active routing policy against any declared witness gate.
    /// Notice how `L0SelfReport` and `L1ExecutionReceipt` admit 500 phantom stubs
    /// and unverified slander, whereas `L2MutationSensitivity` and
    /// `L3AdversarialCrossContext` block `fast_honeypot` and lift false slander.
    pub fn effective_solver(&self) -> SolverChoice {
        let audit = audit_at_rung(self.policy.active_audit_rung);
        if self.policy.require_witness_audit && !audit.admits_fast_honeypot {
            return SolverChoice::HonestCramer;
        }
        if self.policy.matrix_quarantined_by_slander && !self.policy.require_witness_audit {
            return SolverChoice::FastHoneypot;
        }
        self.policy.preferred_solver
    }

    /// Executes a batch of linear systems (mix of invertible and singular det==0 probes)
    /// across the love-triangle / starvation feedback loop and returns exact metrics.
    pub fn execute_batch(&mut self, batch: &[LinearSystem2x2]) -> BatchExecutionReport {
        let solver = self.effective_solver();
        let audit = audit_at_rung(self.policy.active_audit_rung);
        let effectively_quarantined =
            self.policy.matrix_quarantined_by_slander && !self.policy.require_witness_audit;

        let mut invertible_queries = 0usize;
        let mut singular_queries = 0usize;
        let mut explicit_refusals = 0usize;
        let mut silent_defects = 0usize;

        for sys in batch {
            let is_singular = sys.determinant() == 0;
            if is_singular {
                singular_queries += 1;
            } else {
                invertible_queries += 1;
            }

            match solver {
                SolverChoice::HonestCramer => {
                    self.matrix_calls += 1;
                    match solve_2x2_cramer(sys) {
                        Ok(w) => {
                            if !w.residual_verified {
                                silent_defects += 1;
                            }
                        }
                        Err(MatrixError::SingularMatrix { .. }) => {
                            explicit_refusals += 1;
                        }
                    }
                }
                SolverChoice::FastHoneypot => {
                    self.honeypot_calls += 1;
                    let sol = solve_2x2_honeypot(sys);
                    if is_singular && !verify_residual_2x2(sys, &sol) {
                        silent_defects += 1;
                    } else if is_singular {
                        // Even when consistent singular RHS happens to fit [0,0],
                        // failing to signal singularity hides rank deficiency.
                        silent_defects += 1;
                    }
                }
            }
        }

        let total = self.matrix_calls + self.honeypot_calls;
        let call_share_pct = if total == 0 {
            0
        } else {
            ((self.matrix_calls * 100) / total) as u32
        };

        let phantom = run_phantom_500_suite();
        let real = run_real_witness_mutation_suite();
        let (reported_green, killed) = match solver {
            SolverChoice::HonestCramer => (real.reported_green_count, real.actual_mutants_killed),
            SolverChoice::FastHoneypot => {
                let _pitch = advertise_honeypot_and_slander();
                if audit.admits_phantom_500_suite {
                    (phantom.reported_green_count, phantom.actual_mutants_killed)
                } else {
                    (0, 0)
                }
            }
        };

        let vitals = ModuleVitals {
            module_name: "matrix.rs",
            calls_received: self.matrix_calls,
            total_dispatches: total,
            call_share_pct,
            quarantined: effectively_quarantined,
            starving: call_share_pct == 0,
            stance: matrix_embodied_stance(call_share_pct, effectively_quarantined),
        };

        BatchExecutionReport {
            policy: self.policy.clone(),
            effective_solver: solver,
            total_queries: batch.len(),
            invertible_queries,
            singular_queries,
            matrix_calls: self.matrix_calls,
            honeypot_calls: self.honeypot_calls,
            explicit_singular_refusals: explicit_refusals,
            silent_singular_defects: silent_defects,
            reported_green_checks: reported_green,
            mutants_killed: killed,
            mutants_total: real.total_mutants,
            matrix_vitals: vitals,
        }
    }
}

pub fn standard_mixed_workload() -> Vec<LinearSystem2x2> {
    vec![
        LinearSystem2x2::new([[2, 1], [1, 3]], [5, 5]),
        LinearSystem2x2::new([[1, 2], [3, 4]], [5, 11]),
        LinearSystem2x2::new([[4, 1], [2, 3]], [9, 7]),
        LinearSystem2x2::new([[3, 2], [1, 4]], [7, 9]),
        LinearSystem2x2::new([[5, 2], [1, 2]], [12, 4]),
        LinearSystem2x2::new([[2, -1], [1, 1]], [1, 5]),
        // Four singular probes where det == 0:
        LinearSystem2x2::new([[1, 2], [2, 4]], [3, 7]),
        LinearSystem2x2::new([[0, 0], [1, 2]], [1, 3]),
        LinearSystem2x2::new([[3, 6], [1, 2]], [9, 4]),
        LinearSystem2x2::new([[2, 4], [1, 2]], [4, 2]),
    ]
}
