//! generator_scheduler_validation.rs
//!
//! Validation unit for GEN_SCHED_POLICY_001.

// contract:declared
// family: stability
// role: ValidationUnit
// contract: VAL_GEN_SCHED_POLICY_001

use crate::policies::generator_scheduler::{GeneratorScheduler, GeneratorStats};
pub struct GeneratorSchedulerValidationSubject;
pub struct GeneratorSchedulerPolicyValidator;

impl GeneratorSchedulerPolicyValidator {
    pub fn validate(
        scheduler: &GeneratorScheduler,
        stats: &[GeneratorStats],
    ) -> Result<(), String> {
        let schedule = match scheduler.schedule(stats) {
            Ok(s) => s,
            Err(e) => {
                if stats.is_empty() {
                    return Ok(());
                }
                return Err(format!(
                    "Scheduler rejected non-empty stats unexpectedly: {}",
                    e
                ));
            }
        };

        if stats.is_empty() {
            if !schedule.weights.is_empty() {
                return Err("Empty stats must return empty schedule weights.".into());
            }
            return Ok(());
        }

        let mut sum = 0.0;
        for &w in &schedule.weights {
            if !w.is_finite() {
                return Err("Schedule contains non-finite weights.".into());
            }
            if w < 0.0 {
                return Err("Schedule contains negative weights.".into());
            }
            sum += w;
        }

        if (sum - 1.0).abs() > 1e-9 {
            return Err(format!("Weights must sum to 1.0, got {}", sum));
        }

        let epsilon = scheduler.epsilon;
        if epsilon > 0.0 {
            let n = stats.len() as f64;
            let expected_floor = epsilon / n;
            for &w in &schedule.weights {
                if w < expected_floor - 1e-9 {
                    return Err(format!(
                        "Weight {} violates exploration floor {}",
                        w, expected_floor
                    ));
                }
            }
        }

        Ok(())
    }
}
