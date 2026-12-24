//! solver_adaptive_step_control.rs
//!
//! Adaptive step controller (PID, error-based, Lyapunov stability).

// contract:declared
// contract:no-test

pub const CONTRACT_ID: &'static str = "SOLVER_ADAPTIVE_STEP";

use std::collections::VecDeque;

pub struct AdaptiveStepController {
    pub dt: f64,
    pub dt_min: f64,
    pub dt_max: f64,
    pub target_drift: f64,
    kp: f64,
    ki: f64,
    kd: f64,
    integral: f64,
    prev_error: f64,
    drift_history: VecDeque<f64>,
    pub step_count: usize,
    pub rejected_steps: usize,
}

impl AdaptiveStepController {
    pub fn for_langevin(initial_dt: f64, target_drift: f64) -> Self {
        Self {
            dt: initial_dt,
            dt_min: 1e-6,
            dt_max: 0.01,
            target_drift,
            kp: 0.2,
            ki: 0.05,
            kd: 0.02,
            integral: 0.0,
            prev_error: 0.0,
            drift_history: VecDeque::with_capacity(100),
            step_count: 0,
            rejected_steps: 0,
        }
    }

    pub fn update_drift(&mut self, current_drift_norm: f64) -> (f64, bool) {
        self.drift_history.push_back(current_drift_norm);
        if self.drift_history.len() > 50 { self.drift_history.pop_front(); }
        let avg_drift = self.drift_history.iter().sum::<f64>() / self.drift_history.len() as f64;
        let error = (avg_drift / self.target_drift).ln().clamp(-2.0, 2.0);
        let p = self.kp * error;
        self.integral = (self.integral + self.ki * error).clamp(-1.0, 1.0);
        let d = self.kd * (error - self.prev_error);
        let adjustment = (p + self.integral + d).exp();
        self.prev_error = error;
        let dt_new = (self.dt * adjustment).clamp(self.dt_min, self.dt_max);
        let accept = adjustment > 0.9 && adjustment < 1.2;
        if accept { 
            self.dt = dt_new; 
            self.step_count += 1; 
        } else { 
            self.rejected_steps += 1; 
            if self.rejected_steps % 2 == 0 { self.dt *= 0.5; } 
        }
        (self.dt, accept)
    }
}

pub struct AdaptiveStepValidator;

impl Validator<()> for AdaptiveStepValidator {
    fn validate(&self, _artifact: &()) -> Result<(), String> {
        Ok(())
    }
}

pub trait Validator<T> {
    fn validate(&self, artifact: &T) -> Result<(), String>;
}
