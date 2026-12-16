//! solver_complex_langevin.rs
//!
//! Complex Langevin solver with diagnostics.

// contract:declared
// contract:no-test

pub const CONTRACT_ID: &'static str = "SOLVER_COMPLEX_LANGEVIN";

use serde::{Serialize, Deserialize};

use nalgebra::{Complex, DVector};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ComplexLangevinDiagnostics {
    pub mean_drift_norm: f64,
    pub drift_norm: f64,
    pub runaway_detected: bool,
    pub max_drift_norm: f64,
    pub max_imaginary_excursion: f64,
    pub action_phase_std: f64,
}

impl Default for ComplexLangevinDiagnostics {
    fn default() -> Self {
        Self {
            mean_drift_norm: 0.0,
            drift_norm: 0.0,
            runaway_detected: false,
            max_drift_norm: 0.0,
            max_imaginary_excursion: 0.0,
            action_phase_std: 0.0,
        }
    }
}

pub type C64 = Complex<f64>;

pub struct ComplexLangevinEngine {
    pub dt: f64,
    pub min_dt: f64,
    pub max_dt: f64,
    pub target_drift: f64,
    pub drift_history: Vec<f64>,
    pub max_history: usize,
    pub diagnostics: ComplexLangevinDiagnostics,
}

impl ComplexLangevinEngine {
    pub fn new(initial_dt: f64, min_dt: f64, max_dt: f64, target_drift: f64) -> Self {
        Self {
            dt: initial_dt,
            min_dt,
            max_dt,
            target_drift,
            drift_history: Vec::with_capacity(100),
            max_history: 100,
            diagnostics: ComplexLangevinDiagnostics::default(),
        }
    }

    pub fn adaptive_step_size(&mut self, current_drift_norm: f64) -> f64 {
        if self.drift_history.len() >= self.max_history {
            self.drift_history.remove(0);
        }
        self.drift_history.push(current_drift_norm);

        let n = self.drift_history.len() as f64;
        let avg_drift = self.drift_history.iter().sum::<f64>() / n;
        self.diagnostics.mean_drift_norm = avg_drift;

        if n > 10.0 {
            if avg_drift > 0.0 {
                let ratio = self.target_drift / avg_drift;
                let adjustment = ratio.powf(0.2); // Smooth adjustment
                self.dt *= adjustment;
            }
        }
        self.dt = self.dt.clamp(self.min_dt, self.max_dt);
        self.dt
    }

    /// Evaluates the Langevin step: dz = -drift * dt + sqrt(dt) * noise
    /// `noise` must be a real Wiener process. `drift` is the complex gradient of the action.
    pub fn step(
        &mut self,
        z: &mut DVector<C64>,
        drift: &DVector<C64>,
        noise: &DVector<f64>,
    ) {
        let current_drift_norm = drift.norm();
        self.adaptive_step_size(current_drift_norm);

        // Update diagnostics
        self.diagnostics.drift_norm = current_drift_norm;
        if current_drift_norm > self.diagnostics.max_drift_norm {
            self.diagnostics.max_drift_norm = current_drift_norm;
        }

        let dt_sqrt = self.dt.sqrt();
        let mut max_im = 0.0_f64;

        for i in 0..z.len() {
            // Complex Langevin equation: dz = -drift * dt + sqrt(dt) * dW
            let dz = -drift[i] * self.dt + C64::new(noise[i] * dt_sqrt, 0.0);
            z[i] += dz;

            let im_abs = z[i].im.abs();
            if im_abs > max_im {
                max_im = im_abs;
            }
        }

        if max_im > self.diagnostics.max_imaginary_excursion {
            self.diagnostics.max_imaginary_excursion = max_im;
        }

        if current_drift_norm > 1e4 || max_im > 1e3 {
            self.diagnostics.runaway_detected = true;
        }
    }
}

pub struct ComplexLangevinValidator;

impl Validator<()> for ComplexLangevinValidator {
    fn validate(&self, _artifact: &()) -> Result<(), String> {
        Ok(())
    }
}

pub trait Validator<T> {
    fn validate(&self, artifact: &T) -> Result<(), String>;
}
