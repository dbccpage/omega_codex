//! Curvature diagnostics.
//!
//! MUST NOT be used for:
//! - candidate acceptance
//! - ranking
//! - pruning
//! - branching
//! - reward
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

#[derive(Debug, Clone, PartialEq)]
pub struct CurvatureDiagnostic {
    energy: f64,
    peak: f64,
    mean: f64,
    n_samples: usize,
}

impl CurvatureDiagnostic {
    pub fn from_local_curvatures(local_curvatures: &[f64]) -> Self {
        if local_curvatures.is_empty() {
            return Self {
                energy: 0.0,
                peak: 0.0,
                mean: 0.0,
                n_samples: 0,
            };
        }

        let energy = local_curvatures.iter().map(|k| k * k).sum::<f64>().sqrt();

        let peak = local_curvatures
            .iter()
            .map(|k| k.abs())
            .fold(0.0f64, f64::max);

        let mean = local_curvatures.iter().sum::<f64>() / local_curvatures.len() as f64;

        Self {
            energy,
            peak,
            mean,
            n_samples: local_curvatures.len(),
        }
    }

    /// Diagnostic only.
    pub fn energy_observable(&self) -> f64 {
        self.energy
    }

    pub fn peak(&self) -> f64 {
        self.peak
    }

    pub fn mean(&self) -> f64 {
        self.mean
    }

    pub fn n_samples(&self) -> usize {
        self.n_samples
    }

    pub fn variance(&self) -> f64 {
        if self.n_samples > 0 {
            (self.energy * self.energy / self.n_samples as f64) - (self.mean * self.mean)
        } else {
            0.0
        }
    }
}

#[deprecated(note = "Use CurvatureDiagnostic; diagnostics only.")]
pub type Curvature = CurvatureDiagnostic;
