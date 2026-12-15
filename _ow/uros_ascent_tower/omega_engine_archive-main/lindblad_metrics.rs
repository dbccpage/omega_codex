use crate::obstruction_engine::algebra::quip::evolution::Trajectory;
use crate::obstruction_engine::algebra::quip::monoidal::CMatrix;
use crate::obstruction_engine::algebra::quip::observable::{Entropy, Observable, Purity};

/// Read-only Lindblad trajectory observables.
///
/// These values are diagnostics only. They intentionally carry no phase labels,
/// thresholds, or boolean classifiers so they cannot become hidden control
/// policy for the structural `Phi/Xi` evaluator.
#[derive(Debug, Clone)]
pub struct LindbladPhaseMetrics {
    pub initial_entropy: f64,
    pub final_entropy: f64,
    pub entropy_rate: f64,
    pub initial_purity: f64,
    pub final_purity: f64,
    pub purity_rate: f64,
    pub steps: usize,
}

pub trait AnalyzeTrajectory {
    fn analyze(&self, dt: f64) -> LindbladPhaseMetrics;
}

impl AnalyzeTrajectory for Trajectory<CMatrix> {
    fn analyze(&self, dt: f64) -> LindbladPhaseMetrics {
        let entropy = Entropy;
        let purity = Purity;

        let samples: Vec<(f64, f64)> = self
            .states
            .iter()
            .map(|rho| (entropy.measure(rho), purity.measure(rho)))
            .collect();

        let (entropy_rate_sum, purity_rate_sum) = samples
            .windows(2)
            .map(|w| ((w[1].0 - w[0].0) / dt, (w[1].1 - w[0].1) / dt))
            .fold((0.0, 0.0), |(se, sp), (de, dp)| (se + de, sp + dp));

        let n = (samples.len().saturating_sub(1)).max(1) as f64;
        let avg_entropy_rate = entropy_rate_sum / n;
        let avg_purity_rate = purity_rate_sum / n;

        let final_entropy = samples.last().map(|x| x.0).unwrap_or(0.0);
        let final_purity = samples.last().map(|x| x.1).unwrap_or(1.0);
        let initial_entropy = samples.first().map(|x| x.0).unwrap_or(0.0);
        let initial_purity = samples.first().map(|x| x.1).unwrap_or(1.0);

        LindbladPhaseMetrics {
            initial_entropy,
            final_entropy,
            entropy_rate: avg_entropy_rate,
            initial_purity,
            final_purity,
            purity_rate: avg_purity_rate,
            steps: self.states.len(),
        }
    }
}
