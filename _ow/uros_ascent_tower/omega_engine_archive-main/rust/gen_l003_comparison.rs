use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, Observable, Observation, SearchEngine, SeriesState,
};

#[derive(Debug, Clone)]
pub struct DirectComparisonEstimateGenerator {
    pub reference_sequence: Vec<f64>,
    pub reference_sequence_id: String,
}

impl CandidateGenerator<SeriesState, Candidate<SeriesState>> for DirectComparisonEstimateGenerator {
    fn generate(&self, state: &SeriesState) -> Vec<Candidate<SeriesState>> {
        let n = state.coefficients.len().min(self.reference_sequence.len());
        if n < 2 {
            return vec![];
        }

        let mut min_ratio = f64::INFINITY;
        let mut max_ratio = f64::NEG_INFINITY;

        for i in 0..n {
            let b = self.reference_sequence[i].abs();
            if b > 1e-12 {
                let ratio = state.coefficients[i].abs() / b;
                if ratio < min_ratio {
                    min_ratio = ratio;
                }
                if ratio > max_ratio {
                    max_ratio = ratio;
                }
            }
        }

        vec![Candidate::new(
            state.clone(),
            Metadata::from_semantic("convergence_test.direct_comparison")
                .with("method", "direct_comparison")
                .with("reference_sequence_id", &self.reference_sequence_id)
                .with_f64("observed_min_ratio_bound", min_ratio)
                .with_f64("observed_max_ratio_bound", max_ratio)
                .with_usize("finite_window_support", n),
        )]
    }
}

#[derive(Debug, Clone)]
pub struct LimitComparisonEstimateGenerator {
    pub reference_sequence: Vec<f64>,
    pub window_start: usize,
    pub window_len: usize,
}

impl CandidateGenerator<SeriesState, Candidate<SeriesState>> for LimitComparisonEstimateGenerator {
    fn generate(&self, state: &SeriesState) -> Vec<Candidate<SeriesState>> {
        let n = state.coefficients.len().min(self.reference_sequence.len());
        let end = (self.window_start + self.window_len).min(n);
        if self.window_start >= end {
            return vec![];
        }

        let mut ratio_tail_values = Vec::new();
        for i in self.window_start..end {
            let b = self.reference_sequence[i].abs();
            if b > 1e-12 {
                ratio_tail_values.push(state.coefficients[i].abs() / b);
            }
        }

        if ratio_tail_values.is_empty() {
            return vec![];
        }
        let observed_limit_estimate = ratio_tail_values.last().copied().unwrap_or(0.0);

        vec![Candidate::new(
            state.clone(),
            Metadata::from_semantic("convergence_test.limit_comparison")
                .with("method", "limit_comparison")
                .with_f64("observed_limit_estimate", observed_limit_estimate)
                .with_usize("window_start", self.window_start)
                .with_usize("window_len", ratio_tail_values.len()),
        )]
    }
}

#[derive(Debug, Clone)]
pub struct BigOGrowthObserver;

impl Observable<SeriesState> for BigOGrowthObserver {
    fn observe(&self, _state: &SeriesState) -> Observation {
        Observation::from("growth_analysis.big_o").with("estimated_order", "unknown_finite_sample")
    }
}

pub struct ComparisonEngine {
    pub generators: Vec<Box<dyn CandidateGenerator<SeriesState, Candidate<SeriesState>>>>,
}

impl SearchEngine<SeriesState, Candidate<SeriesState>> for ComparisonEngine {
    fn expand(&self, state: &SeriesState) -> Vec<Candidate<SeriesState>> {
        let mut candidates = Vec::new();
        for gen in &self.generators {
            candidates.extend(gen.generate(state));
        }
        candidates
    }
}
