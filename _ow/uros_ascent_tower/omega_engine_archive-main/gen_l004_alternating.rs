use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, Observable, Observation, SearchEngine, SeriesState,
};

#[derive(Debug, Clone)]
pub struct AlternatingPatternObserver;

impl Observable<SeriesState> for AlternatingPatternObserver {
    fn observe(&self, state: &SeriesState) -> Observation {
        let mut alt_count = 0;
        let mut first_non_alt = None;
        let c = &state.coefficients;

        if c.len() > 1 {
            for i in 1..c.len() {
                if c[i] * c[i - 1] < 0.0 {
                    alt_count += 1;
                } else if first_non_alt.is_none() && c[i] != 0.0 && c[i - 1] != 0.0 {
                    first_non_alt = Some(i);
                }
            }
        }

        let ratio = if c.len() > 1 {
            alt_count as f64 / (c.len() - 1) as f64
        } else {
            0.0
        };

        let mut obs = Observation::from("alternating_sequence_analysis")
            .with("sign_alternation_ratio", &ratio.to_string());

        if let Some(idx) = first_non_alt {
            obs = obs.with_usize("first_non_alternating_index", idx);
        }

        obs
    }
}

#[derive(Debug, Clone)]
pub struct LeibnizRemainderEstimateGenerator;

impl CandidateGenerator<SeriesState, Candidate<SeriesState>> for LeibnizRemainderEstimateGenerator {
    fn generate(&self, state: &SeriesState) -> Vec<Candidate<SeriesState>> {
        let c = &state.coefficients;
        if c.len() < 2 {
            return vec![];
        }

        let tail_index = c.len() - 1;
        let next_term_abs = c[tail_index].abs();

        vec![Candidate::new(
            state.clone(),
            Metadata::from_semantic("bounds_error.leibniz")
                .with_f64("finite_window_remainder_bound", next_term_abs)
                .with_f64("next_term_abs", next_term_abs)
                .with_usize("tail_index", tail_index),
        )]
    }
}

#[derive(Debug, Clone)]
pub struct AbelTransformedSeriesState {
    pub origin_state: SeriesState,
    pub partial_sums: Vec<f64>,
    pub difference_sequence: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct AbelSummationTransformGenerator;

impl CandidateGenerator<SeriesState, Candidate<AbelTransformedSeriesState>>
    for AbelSummationTransformGenerator
{
    fn generate(&self, state: &SeriesState) -> Vec<Candidate<AbelTransformedSeriesState>> {
        let c = &state.coefficients;
        if c.is_empty() {
            return vec![];
        }

        let mut partial_sums = Vec::with_capacity(c.len());
        let mut sum = 0.0;
        for &val in c {
            sum += val;
            partial_sums.push(sum);
        }

        let mut difference_sequence = Vec::with_capacity(c.len().saturating_sub(1));
        for i in 0..c.len().saturating_sub(1) {
            difference_sequence.push(c[i] - c[i + 1]);
        }

        vec![Candidate::new(
            AbelTransformedSeriesState {
                origin_state: state.clone(),
                partial_sums,
                difference_sequence,
            },
            Metadata::from_semantic("generator.abel_summation")
                .with("method", "abel_summation_transform"),
        )]
    }
}

pub enum AlternatingSeriesCandidate {
    Leibniz(Candidate<SeriesState>),
    Abel(Candidate<AbelTransformedSeriesState>),
}

pub struct AlternatingSeriesEngine {
    pub generators: Vec<Box<dyn CandidateGenerator<SeriesState, AlternatingSeriesCandidate>>>,
}

impl SearchEngine<SeriesState, AlternatingSeriesCandidate> for AlternatingSeriesEngine {
    fn expand(&self, state: &SeriesState) -> Vec<AlternatingSeriesCandidate> {
        let mut candidates = Vec::new();
        for gen in &self.generators {
            candidates.extend(gen.generate(state));
        }
        candidates
    }
}
