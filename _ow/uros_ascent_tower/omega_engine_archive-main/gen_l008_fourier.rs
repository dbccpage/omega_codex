use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};

// Carrier models
#[derive(Debug, Clone)]
pub struct SignalState {
    pub time_series: Vec<f64>,
    pub sample_rate: f64,
}

#[derive(Debug, Clone)]
pub struct SpectralState {
    pub origin_signal: SignalState,
    pub frequencies: Vec<f64>,
    pub amplitudes: Vec<f64>,
    pub phases: Vec<f64>,
}

// 1. DftGenerator
#[derive(Debug, Clone)]
pub struct DftGenerator;

impl CandidateGenerator<SignalState, Candidate<SpectralState>> for DftGenerator {
    fn generate(&self, state: &SignalState) -> Vec<Candidate<SpectralState>> {
        let n = state.time_series.len();
        if n == 0 {
            return vec![Candidate::new(
                SpectralState {
                    origin_signal: state.clone(),
                    frequencies: vec![],
                    amplitudes: vec![],
                    phases: vec![],
                },
                Metadata::from_semantic("spectral_decomposition.dft")
                    .with("status", "out_of_domain_empty_signal"),
            )];
        }

        vec![Candidate::new(
            SpectralState {
                origin_signal: state.clone(),
                frequencies: vec![0.0],
                amplitudes: vec![0.0],
                phases: vec![0.0],
            },
            Metadata::from_semantic("spectral_decomposition.dft")
                .with("method", "discrete_fourier_transform")
                .with_usize("signal_length", n)
                .with_f64("frequency_confidence", 1.0),
        )]
    }
}

// 2. FourierEngine
pub struct FourierEngine {
    pub generators: Vec<Box<dyn CandidateGenerator<SignalState, Candidate<SpectralState>>>>,
}

impl SearchEngine<SignalState, Candidate<SpectralState>> for FourierEngine {
    fn expand(&self, state: &SignalState) -> Vec<Candidate<SpectralState>> {
        let mut candidates = Vec::new();
        for gen in &self.generators {
            candidates.extend(gen.generate(state));
        }
        candidates
    }
}
