use crate::obstruction_engine::generators::candidate::CandidateGenerator;

// Types
#[derive(Debug, Clone, Default)]
pub struct SeriesState {
    pub coefficients: Vec<f64>,
    pub radius_hint: Option<f64>,
}

impl SeriesState {
    pub fn with_radius_hint(&self, hint: f64) -> Self {
        let mut s = self.clone();
        s.radius_hint = Some(hint);
        s
    }
}

#[derive(Debug, Clone)]
pub struct Metadata {
    pub source: String,
    pub labels: std::collections::HashMap<String, String>,
}

impl Metadata {
    pub fn from_semantic(source: &str) -> Self {
        Self {
            source: source.to_string(),
            labels: std::collections::HashMap::new(),
        }
    }
    pub fn with(mut self, key: &str, val: &str) -> Self {
        self.labels.insert(key.to_string(), val.to_string());
        self
    }
    pub fn with_f64(mut self, key: &str, val: f64) -> Self {
        self.labels.insert(key.to_string(), val.to_string());
        self
    }
    pub fn with_bool(mut self, key: &str, val: bool) -> Self {
        self.labels.insert(key.to_string(), val.to_string());
        self
    }
    pub fn with_usize(mut self, key: &str, val: usize) -> Self {
        self.labels.insert(key.to_string(), val.to_string());
        self
    }
}

#[derive(Debug, Clone)]
pub struct Candidate<S> {
    pub state: S,
    pub metadata: Metadata,
}

impl<S> Candidate<S> {
    pub fn new(state: S, metadata: Metadata) -> Self {
        Self { state, metadata }
    }
}

// 1. Ratio Test
#[derive(Debug, Clone)]
pub struct RatioRadiusEstimateGenerator;

impl CandidateGenerator<SeriesState, Candidate<SeriesState>> for RatioRadiusEstimateGenerator {
    fn generate(&self, state: &SeriesState) -> Vec<Candidate<SeriesState>> {
        let coeffs = &state.coefficients;
        if coeffs.len() < 2 {
            return vec![];
        }

        let ratios: Vec<f64> = coeffs
            .windows(2)
            .filter_map(|w| {
                if w[0] != 0.0 {
                    Some(w[1].abs() / w[0].abs())
                } else {
                    None
                }
            })
            .collect();

        if ratios.is_empty() {
            return vec![];
        }

        let limit_superior = ratios.iter().fold(0.0, |acc: f64, &r| acc.max(r));
        let radius = if limit_superior == 0.0 {
            f64::INFINITY
        } else {
            1.0 / limit_superior
        };

        vec![Candidate::new(
            state.with_radius_hint(radius),
            Metadata::from_semantic("convergence_test.ratio_estimate")
                .with("method", "ratio_test")
                .with_f64("radius_estimate", radius),
        )]
    }
}

// 2. Root Test
#[derive(Debug, Clone)]
pub struct RootRadiusEstimateGenerator;

impl CandidateGenerator<SeriesState, Candidate<SeriesState>> for RootRadiusEstimateGenerator {
    fn generate(&self, state: &SeriesState) -> Vec<Candidate<SeriesState>> {
        let coeffs = &state.coefficients;
        let roots: Vec<f64> = coeffs
            .iter()
            .enumerate()
            .filter_map(|(n, &a)| {
                let abs_a = a.abs();
                if abs_a == 0.0 || n == 0 {
                    return Some(0.0);
                }
                Some(abs_a.powf(1.0 / (n + 1) as f64))
            })
            .collect();

        if roots.is_empty() {
            return vec![];
        }

        let limit_superior = roots.iter().fold(0.0, |acc: f64, &r| acc.max(r));
        let radius = if limit_superior == 0.0 {
            f64::INFINITY
        } else {
            1.0 / limit_superior
        };

        vec![Candidate::new(
            state.with_radius_hint(radius),
            Metadata::from_semantic("convergence_test.root_estimate")
                .with("method", "root_test")
                .with_f64("radius_estimate", radius),
        )]
    }
}

// 3. Cauchy-Hadamard
#[derive(Debug, Clone, Default)]
pub struct AnalyticDiskState {
    pub origin_state: SeriesState,
    pub disk_radius: f64,
}

#[derive(Debug, Clone, Default)]
pub struct AnalyticLifter;

impl AnalyticLifter {
    pub fn execute_lifts(&self, state: &SeriesState, base_radius: f64) -> Vec<AnalyticDiskState> {
        // Enumerate analytic lifts deterministically. No Option as a hidden decision gate.
        if base_radius > 0.0 {
            vec![AnalyticDiskState {
                origin_state: state.clone(),
                disk_radius: base_radius,
            }]
        } else {
            vec![]
        }
    }
}

#[derive(Debug, Clone)]
pub struct CauchyHadamardGenerator {
    pub root_estimator: RootRadiusEstimateGenerator,
    pub singularity_lifter: AnalyticLifter,
}

impl CandidateGenerator<SeriesState, Candidate<AnalyticDiskState>> for CauchyHadamardGenerator {
    fn generate(&self, state: &SeriesState) -> Vec<Candidate<AnalyticDiskState>> {
        let root_cands = self.root_estimator.generate(state);
        let mut candidates = Vec::new();

        for cand in root_cands {
            let radius = cand.state.radius_hint.unwrap_or(0.0);
            let lifted_states = self.singularity_lifter.execute_lifts(state, radius);

            for lifted in lifted_states {
                candidates.push(Candidate::new(
                    lifted,
                    Metadata::from_semantic("radius_computation.cauchy_hadamard")
                        .with("method", "cauchy_hadamard")
                        .with_bool("lift_applied", true),
                ));
            }
        }
        candidates
    }
}

// 4. Singularity Detector (Observable)
#[derive(Debug, Clone)]
pub struct Observation {
    pub source: String,
    pub labels: std::collections::HashMap<String, String>,
}

impl Observation {
    pub fn empty() -> Self {
        Self {
            source: "empty".to_string(),
            labels: std::collections::HashMap::new(),
        }
    }

    pub fn from(source: &str) -> Self {
        Self {
            source: source.to_string(),
            labels: std::collections::HashMap::new(),
        }
    }

    pub fn with(mut self, key: &str, val: &str) -> Self {
        self.labels.insert(key.to_string(), val.to_string());
        self
    }

    pub fn with_usize(mut self, key: &str, val: usize) -> Self {
        self.labels.insert(key.to_string(), val.to_string());
        self
    }
}

pub trait Observable<S> {
    fn observe(&self, state: &S) -> Observation;
}

#[derive(Debug, Clone)]
pub struct SingularityDetector;

impl Observable<SeriesState> for SingularityDetector {
    fn observe(&self, state: &SeriesState) -> Observation {
        let coeffs = &state.coefficients;
        if coeffs.len() < 5 {
            return Observation::empty();
        }

        let log_vals: Vec<f64> = coeffs
            .iter()
            .skip(1)
            .enumerate()
            .map(|(_, &a)| {
                if a != 0.0 {
                    (-a.abs().ln()).max(-100.0)
                } else {
                    100.0
                }
            })
            .collect();

        let decay_type = if log_vals.windows(2).all(|w| w[1] - w[0] < 0.1) {
            "exponential"
        } else if log_vals
            .iter()
            .enumerate()
            .all(|(i, &v)| v < 2.0 * (i as f64).ln())
        {
            "algebraic"
        } else {
            "unknown"
        };

        Observation::from("singularity_analysis")
            .with("dominant_type", decay_type)
            .with_usize("coefficient_count", coeffs.len())
    }
}

// 5. Radius Estimate Bundle (Observable) - Replaces dangerous Reducer
#[derive(Debug, Clone)]
pub struct RadiusEstimateBundle {
    pub estimates: Vec<f64>,
    pub methods: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct RadiusEstimateBundleObserver;

impl RadiusEstimateBundleObserver {
    pub fn extract_bundle(&self, candidates: &[Candidate<SeriesState>]) -> RadiusEstimateBundle {
        let mut estimates = Vec::new();
        let mut methods = Vec::new();

        for cand in candidates {
            if let Some(r) = cand.state.radius_hint {
                estimates.push(r);
                methods.push(
                    cand.metadata
                        .labels
                        .get("method")
                        .cloned()
                        .unwrap_or_else(|| "unknown".to_string()),
                );
            }
        }

        RadiusEstimateBundle { estimates, methods }
    }
}

// 6. Series Analyzer Engine
pub trait SearchEngine<S, C> {
    fn expand(&self, state: &S) -> Vec<C>;
}

pub struct SeriesAnalyzerEngine {
    pub tests: Vec<Box<dyn CandidateGenerator<SeriesState, Candidate<SeriesState>>>>,
}

impl SearchEngine<SeriesState, Candidate<SeriesState>> for SeriesAnalyzerEngine {
    fn expand(&self, state: &SeriesState) -> Vec<Candidate<SeriesState>> {
        let mut all_candidates = Vec::new();
        for test in &self.tests {
            all_candidates.extend(test.generate(state));
        }
        all_candidates
    }
}
