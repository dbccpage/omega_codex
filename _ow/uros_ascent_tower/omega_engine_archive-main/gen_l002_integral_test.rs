use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, Observable, Observation, SearchEngine, SeriesState,
};

#[derive(Debug, Clone)]
pub struct IntegralEstimate {
    pub finite_window_integral: f64,
    pub lower_bound: Option<f64>,
    pub upper_bound: Option<f64>,
    pub method: String,
}

#[derive(Debug, Clone)]
pub struct IntegralSeriesState {
    pub origin_state: SeriesState,
    pub estimate: IntegralEstimate,
}

#[derive(Debug, Clone)]
pub struct EnhancedSeriesState {
    pub origin_state: SeriesState,
    pub integral_approx: f64,
    pub boundary_corr: f64,
    pub b2_correction: f64,
    pub lower_bound: Option<f64>,
    pub upper_bound: Option<f64>,
}

#[derive(Debug, Clone)]
pub enum IntegralTestCandidate {
    Integral(Candidate<IntegralSeriesState>),
    Enhanced(Candidate<EnhancedSeriesState>),
}

impl IntegralTestCandidate {
    pub fn origin_state(&self) -> &SeriesState {
        match self {
            Self::Integral(c) => &c.state.origin_state,
            Self::Enhanced(c) => &c.state.origin_state,
        }
    }
}

// 1. Integral Comparison Operator (Numerical Estimate Generator)
#[derive(Debug, Clone)]
pub struct IntegralComparisonGenerator {
    pub resolution: usize,
    pub upper_bound: f64,
}

impl Default for IntegralComparisonGenerator {
    fn default() -> Self {
        Self {
            resolution: 1000,
            upper_bound: 1000.0,
        }
    }
}

impl CandidateGenerator<SeriesState, IntegralTestCandidate> for IntegralComparisonGenerator {
    fn generate(&self, state: &SeriesState) -> Vec<IntegralTestCandidate> {
        let n_terms = state.coefficients.len();
        if n_terms < 2 {
            return vec![];
        }

        let step = (self.upper_bound - 1.0) / (self.resolution as f64);
        let mut integral = 0.0;

        for i in 0..self.resolution {
            let x = 1.0 + (i as f64) * step;
            let n = x as usize;
            let f_val = if n < n_terms && (n as f64) <= x && x < (n + 1) as f64 {
                state.coefficients[n]
            } else if n >= n_terms {
                state.coefficients.last().copied().unwrap_or(0.0)
            } else {
                0.0
            };

            integral += f_val * step;
        }

        let partial_sum_upper = state.coefficients[0]
            + (0..(n_terms - 1))
                .map(|k| {
                    let a_k = state.coefficients[k];
                    let dx = (k + 1) as f64;
                    let next_dx = (k + 2) as f64;
                    a_k * (next_dx - dx)
                })
                .sum::<f64>();

        let estimate = IntegralEstimate {
            finite_window_integral: integral,
            lower_bound: None,
            upper_bound: Some(partial_sum_upper),
            method: "integral_comparison".to_string(),
        };

        vec![IntegralTestCandidate::Integral(Candidate::new(
            IntegralSeriesState {
                origin_state: state.clone(),
                estimate,
            },
            Metadata::from_semantic("convergence_test.integral_comparison")
                .with("method", "integral_comparison")
                .with_f64("integral_estimate", integral)
                .with_f64("partial_sum_upper", partial_sum_upper),
        ))]
    }
}

// 2. Euler-Maclaurin Transform (Asymptotic Lift)
#[derive(Debug, Clone)]
pub struct EulerMaclaurinGenerator {
    pub max_correction_order: usize,
}

impl Default for EulerMaclaurinGenerator {
    fn default() -> Self {
        Self {
            max_correction_order: 2,
        }
    }
}

impl CandidateGenerator<SeriesState, IntegralTestCandidate> for EulerMaclaurinGenerator {
    fn generate(&self, state: &SeriesState) -> Vec<IntegralTestCandidate> {
        let n = state.coefficients.len();
        if n < 3 {
            return vec![];
        }

        let a = 1.0;
        let b = n as f64;
        let h = 1.0;

        let sum_direct: f64 = state.coefficients.iter().sum();

        let integral_approx = (a as usize..=b as usize)
            .map(|x| {
                let idx = x - 1;
                if idx < n {
                    state.coefficients[idx]
                } else {
                    0.0
                }
            })
            .sum::<f64>();

        let boundary_corr = (state.coefficients[0] + state.coefficients[n - 1]) / 2.0;

        let deriv_a = (state.coefficients[1] - state.coefficients[0]) / h;
        let deriv_b = (state.coefficients[n - 1] - state.coefficients[n - 2]) / h;
        let b2_correction = (h * h / 12.0) * (deriv_b - deriv_a);

        let corrected_sum = integral_approx + boundary_corr + b2_correction;
        let error_estimate = (sum_direct - corrected_sum).abs();

        let enhanced = EnhancedSeriesState {
            origin_state: state.clone(),
            integral_approx,
            boundary_corr,
            b2_correction,
            lower_bound: Some(corrected_sum - error_estimate),
            upper_bound: Some(corrected_sum + error_estimate),
        };

        vec![IntegralTestCandidate::Enhanced(Candidate::new(
            enhanced,
            Metadata::from_semantic("bounds_partial_sums.euler_maclaurin")
                .with("method", "euler_maclaurin")
                .with_f64("corrected_sum", corrected_sum)
                .with_f64("error_estimate", error_estimate)
                .with_usize("correction_order", 2),
        ))]
    }
}

// 3. Monotonicity Guard (Observable)
#[derive(Debug, Clone)]
pub struct MonotonicityGuard;

impl Observable<SeriesState> for MonotonicityGuard {
    fn observe(&self, state: &SeriesState) -> Observation {
        let coeffs = &state.coefficients;
        if coeffs.len() < 2 {
            return Observation::empty();
        }

        let is_decreasing = coeffs.windows(2).all(|w| w[1] <= w[0]);
        let decreasing_ratio = coeffs
            .windows(2)
            .map(|w| if w[1] <= w[0] { 1.0 } else { 0.0 })
            .sum::<f64>()
            / (coeffs.len() - 1) as f64;

        Observation::from("assumption_check.monotonicity")
            .with(
                "monotonic_decreasing",
                if is_decreasing { "1.0" } else { "0.0" },
            )
            .with("decreasing_ratio", &decreasing_ratio.to_string())
            .with("sample_count", &(coeffs.len() as f64).to_string())
    }
}

// 4. Integral Estimate Bundle (Observable) - Replaces candidate-suppressing Reducer
#[derive(Debug, Clone)]
pub struct IntegralEstimateBundle {
    pub finite_window_integrals: Vec<f64>,
    pub lower_bounds: Vec<Option<f64>>,
    pub upper_bounds: Vec<Option<f64>>,
    pub methods: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct IntegralEstimateBundleObserver;

impl IntegralEstimateBundleObserver {
    pub fn observe_bundle(&self, candidates: &[IntegralTestCandidate]) -> IntegralEstimateBundle {
        let mut finite_window_integrals = Vec::new();
        let mut lower_bounds = Vec::new();
        let mut upper_bounds = Vec::new();
        let mut methods = Vec::new();

        for cand in candidates {
            match cand {
                IntegralTestCandidate::Integral(c) => {
                    finite_window_integrals.push(c.state.estimate.finite_window_integral);
                    lower_bounds.push(c.state.estimate.lower_bound);
                    upper_bounds.push(c.state.estimate.upper_bound);
                    methods.push(c.state.estimate.method.clone());
                }
                IntegralTestCandidate::Enhanced(c) => {
                    finite_window_integrals.push(c.state.integral_approx);
                    lower_bounds.push(c.state.lower_bound);
                    upper_bounds.push(c.state.upper_bound);
                    methods.push(
                        c.metadata
                            .labels
                            .get("method")
                            .cloned()
                            .unwrap_or_else(|| "euler_maclaurin".to_string()),
                    );
                }
            }
        }

        IntegralEstimateBundle {
            finite_window_integrals,
            lower_bounds,
            upper_bounds,
            methods,
        }
    }
}

// 5. Integral Test Engine (Concatenating Orchestrator)
pub struct IntegralTestEngine {
    pub generators: Vec<Box<dyn CandidateGenerator<SeriesState, IntegralTestCandidate>>>,
}

impl SearchEngine<SeriesState, IntegralTestCandidate> for IntegralTestEngine {
    fn expand(&self, state: &SeriesState) -> Vec<IntegralTestCandidate> {
        let mut all_candidates = Vec::new();
        for test in &self.generators {
            all_candidates.extend(test.generate(state));
        }
        all_candidates
    }
}
