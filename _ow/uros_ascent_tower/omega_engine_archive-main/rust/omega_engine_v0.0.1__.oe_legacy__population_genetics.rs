
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct AlleleFrequency(pub f64);

impl AlleleFrequency {
    pub fn new(p: f64) -> Self {
        Self(p.max(0.0).min(1.0))
    }

    pub fn zero() -> Self {
        Self(0.0)
    }

    pub fn one() -> Self {
        Self(1.0)
    }

    pub fn is_lost(&self) -> bool {
        self.0 <= 0.0
    }

    pub fn is_fixed(&self) -> bool {
        self.0 >= 1.0
    }

    pub fn complement(&self) -> Self {
        Self(1.0 - self.0)
    }
}

#[derive(Debug, Clone)]
pub struct PopulationParameters {
    pub effective_size: f64,
    pub mutation_rate: f64,
    pub selection_coeff: f64,
    pub dominance: f64,
}

impl PopulationParameters {
    pub fn new(
        effective_size: f64,
        mutation_rate: f64,
        selection_coeff: f64,
        dominance: f64,
    ) -> Self {
        Self {
            effective_size,
            mutation_rate,
            selection_coeff,
            dominance,
        }
    }

    pub fn neutral(effective_size: f64) -> Self {
        Self {
            effective_size,
            mutation_rate: 0.0,
            selection_coeff: 0.0,
            dominance: 0.5,
        }
    }

    pub fn with_selection(effective_size: f64, selection_coeff: f64, dominance: f64) -> Self {
        Self {
            effective_size,
            mutation_rate: 0.0,
            selection_coeff,
            dominance,
        }
    }

    pub fn scaled_selection(&self) -> f64 {
        2.0 * self.effective_size * self.selection_coeff
    }

    pub fn scaled_mutation(&self) -> f64 {
        4.0 * self.effective_size * self.mutation_rate
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectionType {
    Directional,
    Balancing,
    Purifying,
    Neutral,
}

pub fn classify_selection(params: &PopulationParameters) -> SelectionType {
    let neutral_threshold = 1.0 / (2.0 * params.effective_size);

    match params.selection_coeff.abs() < neutral_threshold {
        true => SelectionType::Neutral,
        false => match params.dominance < 0.0 {
            true => SelectionType::Balancing,
            false => match params.selection_coeff > 0.0 {
                true => SelectionType::Purifying,
                false => SelectionType::Directional,
            },
        },
    }
}

#[derive(Debug, Clone)]
pub struct DriftVariance {
    pub frequency: AlleleFrequency,
    pub effective_size: f64,
    pub variance: f64,
    pub std_dev: f64,
}

pub fn compute_drift_variance(p: AlleleFrequency, effective_size: f64) -> DriftVariance {
    let variance = p.0 * (1.0 - p.0) / (2.0 * effective_size);

    DriftVariance {
        frequency: p,
        effective_size,
        variance,
        std_dev: variance.sqrt(),
    }
}

#[derive(Debug, Clone)]
pub struct FixationProbability {
    pub initial_frequency: AlleleFrequency,
    pub selection_coeff: f64,
    pub effective_size: f64,
    pub probability: f64,
    pub expected_time_to_fixation: f64,
}

pub fn kimura_fixation_probability(
    p: AlleleFrequency,
    params: &PopulationParameters,
) -> FixationProbability {
    let s = params.selection_coeff;
    let n = params.effective_size;
    let scaled = 4.0 * n * s;

    let probability = match scaled.abs() < 1e-10 {
        true => p.0,
        false => {
            let exp_scaled_p = (-scaled * p.0).exp();
            let exp_scaled_1 = (-scaled).exp();
            (1.0 - exp_scaled_p) / (1.0 - exp_scaled_1)
        }
    };

    let expected_time = match s.abs() < 1e-10 {
        true => 4.0 * n, // Neutral
        false => match s > 0.0 {
            true => (2.0 / s) * (2.0 * n).ln(),        // Beneficial
            false => (2.0 / s.abs()) * (2.0 * n).ln(), // Deleterious (if it fixes)
        },
    };

    FixationProbability {
        initial_frequency: p,
        selection_coeff: s,
        effective_size: n,
        probability,
        expected_time_to_fixation: expected_time.abs(),
    }
}

#[derive(Debug, Clone)]
pub struct HardyWeinbergState {
    pub p: AlleleFrequency,
    pub q: AlleleFrequency,
    pub freq_aa: f64,
    pub freq_ab: f64,
    pub freq_bb: f64,
    pub observed_het: Option<f64>,
    pub expected_het: f64,
    pub inbreeding_coeff: Option<f64>,
}

pub fn hardy_weinberg_state(p: AlleleFrequency, observed_het: Option<f64>) -> HardyWeinbergState {
    let q = p.complement();
    let freq_aa = p.0 * p.0;
    let freq_ab = 2.0 * p.0 * q.0;
    let freq_bb = q.0 * q.0;
    let expected_het = freq_ab;

    let inbreeding_coeff = observed_het.map(|h_obs| match expected_het > 1e-10 {
        true => 1.0 - h_obs / expected_het,
        false => 0.0,
    });

    HardyWeinbergState {
        p,
        q,
        freq_aa,
        freq_ab,
        freq_bb,
        observed_het,
        expected_het,
        inbreeding_coeff,
    }
}

#[derive(Debug, Clone)]
pub struct MutationSelectionBalance {
    pub mutation_rate: f64,
    pub selection_coeff: f64,
    pub dominance: f64,
    pub equilibrium_frequency: AlleleFrequency,
    pub mutation_load: f64,
}

pub fn mutation_selection_balance(params: &PopulationParameters) -> MutationSelectionBalance {
    let mu = params.mutation_rate;
    let s = params.selection_coeff;
    let h = params.dominance;

    let eq_freq = match h.abs() < 1e-10 {
        true => (mu / s.max(1e-10)).sqrt(),
        false => mu / (h * s).abs().max(1e-10),
    };

    let load = match h {
        _ if h < 0.1 => 2.0 * mu, // Nearly recessive
        _ if h > 0.9 => mu,       // Nearly dominant
        _ => 2.0 * mu * h,        // General case
    };

    MutationSelectionBalance {
        mutation_rate: mu,
        selection_coeff: s,
        dominance: h,
        equilibrium_frequency: AlleleFrequency::new(eq_freq),
        mutation_load: load,
    }
}

#[derive(Debug, Clone)]
pub struct SelectionDelta {
    pub current_freq: AlleleFrequency,
    pub next_freq: AlleleFrequency,
    pub delta_p: f64,
    pub mean_fitness: f64,
}

pub fn selection_frequency_change(
    p: AlleleFrequency,
    params: &PopulationParameters,
) -> SelectionDelta {
    let q = p.complement();
    let s = params.selection_coeff;
    let h = params.dominance;

    let w_aa = 1.0;
    let w_ab = 1.0 - h * s;
    let w_bb = 1.0 - s;

    let w_bar = p.0.powi(2) * w_aa + 2.0 * p.0 * q.0 * w_ab + q.0.powi(2) * w_bb;

    let delta_p = match w_bar > 1e-10 {
        true => {
            let numerator = p.0 * q.0 * (p.0 * (w_aa - w_ab) + q.0 * (w_ab - w_bb));
            numerator / w_bar
        }
        false => 0.0,
    };

    let next_p = (p.0 + delta_p).max(0.0).min(1.0);

    SelectionDelta {
        current_freq: p,
        next_freq: AlleleFrequency::new(next_p),
        delta_p,
        mean_fitness: w_bar,
    }
}

#[derive(Debug, Clone)]
pub struct EquilibriumVerdict {
    pub params: PopulationParameters,
    pub selection_type: SelectionType,
    pub hw_state: HardyWeinbergState,
    pub ms_balance: Option<MutationSelectionBalance>,
    pub is_at_equilibrium: bool,
    pub predicted_equilibrium: AlleleFrequency,
}

pub fn analyze_equilibrium(
    p: AlleleFrequency,
    params: &PopulationParameters,
) -> EquilibriumVerdict {
    let selection_type = classify_selection(params);
    let hw_state = hardy_weinberg_state(p, None);

    let (predicted_eq, ms_balance) = match &selection_type {
        SelectionType::Neutral => (p, None),
        SelectionType::Balancing => {
            let h = params.dominance;
            let p_star = match (2.0 * h - 1.0).abs() > 1e-10 {
                true => (h - 1.0) / (2.0 * h - 1.0),
                false => 0.5,
            };
            (AlleleFrequency::new(p_star), None)
        }
        SelectionType::Purifying | SelectionType::Directional => {
            let balance = match params.mutation_rate > 0.0 {
                true => Some(mutation_selection_balance(params)),
                false => None,
            };
            let eq = balance
                .as_ref()
                .map(|b| b.equilibrium_frequency)
                .unwrap_or_else(AlleleFrequency::zero);
            (eq, balance)
        }
    };

    let delta = selection_frequency_change(p, params);
    let is_at_equilibrium = delta.delta_p.abs() < 1e-6;

    EquilibriumVerdict {
        params: params.clone(),
        selection_type,
        hw_state,
        ms_balance,
        is_at_equilibrium,
        predicted_equilibrium: predicted_eq,
    }
}

#[derive(Debug, Clone)]
pub struct LinkageDisequilibrium {
    pub p_a: AlleleFrequency,
    pub p_b: AlleleFrequency,
    pub p_ab: f64,
    pub d: f64,
    pub d_prime: f64,
    pub r_squared: f64,
}

pub fn compute_linkage_disequilibrium(
    p_a: AlleleFrequency,
    p_b: AlleleFrequency,
    p_ab: f64,
) -> LinkageDisequilibrium {
    let q_a = 1.0 - p_a.0;
    let q_b = 1.0 - p_b.0;

    let d = p_ab - p_a.0 * p_b.0;

    let d_max = match d >= 0.0 {
        true => (p_a.0 * q_b).min(q_a * p_b.0),
        false => (p_a.0 * p_b.0).min(q_a * q_b),
    };

    let d_prime = match d_max.abs() > 1e-10 {
        true => d / d_max,
        false => 0.0,
    };

    let denom = p_a.0 * q_a * p_b.0 * q_b;
    let r_squared = match denom > 1e-10 {
        true => (d * d) / denom,
        false => 0.0,
    };

    LinkageDisequilibrium {
        p_a,
        p_b,
        p_ab,
        d,
        d_prime,
        r_squared,
    }
}

#[derive(Debug, Clone)]
pub struct EffectivePopulationEstimate {
    pub census_size: f64,
    pub effective_size: f64,
    pub ratio: f64,
    pub method: EffectiveSizeMethod,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EffectiveSizeMethod {
    TemporalVariance,
    HeterozygosityDecay,
    SexRatio,
    OffspringVariance,
}

pub fn estimate_effective_size_sex_ratio(
    n_males: f64,
    n_females: f64,
) -> EffectivePopulationEstimate {
    let census = n_males + n_females;
    let effective = 4.0 * n_males * n_females / census.max(1.0);

    EffectivePopulationEstimate {
        census_size: census,
        effective_size: effective,
        ratio: effective / census.max(1.0),
        method: EffectiveSizeMethod::SexRatio,
    }
}

pub fn estimate_effective_size_variance(
    census_size: f64,
    offspring_variance: f64,
) -> EffectivePopulationEstimate {
    let effective = (4.0 * census_size - 2.0) / (offspring_variance + 2.0);

    EffectivePopulationEstimate {
        census_size,
        effective_size: effective.max(1.0),
        ratio: effective / census_size.max(1.0),
        method: EffectiveSizeMethod::OffspringVariance,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_allele_frequency_bounds() {
        let p = AlleleFrequency::new(0.5);
        assert!((p.0 - 0.5).abs() < 1e-10);

        let p_clamped = AlleleFrequency::new(1.5);
        assert!((p_clamped.0 - 1.0).abs() < 1e-10, "Clamped to 1.0");

        let p_neg = AlleleFrequency::new(-0.1);
        assert!((p_neg.0 - 0.0).abs() < 1e-10, "Clamped to 0.0");
    }

    #[test]
    fn test_hardy_weinberg() {
        let p = AlleleFrequency::new(0.6);
        let hw = hardy_weinberg_state(p, None);

        let sum = hw.freq_aa + hw.freq_ab + hw.freq_bb;
        assert!((sum - 1.0).abs() < 1e-10, "HW frequencies sum to 1");

        let expected = 2.0 * 0.6 * 0.4;
        assert!((hw.expected_het - expected).abs() < 1e-10);
    }

    #[test]
    fn test_neutral_fixation_probability() {
        let p = AlleleFrequency::new(0.3);
        let params = PopulationParameters::neutral(1000.0);
        let fix = kimura_fixation_probability(p, &params);

        assert!(
            (fix.probability - 0.3).abs() < 0.01,
            "Neutral fixation prob = initial frequency"
        );
    }

    #[test]
    fn test_beneficial_mutation_fixation() {
        let p = AlleleFrequency::new(0.01);
        let params = PopulationParameters::with_selection(1000.0, 0.01, 0.5);
        let fix = kimura_fixation_probability(p, &params);

        assert!(
            fix.probability > p.0,
            "Beneficial allele has higher fixation prob than initial freq"
        );
    }

    #[test]
    fn test_drift_variance() {
        let p = AlleleFrequency::new(0.5);
        let drift = compute_drift_variance(p, 1000.0);

        let expected = 0.5 * 0.5 / 2000.0;
        assert!((drift.variance - expected).abs() < 1e-10);
    }

    #[test]
    fn test_selection_classification() {
        let neutral = PopulationParameters::neutral(1000.0);
        assert_eq!(classify_selection(&neutral), SelectionType::Neutral);

        let purifying = PopulationParameters::with_selection(1000.0, 0.1, 0.5);
        assert_eq!(classify_selection(&purifying), SelectionType::Purifying);

        let balancing = PopulationParameters::new(1000.0, 0.0, 0.1, -0.5);
        assert_eq!(classify_selection(&balancing), SelectionType::Balancing);
    }

    #[test]
    fn test_mutation_selection_balance() {
        let params = PopulationParameters::new(10000.0, 1e-5, 0.01, 0.5);
        let balance = mutation_selection_balance(&params);

        let expected = 1e-5 / (0.5 * 0.01);
        assert!(
            (balance.equilibrium_frequency.0 - expected).abs() < 0.001,
            "Mutation-selection balance: q ≈ μ/(hs)"
        );
    }

    #[test]
    fn test_linkage_disequilibrium() {
        let p_a = AlleleFrequency::new(0.5);
        let p_b = AlleleFrequency::new(0.5);
        let p_ab = 0.25; // = p_A * p_B

        let ld = compute_linkage_disequilibrium(p_a, p_b, p_ab);
        assert!(ld.d.abs() < 1e-10, "Linkage equilibrium: D = 0");
    }

    #[test]
    fn test_effective_size_sex_ratio() {
        let est = estimate_effective_size_sex_ratio(100.0, 100.0);
        assert!((est.ratio - 1.0).abs() < 0.01, "Equal sex ratio: N_e = N");

        let est2 = estimate_effective_size_sex_ratio(10.0, 90.0);
        assert!(
            (est2.effective_size - 36.0).abs() < 0.1,
            "Unequal sex ratio reduces N_e"
        );
    }

    #[test]
    fn test_equilibrium_analysis() {
        let p = AlleleFrequency::new(0.5);
        let params = PopulationParameters::neutral(1000.0);

        let verdict = analyze_equilibrium(p, &params);
        assert_eq!(verdict.selection_type, SelectionType::Neutral);
    }

    #[test]
    fn test_selection_frequency_change() {
        let p = AlleleFrequency::new(0.5);
        let params = PopulationParameters::with_selection(1000.0, 0.1, 0.5);

        let delta = selection_frequency_change(p, &params);
        assert!(
            delta.mean_fitness < 1.0,
            "Mean fitness reduced by selection"
        );
        assert!(
            delta.delta_p.abs() > 0.0,
            "Frequency changes under selection"
        );
    }
}
