// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l449_evolutionary_topology__population_genetics.rs bytes=28052 sha256=c9e7cabb0650978c044c2afa3e583c199e393d5e973ed7d31f005428ec8de10f
//! --- yaml
//! title: population_genetics
//! lambda: L449
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Population Dynamics & Allele Frequencies
//! substrate: Rust
//! ---
//!
//! # Population Genetics: Dynamical Systems on the Frequency Simplex
//!
//! ## Mathematical Foundation
//!
//! Population genetics studies allele frequency dynamics in populations.
//! The state space is the (k-1)-simplex where k = number of alleles:
//! Δ^{k-1} = {(p_1, ..., p_k) : p_i >= 0, sum p_i = 1}
//!
//! Key processes:
//! - **Selection**: Fitness differences change allele frequencies
//! - **Drift**: Random sampling introduces stochastic fluctuations
//! - **Mutation**: New alleles arise, existing ones may be lost
//! - **Migration**: Gene flow between populations
//!
//! ## Core Models
//!
//! **Wright-Fisher Model:**
//! Discrete generations, random sampling with replacement.
//! p' ~ Binomial(2N, p) / (2N)
//! Var(Δp) = p(1-p) / (2N_e)
//!
//! **Kimura's Fixation Probability:**
//! For a new mutant with selection coefficient s in diploid population:
//! u(p) = (1 - e^{-4Nsp}) / (1 - e^{-4Ns})
//!
//! **Hardy-Weinberg Equilibrium:**
//! Without evolutionary forces, genotype frequencies follow:
//! p^2 (AA) + 2pq (Aa) + q^2 (aa) = 1
//!
//! ## Tower Bridges
//!
//! ```text
//! down -> L053 (Spectral Theory: eigenvalues of transition matrix)
//! down -> L070 (Complexity: coalescent simulation complexity)
//! peer -> L449/fitness_landscape (selection coefficients from landscape)
//! peer -> L449/phylogenetic_tree (population history shapes phylogeny)
//! ```

use std::collections::BTreeMap;

// ============================================================================
// Core Types: Allele Frequencies
// ============================================================================

/// Allele frequency: a probability in [0, 1].
///
/// Represents the fraction of a population carrying a particular allele.
#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct AlleleFrequency(pub f64);

impl AlleleFrequency {
    /// Create a new allele frequency, clamping to [0, 1].
    pub fn new(p: f64) -> Self {
        Self(p.max(0.0).min(1.0))
    }

    /// Zero frequency (allele absent).
    pub fn zero() -> Self {
        Self(0.0)
    }

    /// Unit frequency (allele fixed).
    pub fn one() -> Self {
        Self(1.0)
    }

    /// Check if allele is lost (p = 0).
    pub fn is_lost(&self) -> bool {
        self.0 <= 0.0
    }

    /// Check if allele is fixed (p = 1).
    pub fn is_fixed(&self) -> bool {
        self.0 >= 1.0
    }

    /// Complement frequency (for two-allele system: q = 1 - p).
    pub fn complement(&self) -> Self {
        Self(1.0 - self.0)
    }
}

// ============================================================================
// Population Parameters
// ============================================================================

/// Parameters describing a population and selection regime.
#[derive(Debug, Clone)]
pub struct PopulationParameters {
    /// Effective population size (N_e).
    pub effective_size: f64,
    /// Mutation rate (per locus per generation).
    pub mutation_rate: f64,
    /// Selection coefficient (s): fitness of aa = 1 - s relative to AA.
    pub selection_coeff: f64,
    /// Dominance coefficient (h): fitness of Aa = 1 - hs.
    pub dominance: f64,
}

impl PopulationParameters {
    /// Create new population parameters.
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

    /// Neutral population (no selection).
    pub fn neutral(effective_size: f64) -> Self {
        Self {
            effective_size,
            mutation_rate: 0.0,
            selection_coeff: 0.0,
            dominance: 0.5,
        }
    }

    /// Population with selection but no mutation.
    pub fn with_selection(effective_size: f64, selection_coeff: f64, dominance: f64) -> Self {
        Self {
            effective_size,
            mutation_rate: 0.0,
            selection_coeff,
            dominance,
        }
    }

    /// Scaled selection parameter: 2Ns.
    pub fn scaled_selection(&self) -> f64 {
        2.0 * self.effective_size * self.selection_coeff
    }

    /// Scaled mutation parameter: 4Nμ.
    pub fn scaled_mutation(&self) -> f64 {
        4.0 * self.effective_size * self.mutation_rate
    }
}

// ============================================================================
// Selection Types
// ============================================================================

/// Classification of selection regimes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectionType {
    /// Directional: one allele consistently favored (s > 0, h close to 0.5).
    Directional,
    /// Balancing: heterozygote advantage (h < 0).
    Balancing,
    /// Purifying: deleterious mutations removed (s > 0, h > 0).
    Purifying,
    /// Neutral: no fitness difference (s ≈ 0).
    Neutral,
}

/// Classify the selection regime from parameters.
///
/// **Theorem (Selection Classification):**
/// - Neutral: |s| < 1/(2N_e) (effectively neutral)
/// - Balancing: h < 0 (heterozygote advantage, stable polymorphism)
/// - Directional: h in [0, 1], s > 0 (one allele favored)
/// - Purifying: s > 0, acts to remove deleterious variants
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

// ============================================================================
// Drift Variance
// ============================================================================

/// Variance in allele frequency change due to genetic drift.
#[derive(Debug, Clone)]
pub struct DriftVariance {
    /// Current allele frequency.
    pub frequency: AlleleFrequency,
    /// Effective population size.
    pub effective_size: f64,
    /// Variance of frequency change per generation.
    pub variance: f64,
    /// Standard deviation.
    pub std_dev: f64,
}

/// **Theorem (Wright-Fisher Drift Variance):**
///
/// In the Wright-Fisher model, the variance in allele frequency change
/// per generation due to drift is:
///
/// Var(Δp) = p(1 - p) / (2N_e)
///
/// This measures the "strength" of drift: larger populations have smaller
/// variance (more deterministic), smaller populations have larger variance.
pub fn compute_drift_variance(p: AlleleFrequency, effective_size: f64) -> DriftVariance {
    let variance = p.0 * (1.0 - p.0) / (2.0 * effective_size);

    DriftVariance {
        frequency: p,
        effective_size,
        variance,
        std_dev: variance.sqrt(),
    }
}

// ============================================================================
// Fixation Probability
// ============================================================================

/// Probability that an allele will reach fixation (p = 1).
#[derive(Debug, Clone)]
pub struct FixationProbability {
    /// Initial frequency.
    pub initial_frequency: AlleleFrequency,
    /// Selection coefficient.
    pub selection_coeff: f64,
    /// Effective population size.
    pub effective_size: f64,
    /// Fixation probability.
    pub probability: f64,
    /// Expected time to fixation (if it occurs).
    pub expected_time_to_fixation: f64,
}

/// **Theorem (Kimura's Fixation Probability):**
///
/// For a mutant allele at initial frequency p with selection coefficient s
/// in a diploid population of effective size N:
///
/// u(p) = (1 - e^{-4Nsp}) / (1 - e^{-4Ns})
///
/// Special cases:
/// - Neutral (s = 0): u(p) = p (fixation prob equals initial freq)
/// - New mutant (p = 1/(2N)): u ≈ 2s for beneficial (s > 0)
/// - Deleterious (s < 0): u → 0 exponentially
///
/// **Proof sketch:** Diffusion approximation of Wright-Fisher.
/// The backward Kolmogorov equation with absorbing boundaries at 0, 1
/// yields this solution.
pub fn kimura_fixation_probability(
    p: AlleleFrequency,
    params: &PopulationParameters,
) -> FixationProbability {
    let s = params.selection_coeff;
    let n = params.effective_size;
    let scaled = 4.0 * n * s;

    let probability = match scaled.abs() < 1e-10 {
        // Neutral case: limit as s -> 0 gives u(p) = p
        true => p.0,
        false => {
            let exp_scaled_p = (-scaled * p.0).exp();
            let exp_scaled_1 = (-scaled).exp();
            (1.0 - exp_scaled_p) / (1.0 - exp_scaled_1)
        }
    };

    // Expected time to fixation (Kimura 1969 approximation)
    // For neutral: E[T] ≈ 4N generations
    // For selected: E[T] ≈ (2/s) * ln(2N) for beneficial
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

// ============================================================================
// Hardy-Weinberg Equilibrium
// ============================================================================

/// Hardy-Weinberg genotype frequencies.
#[derive(Debug, Clone)]
pub struct HardyWeinbergState {
    /// Allele frequency of A.
    pub p: AlleleFrequency,
    /// Allele frequency of a (= 1 - p).
    pub q: AlleleFrequency,
    /// Expected frequency of AA genotype: p^2.
    pub freq_aa: f64,
    /// Expected frequency of Aa genotype: 2pq.
    pub freq_ab: f64,
    /// Expected frequency of aa genotype: q^2.
    pub freq_bb: f64,
    /// Observed heterozygosity.
    pub observed_het: Option<f64>,
    /// Expected heterozygosity (2pq).
    pub expected_het: f64,
    /// Inbreeding coefficient F = 1 - H_obs / H_exp.
    pub inbreeding_coeff: Option<f64>,
}

/// **Theorem (Hardy-Weinberg Equilibrium):**
///
/// In the absence of selection, mutation, migration, and drift,
/// genotype frequencies reach equilibrium after one generation of random mating:
///
/// f(AA) = p^2, f(Aa) = 2pq, f(aa) = q^2
///
/// where p = freq(A), q = 1 - p = freq(a).
///
/// Deviations from HW indicate evolutionary forces acting on the population.
/// The inbreeding coefficient F measures heterozygote deficit:
/// F = 1 - H_obs / H_exp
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

// ============================================================================
// Mutation-Selection Balance
// ============================================================================

/// Equilibrium state under mutation-selection balance.
#[derive(Debug, Clone)]
pub struct MutationSelectionBalance {
    /// Mutation rate (μ).
    pub mutation_rate: f64,
    /// Selection coefficient (s).
    pub selection_coeff: f64,
    /// Dominance (h).
    pub dominance: f64,
    /// Equilibrium frequency of deleterious allele.
    pub equilibrium_frequency: AlleleFrequency,
    /// Mutation load (reduction in mean fitness).
    pub mutation_load: f64,
}

/// **Theorem (Mutation-Selection Balance):**
///
/// For a deleterious recessive allele (h = 0):
/// q_eq ≈ sqrt(μ / s)
///
/// For a partially dominant deleterious allele (0 < h ≤ 1):
/// q_eq ≈ μ / (hs)
///
/// The mutation load (reduction in mean fitness) is approximately:
/// L ≈ 2μ for codominant (h = 0.5)
/// L ≈ μ for dominant (h = 1)
pub fn mutation_selection_balance(params: &PopulationParameters) -> MutationSelectionBalance {
    let mu = params.mutation_rate;
    let s = params.selection_coeff;
    let h = params.dominance;

    let eq_freq = match h.abs() < 1e-10 {
        // Recessive (h ≈ 0): q = sqrt(μ/s)
        true => (mu / s.max(1e-10)).sqrt(),
        // Partially dominant: q = μ/(hs)
        false => mu / (h * s).abs().max(1e-10),
    };

    // Mutation load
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

// ============================================================================
// Frequency Change Under Selection
// ============================================================================

/// Change in allele frequency under selection.
#[derive(Debug, Clone)]
pub struct SelectionDelta {
    /// Current frequency.
    pub current_freq: AlleleFrequency,
    /// Expected frequency next generation.
    pub next_freq: AlleleFrequency,
    /// Change in frequency.
    pub delta_p: f64,
    /// Mean population fitness.
    pub mean_fitness: f64,
}

/// **Theorem (Allele Frequency Change Under Selection):**
///
/// For a diploid locus with fitness values:
/// w_AA = 1, w_Aa = 1 - hs, w_aa = 1 - s
///
/// The mean fitness is:
/// w_bar = p^2 * w_AA + 2pq * w_Aa + q^2 * w_aa
///
/// The frequency change is:
/// Δp = p * q * [p * (w_AA - w_Aa) + q * (w_Aa - w_aa)] / w_bar
///
/// For h = 0.5 (codominance): Δp = s * p * q * (p - q) / (2 * w_bar)
/// For h = 0 (recessive): Δp ≈ s * p * q^2 / w_bar
pub fn selection_frequency_change(
    p: AlleleFrequency,
    params: &PopulationParameters,
) -> SelectionDelta {
    let q = p.complement();
    let s = params.selection_coeff;
    let h = params.dominance;

    // Fitness values
    let w_aa = 1.0;
    let w_ab = 1.0 - h * s;
    let w_bb = 1.0 - s;

    // Mean fitness
    let w_bar = p.0.powi(2) * w_aa + 2.0 * p.0 * q.0 * w_ab + q.0.powi(2) * w_bb;

    // Frequency change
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

// ============================================================================
// Equilibrium Verdict
// ============================================================================

/// Overall population genetics equilibrium analysis.
#[derive(Debug, Clone)]
pub struct EquilibriumVerdict {
    /// Population parameters.
    pub params: PopulationParameters,
    /// Selection type classification.
    pub selection_type: SelectionType,
    /// Hardy-Weinberg state.
    pub hw_state: HardyWeinbergState,
    /// Mutation-selection balance (if applicable).
    pub ms_balance: Option<MutationSelectionBalance>,
    /// Whether population is at stable equilibrium.
    pub is_at_equilibrium: bool,
    /// Predicted equilibrium frequency.
    pub predicted_equilibrium: AlleleFrequency,
}

/// Comprehensive equilibrium analysis.
///
/// **Theorem (Equilibrium Classification):**
/// 1. Neutral: any frequency is equilibrium (drift determines fate)
/// 2. Directional selection: fixation (p = 0 or 1) is stable equilibrium
/// 3. Balancing selection: internal equilibrium at p* = (h - 1)/(2h - 1)
/// 4. Mutation-selection: equilibrium at q = μ/hs
pub fn analyze_equilibrium(
    p: AlleleFrequency,
    params: &PopulationParameters,
) -> EquilibriumVerdict {
    let selection_type = classify_selection(params);
    let hw_state = hardy_weinberg_state(p, None);

    // Predict equilibrium
    let (predicted_eq, ms_balance) = match &selection_type {
        SelectionType::Neutral => (p, None),
        SelectionType::Balancing => {
            // Internal equilibrium: p* = (h - 1) / (2h - 1) for h < 0
            let h = params.dominance;
            let p_star = match (2.0 * h - 1.0).abs() > 1e-10 {
                true => (h - 1.0) / (2.0 * h - 1.0),
                false => 0.5,
            };
            (AlleleFrequency::new(p_star), None)
        }
        SelectionType::Purifying | SelectionType::Directional => {
            // Fixation or mutation-selection balance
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

    // Check if at equilibrium (frequency change is small)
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

// ============================================================================
// Multi-Locus: Linkage Disequilibrium
// ============================================================================

/// Linkage disequilibrium between two loci.
#[derive(Debug, Clone)]
pub struct LinkageDisequilibrium {
    /// Frequency of A at locus 1.
    pub p_a: AlleleFrequency,
    /// Frequency of B at locus 2.
    pub p_b: AlleleFrequency,
    /// Frequency of AB haplotype.
    pub p_ab: f64,
    /// D = p_AB - p_A * p_B (linkage disequilibrium coefficient).
    pub d: f64,
    /// D' = D / D_max (normalized LD).
    pub d_prime: f64,
    /// r^2 = D^2 / (p_A * q_A * p_B * q_B) (correlation coefficient squared).
    pub r_squared: f64,
}

/// **Theorem (Linkage Disequilibrium):**
///
/// D = p_AB - p_A * p_B
///
/// measures the non-random association between alleles at two loci.
/// D = 0: loci are in linkage equilibrium (independent)
/// D != 0: alleles are non-randomly associated
///
/// LD decays over time due to recombination:
/// D_t = D_0 * (1 - r)^t
/// where r = recombination rate.
pub fn compute_linkage_disequilibrium(
    p_a: AlleleFrequency,
    p_b: AlleleFrequency,
    p_ab: f64,
) -> LinkageDisequilibrium {
    let q_a = 1.0 - p_a.0;
    let q_b = 1.0 - p_b.0;

    // D coefficient
    let d = p_ab - p_a.0 * p_b.0;

    // D_max for normalization
    let d_max = match d >= 0.0 {
        true => (p_a.0 * q_b).min(q_a * p_b.0),
        false => (p_a.0 * p_b.0).min(q_a * q_b),
    };

    let d_prime = match d_max.abs() > 1e-10 {
        true => d / d_max,
        false => 0.0,
    };

    // r^2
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

// ============================================================================
// Effective Population Size Estimation
// ============================================================================

/// Effective population size estimate.
#[derive(Debug, Clone)]
pub struct EffectivePopulationEstimate {
    /// Census population size.
    pub census_size: f64,
    /// Effective population size.
    pub effective_size: f64,
    /// Ratio N_e / N_census.
    pub ratio: f64,
    /// Method of estimation.
    pub method: EffectiveSizeMethod,
}

/// Methods for estimating effective population size.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EffectiveSizeMethod {
    /// From variance in allele frequency (drift).
    TemporalVariance,
    /// From heterozygosity decay.
    HeterozygosityDecay,
    /// From unequal sex ratio: N_e = 4*Nm*Nf / (Nm + Nf).
    SexRatio,
    /// From variance in offspring number.
    OffspringVariance,
}

/// **Theorem (Effective Population Size):**
///
/// N_e measures the "genetic" size of a population — the size of an ideal
/// Wright-Fisher population with equivalent drift.
///
/// For unequal sex ratio (N_m males, N_f females):
/// N_e = 4 * N_m * N_f / (N_m + N_f)
///
/// For variance in offspring number σ^2:
/// N_e = (4N - 2) / (σ^2 + 2)
///
/// Generally N_e < N_census due to variance in reproductive success.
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

/// Estimate N_e from variance in offspring number.
pub fn estimate_effective_size_variance(
    census_size: f64,
    offspring_variance: f64,
) -> EffectivePopulationEstimate {
    // N_e = (4N - 2) / (σ^2 + 2)
    let effective = (4.0 * census_size - 2.0) / (offspring_variance + 2.0);

    EffectivePopulationEstimate {
        census_size,
        effective_size: effective.max(1.0),
        ratio: effective / census_size.max(1.0),
        method: EffectiveSizeMethod::OffspringVariance,
    }
}

// ============================================================================
// Tests
// ============================================================================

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

        // p^2 + 2pq + q^2 = 1
        let sum = hw.freq_aa + hw.freq_ab + hw.freq_bb;
        assert!((sum - 1.0).abs() < 1e-10, "HW frequencies sum to 1");

        // Expected heterozygosity = 2pq
        let expected = 2.0 * 0.6 * 0.4;
        assert!((hw.expected_het - expected).abs() < 1e-10);
    }

    #[test]
    fn test_neutral_fixation_probability() {
        // For neutral allele, u(p) = p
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
        // Beneficial mutation: u(p) > p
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

        // Var(Δp) = p(1-p)/(2N) = 0.25/2000 = 0.000125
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
        // For partially dominant deleterious allele: q ≈ μ/(hs)
        let params = PopulationParameters::new(10000.0, 1e-5, 0.01, 0.5);
        let balance = mutation_selection_balance(&params);

        // Expected: q ≈ 1e-5 / (0.5 * 0.01) = 0.002
        let expected = 1e-5 / (0.5 * 0.01);
        assert!(
            (balance.equilibrium_frequency.0 - expected).abs() < 0.001,
            "Mutation-selection balance: q ≈ μ/(hs)"
        );
    }

    #[test]
    fn test_linkage_disequilibrium() {
        // In equilibrium: p_AB = p_A * p_B, so D = 0
        let p_a = AlleleFrequency::new(0.5);
        let p_b = AlleleFrequency::new(0.5);
        let p_ab = 0.25; // = p_A * p_B

        let ld = compute_linkage_disequilibrium(p_a, p_b, p_ab);
        assert!(ld.d.abs() < 1e-10, "Linkage equilibrium: D = 0");
    }

    #[test]
    fn test_effective_size_sex_ratio() {
        // Equal sex ratio: N_e = N
        let est = estimate_effective_size_sex_ratio(100.0, 100.0);
        assert!((est.ratio - 1.0).abs() < 0.01, "Equal sex ratio: N_e = N");

        // Unequal: N_m = 10, N_f = 90 -> N_e = 4*10*90/100 = 36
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
        // In neutral case, any frequency is "at equilibrium" since Δp is small
    }

    #[test]
    fn test_selection_frequency_change() {
        // With selection s = 0.1, h = 0.5, frequency should change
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l449_evolutionary_topology__population_genetics.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__population_genetics.rs bytes=15297 sha256=19dcc583af39409d74fbb1f2e4f87d8138341ba44ed2237bdd8ff9e9351daf0f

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__population_genetics.rs
