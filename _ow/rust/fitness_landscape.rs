// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l449_evolutionary_topology__fitness_landscape.rs bytes=25254 sha256=445014f246a5f88930a50f0b36a6e061f4ac8120a402721906f4715c1b573fb5
//! --- yaml
//! title: fitness_landscape
//! lambda: L449
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Fitness Landscapes as Topological Spaces
//! substrate: Rust
//! ---
//!
//! # Fitness Landscapes as Topological Spaces
//!
//! ## Mathematical Foundation
//!
//! A fitness landscape is a pair (G, W) where:
//! - G = {0,1}^N is the genotype space (hypercube with Hamming distance)
//! - W: G -> R is the fitness function (Morse function on the hypercube)
//!
//! The topology arises from viewing W as a Morse function:
//! - Critical points = local optima (peaks, valleys, saddles)
//! - Gradient flow = adaptive walks (fitness-increasing mutations)
//! - Morse complex = coarse structure of the landscape
//!
//! ## NK Model
//!
//! The NK model (Kauffman 1993) parametrizes landscape ruggedness:
//! - N = number of loci (bits in genotype)
//! - K = epistatic interactions per locus
//!
//! Each locus i contributes fitness w_i that depends on:
//! - The allele at locus i
//! - The alleles at K other loci (epistatic neighbors)
//!
//! W(x) = (1/N) * sum_{i=1}^N w_i(x_i, x_{n_1(i)}, ..., x_{n_K(i)})
//!
//! Properties:
//! - K = 0: Smooth landscape (single global optimum)
//! - K = N-1: Maximally rugged (random landscape)
//! - Intermediate K: Tunable ruggedness
//!
//! ## Tower Bridges
//!
//! ```text
//! down -> L336 (Persistent Homology: filtration of fitness sublevel sets)
//! down -> L082 (Sheaf Theory: local fitness data glue to global landscape)
//! peer -> L459 (Waddington: fitness of developmental programs)
//! ```

use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// Core Types: Genotype Space
// ============================================================================

/// A genotype: a binary string of length N representing alleles at N loci.
///
/// Categorical interpretation: object in the discrete category of genotypes.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Genotype {
    /// Binary alleles at each locus (true = derived, false = ancestral).
    pub loci: Vec<bool>,
}

impl Genotype {
    /// Create a new genotype from a slice of booleans.
    pub fn new(loci: &[bool]) -> Self {
        Self {
            loci: loci.to_vec(),
        }
    }

    /// Create the wild-type (all-false) genotype of length n.
    pub fn wildtype(n: usize) -> Self {
        Self {
            loci: vec![false; n],
        }
    }

    /// Number of loci.
    pub fn len(&self) -> usize {
        self.loci.len()
    }

    /// Check if empty.
    pub fn is_empty(&self) -> bool {
        self.loci.is_empty()
    }

    /// Hamming distance to another genotype.
    ///
    /// d_H(x, y) = |{i : x_i != y_i}|
    pub fn hamming_distance(&self, other: &Self) -> usize {
        self.loci
            .iter()
            .zip(other.loci.iter())
            .filter(|(a, b)| a != b)
            .count()
    }

    /// Get all single-mutant neighbors (Hamming distance 1).
    ///
    /// Categorical: morphisms from self in the mutation graph category.
    pub fn neighbors(&self) -> Vec<Genotype> {
        (0..self.loci.len())
            .map(|i| {
                let mut new_loci = self.loci.clone();
                new_loci[i] = !new_loci[i];
                Genotype { loci: new_loci }
            })
            .collect()
    }

    /// Flip the allele at position i, returning new genotype.
    pub fn mutate(&self, position: usize) -> Option<Genotype> {
        (position < self.loci.len()).then(|| {
            let mut new_loci = self.loci.clone();
            new_loci[position] = !new_loci[position];
            Genotype { loci: new_loci }
        })
    }

    /// Count number of derived alleles.
    pub fn derived_count(&self) -> usize {
        self.loci.iter().filter(|&&b| b).count()
    }
}

/// Fitness value: real number representing reproductive success.
///
/// Higher fitness = more offspring = higher frequency in next generation.
#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct FitnessValue(pub f64);

impl FitnessValue {
    pub fn new(w: f64) -> Self {
        Self(w)
    }

    pub fn zero() -> Self {
        Self(0.0)
    }

    pub fn one() -> Self {
        Self(1.0)
    }
}

// ============================================================================
// NK Model Parameters
// ============================================================================

/// Parameters for the NK fitness landscape model.
///
/// N = number of loci, K = epistatic interactions per locus.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NKParameters {
    /// Number of loci (genotype length).
    pub n_loci: usize,
    /// Epistatic interactions per locus (0 = additive, N-1 = maximally rugged).
    pub k_epistasis: usize,
}

impl NKParameters {
    /// Create new NK parameters.
    ///
    /// # Panics
    /// Panics if k_epistasis >= n_loci.
    pub fn new(n_loci: usize, k_epistasis: usize) -> Self {
        assert!(k_epistasis < n_loci, "K must be < N");
        Self {
            n_loci,
            k_epistasis,
        }
    }

    /// Additive landscape (K = 0): no epistasis.
    pub fn additive(n_loci: usize) -> Self {
        Self {
            n_loci,
            k_epistasis: 0,
        }
    }

    /// Maximally rugged landscape (K = N-1).
    pub fn maximally_rugged(n_loci: usize) -> Self {
        Self {
            n_loci,
            k_epistasis: n_loci.saturating_sub(1),
        }
    }

    /// Expected number of local optima (Kauffman approximation).
    ///
    /// For K = 0: 1 (single global optimum)
    /// For K = N-1: 2^N / (N+1) (exponentially many)
    pub fn expected_local_optima(&self) -> f64 {
        let n = self.n_loci as f64;
        let k = self.k_epistasis as f64;

        // Approximation: 2^N * (1 / (N+1))^{(K+1)/(K+2)}
        let base = 2.0_f64.powf(n);
        let factor = (1.0 / (n + 1.0)).powf((k + 1.0) / (k + 2.0));
        base * factor
    }
}

// ============================================================================
// Fitness Landscape
// ============================================================================

/// A fitness landscape: explicit map from genotypes to fitness values.
///
/// Categorical interpretation: a presheaf on the genotype poset.
/// F(x) = fitness at genotype x.
/// Restriction maps: induced by mutation paths.
#[derive(Debug, Clone)]
pub struct FitnessLandscape {
    /// The NK parameters defining this landscape.
    pub params: NKParameters,
    /// Explicit fitness values for each genotype.
    pub fitness_map: BTreeMap<Genotype, FitnessValue>,
}

impl FitnessLandscape {
    /// Create a new fitness landscape from explicit fitness values.
    pub fn new(params: NKParameters, fitness_map: BTreeMap<Genotype, FitnessValue>) -> Self {
        Self {
            params,
            fitness_map,
        }
    }

    /// Create an additive landscape where fitness = sum of locus contributions.
    ///
    /// W(x) = sum_i (locus_effects[i] if x[i] else 0)
    pub fn additive(locus_effects: &[f64]) -> Self {
        let n = locus_effects.len();
        let params = NKParameters::additive(n);

        // Generate all 2^n genotypes functorially
        let fitness_map = (0..(1 << n))
            .map(|bits| {
                let loci: Vec<bool> = (0..n).map(|i| (bits >> i) & 1 == 1).collect();
                let genotype = Genotype::new(&loci);
                let fitness: f64 = loci
                    .iter()
                    .enumerate()
                    .filter(|(_, &b)| b)
                    .map(|(i, _)| locus_effects[i])
                    .sum();
                (genotype, FitnessValue::new(fitness))
            })
            .collect();

        Self {
            params,
            fitness_map,
        }
    }

    /// Get fitness of a genotype.
    pub fn fitness(&self, genotype: &Genotype) -> Option<FitnessValue> {
        self.fitness_map.get(genotype).copied()
    }

    /// Check if a genotype is a local optimum (fitness >= all neighbors).
    ///
    /// **Theorem:** A genotype x is a local optimum iff
    /// W(x) >= W(y) for all y with d_H(x, y) = 1.
    pub fn is_local_optimum(&self, genotype: &Genotype) -> bool {
        self.fitness(genotype)
            .map(|w| {
                genotype
                    .neighbors()
                    .iter()
                    .filter_map(|neighbor| self.fitness(neighbor))
                    .all(|w_neighbor| w.0 >= w_neighbor.0)
            })
            .unwrap_or(false)
    }

    /// Find all local optima in the landscape.
    ///
    /// Categorical: terminal objects in the adaptive walk category.
    pub fn local_optima(&self) -> Vec<Genotype> {
        self.fitness_map
            .keys()
            .filter(|g| self.is_local_optimum(g))
            .cloned()
            .collect()
    }

    /// Find the global optimum (highest fitness genotype).
    pub fn global_optimum(&self) -> Option<(Genotype, FitnessValue)> {
        self.fitness_map
            .iter()
            .max_by(|(_, w1), (_, w2)| w1.0.partial_cmp(&w2.0).unwrap_or(std::cmp::Ordering::Equal))
            .map(|(g, w)| (g.clone(), *w))
    }

    /// Compute landscape ruggedness: fraction of genotypes that are local optima.
    pub fn ruggedness(&self) -> f64 {
        let total = self.fitness_map.len();
        let optima = self.local_optima().len();
        optima as f64 / total.max(1) as f64
    }
}

// ============================================================================
// Landscape Ruggedness Metrics
// ============================================================================

/// Ruggedness analysis of a fitness landscape.
#[derive(Debug, Clone)]
pub struct LandscapeRuggedness {
    /// Number of local optima.
    pub local_optima_count: usize,
    /// Fraction of genotypes that are local optima.
    pub ruggedness_index: f64,
    /// Fitness correlation at distance 1.
    pub autocorrelation_d1: f64,
    /// Correlation length (distance where autocorrelation = 1/e).
    pub correlation_length: f64,
}

/// **Theorem (Fitness Autocorrelation):**
///
/// The fitness correlation at Hamming distance d is:
/// r(d) = Cov(W(x), W(y)) / Var(W)  for all (x, y) with d_H(x, y) = d
///
/// For NK model: r(d) = (1 - d/N)^{K+1} (Kauffman approximation)
///
/// This measures how "smooth" the landscape is:
/// - r(1) close to 1: smooth (additive)
/// - r(1) close to 0: rugged
pub fn analyze_ruggedness(landscape: &FitnessLandscape) -> LandscapeRuggedness {
    let all_fitness: Vec<f64> = landscape.fitness_map.values().map(|w| w.0).collect();

    // Mean and variance
    let mean = all_fitness.iter().sum::<f64>() / all_fitness.len().max(1) as f64;
    let variance = all_fitness.iter().map(|w| (w - mean).powi(2)).sum::<f64>()
        / all_fitness.len().max(1) as f64;

    // Compute r(1): correlation at distance 1
    let autocorr_d1 = match variance > 1e-10 {
        true => {
            let genotypes: Vec<&Genotype> = landscape.fitness_map.keys().collect();
            let pairs_d1: Vec<(f64, f64)> = genotypes
                .iter()
                .flat_map(|g1| {
                    g1.neighbors()
                        .iter()
                        .filter_map(|g2| {
                            landscape
                                .fitness(g1)
                                .zip(landscape.fitness(g2))
                                .map(|(w1, w2)| (w1.0, w2.0))
                        })
                        .collect::<Vec<_>>()
                })
                .collect();

            let covariance: f64 = pairs_d1
                .iter()
                .map(|(w1, w2)| (w1 - mean) * (w2 - mean))
                .sum::<f64>()
                / pairs_d1.len().max(1) as f64;

            covariance / variance
        }
        false => 1.0,
    };

    // Correlation length from NK model approximation
    let n = landscape.params.n_loci as f64;
    let k = landscape.params.k_epistasis as f64;
    let corr_length = match autocorr_d1 > 0.0 && autocorr_d1 < 1.0 {
        true => -1.0 / autocorr_d1.ln(),
        false => n, // Smooth landscape: correlation persists across whole space
    };

    LandscapeRuggedness {
        local_optima_count: landscape.local_optima().len(),
        ruggedness_index: landscape.ruggedness(),
        autocorrelation_d1: autocorr_d1,
        correlation_length: corr_length.min(n),
    }
}

// ============================================================================
// Epistasis
// ============================================================================

/// Epistatic interaction between loci.
///
/// Epistasis = non-additive fitness effects: W(AB) != W(A) + W(B) - W(ancestral)
#[derive(Debug, Clone, PartialEq)]
pub enum EpistaticInteraction {
    /// Magnitude epistasis: |W(AB) - W(A) - W(B) + W(0)| > 0
    Magnitude {
        locus_a: usize,
        locus_b: usize,
        deviation: f64,
    },
    /// Sign epistasis: mutation beneficial alone, deleterious in combination (or vice versa)
    Sign {
        locus_a: usize,
        locus_b: usize,
        single_effect_a: f64,
        single_effect_b: f64,
        combined_effect: f64,
    },
    /// Reciprocal sign epistasis: both mutations reverse effect in combination
    Reciprocal { locus_a: usize, locus_b: usize },
}

/// **Theorem (Epistasis Detection):**
///
/// Given genotypes: 00, 10, 01, 11 (at loci A, B)
/// Epistasis deviation: e = W(11) - W(10) - W(01) + W(00)
///
/// - e = 0: additive (no epistasis)
/// - e != 0: magnitude epistasis
/// - Sign changes in single vs double mutant: sign epistasis
/// - Both single mutations reverse sign: reciprocal sign epistasis
pub fn detect_epistasis(
    landscape: &FitnessLandscape,
    locus_a: usize,
    locus_b: usize,
) -> Option<EpistaticInteraction> {
    let n = landscape.params.n_loci;
    (locus_a < n && locus_b < n && locus_a != locus_b)
        .then(|| {
            // Build the four genotypes: 00, 10, 01, 11 at loci a, b (rest = wildtype)
            let genotypes: Vec<Genotype> =
                [(false, false), (true, false), (false, true), (true, true)]
                    .iter()
                    .map(|&(a_val, b_val)| {
                        let mut loci = vec![false; n];
                        loci[locus_a] = a_val;
                        loci[locus_b] = b_val;
                        Genotype::new(&loci)
                    })
                    .collect();

            let fitnesses: Option<Vec<f64>> = genotypes
                .iter()
                .map(|g| landscape.fitness(g).map(|w| w.0))
                .collect();

            fitnesses.map(|w| {
                let w00 = w[0];
                let w10 = w[1];
                let w01 = w[2];
                let w11 = w[3];

                let single_a = w10 - w00;
                let single_b = w01 - w00;
                let combined = w11 - w00;
                let deviation = w11 - w10 - w01 + w00;

                // Check for reciprocal sign epistasis
                let sign_a_alone = single_a > 0.0;
                let sign_b_alone = single_b > 0.0;
                let sign_a_with_b = (w11 - w01) > 0.0;
                let sign_b_with_a = (w11 - w10) > 0.0;

                match (sign_a_alone != sign_a_with_b, sign_b_alone != sign_b_with_a) {
                    (true, true) => EpistaticInteraction::Reciprocal { locus_a, locus_b },
                    (true, false) | (false, true) => EpistaticInteraction::Sign {
                        locus_a,
                        locus_b,
                        single_effect_a: single_a,
                        single_effect_b: single_b,
                        combined_effect: combined,
                    },
                    (false, false) => EpistaticInteraction::Magnitude {
                        locus_a,
                        locus_b,
                        deviation,
                    },
                }
            })
        })
        .flatten()
}

// ============================================================================
// Adaptive Walks
// ============================================================================

/// An adaptive walk: a sequence of fitness-increasing mutations.
///
/// Categorical interpretation: a path in the fitness graph category
/// where every morphism (mutation) increases the fitness functor value.
#[derive(Debug, Clone, PartialEq)]
pub struct AdaptiveWalk {
    /// Sequence of genotypes visited.
    pub path: Vec<Genotype>,
    /// Fitness at each step.
    pub fitness_trajectory: Vec<FitnessValue>,
    /// Whether the walk reached a local optimum.
    pub reached_optimum: bool,
}

impl AdaptiveWalk {
    /// Length of the walk (number of mutations).
    pub fn length(&self) -> usize {
        self.path.len().saturating_sub(1)
    }

    /// Total fitness gain.
    pub fn fitness_gain(&self) -> f64 {
        match (
            self.fitness_trajectory.first(),
            self.fitness_trajectory.last(),
        ) {
            (Some(first), Some(last)) => last.0 - first.0,
            _ => 0.0,
        }
    }
}

/// **Theorem (Greedy Adaptive Walk):**
///
/// Starting from genotype x, repeatedly mutate to the neighbor with highest
/// fitness until reaching a local optimum. This is a greedy hill-climbing
/// algorithm on the fitness landscape.
///
/// Properties:
/// - Always terminates (fitness strictly increases, finite genotype space)
/// - Reaches a local optimum
/// - May not reach the global optimum (trapped in local optima)
pub fn greedy_adaptive_walk(
    landscape: &FitnessLandscape,
    start: &Genotype,
) -> Option<AdaptiveWalk> {
    landscape.fitness(start).map(|initial_fitness| {
        let (path, fitness_trajectory) = std::iter::successors(
            Some((start.clone(), initial_fitness)),
            |(current, current_fitness)| {
                current
                    .neighbors()
                    .into_iter()
                    .filter_map(|neighbor| {
                        landscape
                            .fitness(&neighbor)
                            .filter(|w| w.0 > current_fitness.0)
                            .map(|w| (neighbor, w))
                    })
                    .max_by(|(_, w1), (_, w2)| {
                        w1.0.partial_cmp(&w2.0).unwrap_or(std::cmp::Ordering::Equal)
                    })
            },
        )
        .fold(
            (Vec::new(), Vec::new()),
            |(mut path, mut fitness), (g, w)| {
                path.push(g);
                fitness.push(w);
                (path, fitness)
            },
        );

        let reached_optimum = path
            .last()
            .map(|g| landscape.is_local_optimum(g))
            .unwrap_or(false);

        AdaptiveWalk {
            path,
            fitness_trajectory,
            reached_optimum,
        }
    })
}

// ============================================================================
// Fitness Verdict
// ============================================================================

/// Overall fitness landscape analysis verdict.
#[derive(Debug, Clone)]
pub struct FitnessVerdict {
    /// NK model parameters.
    pub params: NKParameters,
    /// Number of genotypes.
    pub genotype_count: usize,
    /// Global optimum genotype and fitness.
    pub global_optimum: Option<(Genotype, FitnessValue)>,
    /// Number of local optima.
    pub local_optima_count: usize,
    /// Ruggedness analysis.
    pub ruggedness: LandscapeRuggedness,
    /// Whether landscape is "searchable" (few local optima, high correlation).
    pub is_searchable: bool,
}

/// **Theorem (Landscape Searchability):**
///
/// A landscape is "searchable" (adaptive walks reliably find global optimum) when:
/// 1. Few local optima (ruggedness index < 0.1)
/// 2. High autocorrelation (r(1) > 0.5)
/// 3. Long correlation length (> N/2)
///
/// These conditions are satisfied for K << N in the NK model.
pub fn analyze_landscape(landscape: &FitnessLandscape) -> FitnessVerdict {
    let ruggedness = analyze_ruggedness(landscape);
    let n = landscape.params.n_loci as f64;

    let is_searchable = ruggedness.ruggedness_index < 0.1
        && ruggedness.autocorrelation_d1 > 0.5
        && ruggedness.correlation_length > n / 2.0;

    FitnessVerdict {
        params: landscape.params.clone(),
        genotype_count: landscape.fitness_map.len(),
        global_optimum: landscape.global_optimum(),
        local_optima_count: ruggedness.local_optima_count,
        ruggedness,
        is_searchable,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_genotype_hamming_distance() {
        let g1 = Genotype::new(&[false, false, false]);
        let g2 = Genotype::new(&[true, false, true]);
        assert_eq!(g1.hamming_distance(&g2), 2);
        assert_eq!(g1.hamming_distance(&g1), 0);
    }

    #[test]
    fn test_genotype_neighbors() {
        let g = Genotype::new(&[false, false]);
        let neighbors = g.neighbors();
        assert_eq!(neighbors.len(), 2);
        assert!(neighbors.iter().all(|n| g.hamming_distance(n) == 1));
    }

    #[test]
    fn test_additive_landscape_single_optimum() {
        // Additive landscape: W(x) = sum of positive locus effects
        // Global optimum = all-true genotype
        let effects = vec![1.0, 2.0, 3.0];
        let landscape = FitnessLandscape::additive(&effects);

        let optima = landscape.local_optima();
        assert_eq!(
            optima.len(),
            1,
            "Additive landscape has single global optimum"
        );

        let global = landscape.global_optimum().unwrap();
        assert!(global.0.loci.iter().all(|&b| b), "Optimum is all-derived");
        assert!(
            (global.1 .0 - 6.0).abs() < 1e-10,
            "Fitness = sum of effects"
        );
    }

    #[test]
    fn test_nk_parameters_expected_optima() {
        let additive = NKParameters::additive(10);
        assert!(
            additive.expected_local_optima() < 2.0,
            "Additive landscape has ~1 optimum"
        );

        let rugged = NKParameters::maximally_rugged(10);
        assert!(
            rugged.expected_local_optima() > 10.0,
            "Maximally rugged has many optima"
        );
    }

    #[test]
    fn test_epistasis_detection_additive() {
        // Additive landscape: no epistasis
        let effects = vec![1.0, 2.0, 3.0];
        let landscape = FitnessLandscape::additive(&effects);

        let epistasis = detect_epistasis(&landscape, 0, 1).unwrap();
        match epistasis {
            EpistaticInteraction::Magnitude { deviation, .. } => {
                assert!(
                    deviation.abs() < 1e-10,
                    "Additive landscape has no epistasis"
                );
            }
            _ => panic!("Expected magnitude epistasis with zero deviation"),
        }
    }

    #[test]
    fn test_greedy_walk_reaches_optimum() {
        let effects = vec![1.0, 2.0];
        let landscape = FitnessLandscape::additive(&effects);
        let start = Genotype::wildtype(2);

        let walk = greedy_adaptive_walk(&landscape, &start).unwrap();
        assert!(walk.reached_optimum, "Greedy walk reaches local optimum");
        assert!(walk.fitness_gain() > 0.0, "Fitness increased");
    }

    #[test]
    fn test_ruggedness_additive_landscape() {
        let effects = vec![1.0, 2.0, 3.0];
        let landscape = FitnessLandscape::additive(&effects);

        let ruggedness = analyze_ruggedness(&landscape);
        assert!(
            ruggedness.ruggedness_index < 0.2,
            "Additive landscape has low ruggedness"
        );
        assert!(
            ruggedness.autocorrelation_d1 > 0.3,
            "Additive landscape has positive autocorrelation"
        );
    }

    #[test]
    fn test_landscape_searchability() {
        let effects = vec![1.0, 2.0, 3.0, 4.0];
        let landscape = FitnessLandscape::additive(&effects);

        let verdict = analyze_landscape(&landscape);
        assert!(verdict.is_searchable, "Additive landscape is searchable");
        assert_eq!(
            verdict.local_optima_count, 1,
            "Single local (global) optimum"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l449_evolutionary_topology__fitness_landscape.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fitness_landscape.rs bytes=16187 sha256=046d737c5eaf880c593f936651f326bf78160bf8585b6634807e1b41a5a2c95d

use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Genotype {
    pub loci: Vec<bool>,
}

impl Genotype {
    pub fn new(loci: &[bool]) -> Self {
        Self {
            loci: loci.to_vec(),
        }
    }

    pub fn wildtype(n: usize) -> Self {
        Self {
            loci: vec![false; n],
        }
    }

    pub fn len(&self) -> usize {
        self.loci.len()
    }

    pub fn is_empty(&self) -> bool {
        self.loci.is_empty()
    }

    pub fn hamming_distance(&self, other: &Self) -> usize {
        self.loci
            .iter()
            .zip(other.loci.iter())
            .filter(|(a, b)| a != b)
            .count()
    }

    pub fn neighbors(&self) -> Vec<Genotype> {
        (0..self.loci.len())
            .map(|i| {
                let mut new_loci = self.loci.clone();
                new_loci[i] = !new_loci[i];
                Genotype { loci: new_loci }
            })
            .collect()
    }

    pub fn mutate(&self, position: usize) -> Option<Genotype> {
        (position < self.loci.len()).then(|| {
            let mut new_loci = self.loci.clone();
            new_loci[position] = !new_loci[position];
            Genotype { loci: new_loci }
        })
    }

    pub fn derived_count(&self) -> usize {
        self.loci.iter().filter(|&&b| b).count()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, PartialOrd)]
pub struct FitnessValue(pub f64);

impl FitnessValue {
    pub fn new(w: f64) -> Self {
        Self(w)
    }

    pub fn zero() -> Self {
        Self(0.0)
    }

    pub fn one() -> Self {
        Self(1.0)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NKParameters {
    pub n_loci: usize,
    pub k_epistasis: usize,
}

impl NKParameters {
    pub fn new(n_loci: usize, k_epistasis: usize) -> Self {
        assert!(k_epistasis < n_loci, "K must be < N");
        Self {
            n_loci,
            k_epistasis,
        }
    }

    pub fn additive(n_loci: usize) -> Self {
        Self {
            n_loci,
            k_epistasis: 0,
        }
    }

    pub fn maximally_rugged(n_loci: usize) -> Self {
        Self {
            n_loci,
            k_epistasis: n_loci.saturating_sub(1),
        }
    }

    pub fn expected_local_optima(&self) -> f64 {
        let n = self.n_loci as f64;
        let k = self.k_epistasis as f64;

        let base = 2.0_f64.powf(n);
        let factor = (1.0 / (n + 1.0)).powf((k + 1.0) / (k + 2.0));
        base * factor
    }
}

#[derive(Debug, Clone)]
pub struct FitnessLandscape {
    pub params: NKParameters,
    pub fitness_map: BTreeMap<Genotype, FitnessValue>,
}

impl FitnessLandscape {
    pub fn new(params: NKParameters, fitness_map: BTreeMap<Genotype, FitnessValue>) -> Self {
        Self {
            params,
            fitness_map,
        }
    }

    pub fn additive(locus_effects: &[f64]) -> Self {
        let n = locus_effects.len();
        let params = NKParameters::additive(n);

        let fitness_map = (0..(1 << n))
            .map(|bits| {
                let loci: Vec<bool> = (0..n).map(|i| (bits >> i) & 1 == 1).collect();
                let genotype = Genotype::new(&loci);
                let fitness: f64 = loci
                    .iter()
                    .enumerate()
                    .filter(|(_, &b)| b)
                    .map(|(i, _)| locus_effects[i])
                    .sum();
                (genotype, FitnessValue::new(fitness))
            })
            .collect();

        Self {
            params,
            fitness_map,
        }
    }

    pub fn fitness(&self, genotype: &Genotype) -> Option<FitnessValue> {
        self.fitness_map.get(genotype).copied()
    }

    pub fn is_local_optimum(&self, genotype: &Genotype) -> bool {
        self.fitness(genotype)
            .map(|w| {
                genotype
                    .neighbors()
                    .iter()
                    .filter_map(|neighbor| self.fitness(neighbor))
                    .all(|w_neighbor| w.0 >= w_neighbor.0)
            })
            .unwrap_or(false)
    }

    pub fn local_optima(&self) -> Vec<Genotype> {
        self.fitness_map
            .keys()
            .filter(|g| self.is_local_optimum(g))
            .cloned()
            .collect()
    }

    pub fn global_optimum(&self) -> Option<(Genotype, FitnessValue)> {
        self.fitness_map
            .iter()
            .max_by(|(_, w1), (_, w2)| w1.0.partial_cmp(&w2.0).unwrap_or(std::cmp::Ordering::Equal))
            .map(|(g, w)| (g.clone(), *w))
    }

    pub fn ruggedness(&self) -> f64 {
        let total = self.fitness_map.len();
        let optima = self.local_optima().len();
        optima as f64 / total.max(1) as f64
    }
}

#[derive(Debug, Clone)]
pub struct LandscapeRuggedness {
    pub local_optima_count: usize,
    pub ruggedness_index: f64,
    pub autocorrelation_d1: f64,
    pub correlation_length: f64,
}

pub fn analyze_ruggedness(landscape: &FitnessLandscape) -> LandscapeRuggedness {
    let all_fitness: Vec<f64> = landscape.fitness_map.values().map(|w| w.0).collect();

    let mean = all_fitness.iter().sum::<f64>() / all_fitness.len().max(1) as f64;
    let variance = all_fitness.iter().map(|w| (w - mean).powi(2)).sum::<f64>()
        / all_fitness.len().max(1) as f64;

    let autocorr_d1 = match variance > 1e-10 {
        true => {
            let genotypes: Vec<&Genotype> = landscape.fitness_map.keys().collect();
            let pairs_d1: Vec<(f64, f64)> = genotypes
                .iter()
                .flat_map(|g1| {
                    g1.neighbors()
                        .iter()
                        .filter_map(|g2| {
                            landscape
                                .fitness(g1)
                                .zip(landscape.fitness(g2))
                                .map(|(w1, w2)| (w1.0, w2.0))
                        })
                        .collect::<Vec<_>>()
                })
                .collect();

            let covariance: f64 = pairs_d1
                .iter()
                .map(|(w1, w2)| (w1 - mean) * (w2 - mean))
                .sum::<f64>()
                / pairs_d1.len().max(1) as f64;

            covariance / variance
        }
        false => 1.0,
    };

    let n = landscape.params.n_loci as f64;
    let k = landscape.params.k_epistasis as f64;
    let corr_length = match autocorr_d1 > 0.0 && autocorr_d1 < 1.0 {
        true => -1.0 / autocorr_d1.ln(),
        false => n, // Smooth landscape: correlation persists across whole space
    };

    LandscapeRuggedness {
        local_optima_count: landscape.local_optima().len(),
        ruggedness_index: landscape.ruggedness(),
        autocorrelation_d1: autocorr_d1,
        correlation_length: corr_length.min(n),
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum EpistaticInteraction {
    Magnitude {
        locus_a: usize,
        locus_b: usize,
        deviation: f64,
    },
    Sign {
        locus_a: usize,
        locus_b: usize,
        single_effect_a: f64,
        single_effect_b: f64,
        combined_effect: f64,
    },
    Reciprocal { locus_a: usize, locus_b: usize },
}

pub fn detect_epistasis(
    landscape: &FitnessLandscape,
    locus_a: usize,
    locus_b: usize,
) -> Option<EpistaticInteraction> {
    let n = landscape.params.n_loci;
    (locus_a < n && locus_b < n && locus_a != locus_b)
        .then(|| {
            let genotypes: Vec<Genotype> =
                [(false, false), (true, false), (false, true), (true, true)]
                    .iter()
                    .map(|&(a_val, b_val)| {
                        let mut loci = vec![false; n];
                        loci[locus_a] = a_val;
                        loci[locus_b] = b_val;
                        Genotype::new(&loci)
                    })
                    .collect();

            let fitnesses: Option<Vec<f64>> = genotypes
                .iter()
                .map(|g| landscape.fitness(g).map(|w| w.0))
                .collect();

            fitnesses.map(|w| {
                let w00 = w[0];
                let w10 = w[1];
                let w01 = w[2];
                let w11 = w[3];

                let single_a = w10 - w00;
                let single_b = w01 - w00;
                let combined = w11 - w00;
                let deviation = w11 - w10 - w01 + w00;

                let sign_a_alone = single_a > 0.0;
                let sign_b_alone = single_b > 0.0;
                let sign_a_with_b = (w11 - w01) > 0.0;
                let sign_b_with_a = (w11 - w10) > 0.0;

                match (sign_a_alone != sign_a_with_b, sign_b_alone != sign_b_with_a) {
                    (true, true) => EpistaticInteraction::Reciprocal { locus_a, locus_b },
                    (true, false) | (false, true) => EpistaticInteraction::Sign {
                        locus_a,
                        locus_b,
                        single_effect_a: single_a,
                        single_effect_b: single_b,
                        combined_effect: combined,
                    },
                    (false, false) => EpistaticInteraction::Magnitude {
                        locus_a,
                        locus_b,
                        deviation,
                    },
                }
            })
        })
        .flatten()
}

#[derive(Debug, Clone, PartialEq)]
pub struct AdaptiveWalk {
    pub path: Vec<Genotype>,
    pub fitness_trajectory: Vec<FitnessValue>,
    pub reached_optimum: bool,
}

impl AdaptiveWalk {
    pub fn length(&self) -> usize {
        self.path.len().saturating_sub(1)
    }

    pub fn fitness_gain(&self) -> f64 {
        match (
            self.fitness_trajectory.first(),
            self.fitness_trajectory.last(),
        ) {
            (Some(first), Some(last)) => last.0 - first.0,
            _ => 0.0,
        }
    }
}

pub fn greedy_adaptive_walk(
    landscape: &FitnessLandscape,
    start: &Genotype,
) -> Option<AdaptiveWalk> {
    landscape.fitness(start).map(|initial_fitness| {
        let (path, fitness_trajectory) = std::iter::successors(
            Some((start.clone(), initial_fitness)),
            |(current, current_fitness)| {
                current
                    .neighbors()
                    .into_iter()
                    .filter_map(|neighbor| {
                        landscape
                            .fitness(&neighbor)
                            .filter(|w| w.0 > current_fitness.0)
                            .map(|w| (neighbor, w))
                    })
                    .max_by(|(_, w1), (_, w2)| {
                        w1.0.partial_cmp(&w2.0).unwrap_or(std::cmp::Ordering::Equal)
                    })
            },
        )
        .fold(
            (Vec::new(), Vec::new()),
            |(mut path, mut fitness), (g, w)| {
                path.push(g);
                fitness.push(w);
                (path, fitness)
            },
        );

        let reached_optimum = path
            .last()
            .map(|g| landscape.is_local_optimum(g))
            .unwrap_or(false);

        AdaptiveWalk {
            path,
            fitness_trajectory,
            reached_optimum,
        }
    })
}

#[derive(Debug, Clone)]
pub struct FitnessVerdict {
    pub params: NKParameters,
    pub genotype_count: usize,
    pub global_optimum: Option<(Genotype, FitnessValue)>,
    pub local_optima_count: usize,
    pub ruggedness: LandscapeRuggedness,
    pub is_searchable: bool,
}

pub fn analyze_landscape(landscape: &FitnessLandscape) -> FitnessVerdict {
    let ruggedness = analyze_ruggedness(landscape);
    let n = landscape.params.n_loci as f64;

    let is_searchable = ruggedness.ruggedness_index < 0.1
        && ruggedness.autocorrelation_d1 > 0.5
        && ruggedness.correlation_length > n / 2.0;

    FitnessVerdict {
        params: landscape.params.clone(),
        genotype_count: landscape.fitness_map.len(),
        global_optimum: landscape.global_optimum(),
        local_optima_count: ruggedness.local_optima_count,
        ruggedness,
        is_searchable,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_genotype_hamming_distance() {
        let g1 = Genotype::new(&[false, false, false]);
        let g2 = Genotype::new(&[true, false, true]);
        assert_eq!(g1.hamming_distance(&g2), 2);
        assert_eq!(g1.hamming_distance(&g1), 0);
    }

    #[test]
    fn test_genotype_neighbors() {
        let g = Genotype::new(&[false, false]);
        let neighbors = g.neighbors();
        assert_eq!(neighbors.len(), 2);
        assert!(neighbors.iter().all(|n| g.hamming_distance(n) == 1));
    }

    #[test]
    fn test_additive_landscape_single_optimum() {
        let effects = vec![1.0, 2.0, 3.0];
        let landscape = FitnessLandscape::additive(&effects);

        let optima = landscape.local_optima();
        assert_eq!(
            optima.len(),
            1,
            "Additive landscape has single global optimum"
        );

        let global = landscape.global_optimum().unwrap();
        assert!(global.0.loci.iter().all(|&b| b), "Optimum is all-derived");
        assert!(
            (global.1 .0 - 6.0).abs() < 1e-10,
            "Fitness = sum of effects"
        );
    }

    #[test]
    fn test_nk_parameters_expected_optima() {
        let additive = NKParameters::additive(10);
        assert!(
            additive.expected_local_optima() < 2.0,
            "Additive landscape has ~1 optimum"
        );

        let rugged = NKParameters::maximally_rugged(10);
        assert!(
            rugged.expected_local_optima() > 10.0,
            "Maximally rugged has many optima"
        );
    }

    #[test]
    fn test_epistasis_detection_additive() {
        let effects = vec![1.0, 2.0, 3.0];
        let landscape = FitnessLandscape::additive(&effects);

        let epistasis = detect_epistasis(&landscape, 0, 1).unwrap();
        match epistasis {
            EpistaticInteraction::Magnitude { deviation, .. } => {
                assert!(
                    deviation.abs() < 1e-10,
                    "Additive landscape has no epistasis"
                );
            }
            _ => panic!("Expected magnitude epistasis with zero deviation"),
        }
    }

    #[test]
    fn test_greedy_walk_reaches_optimum() {
        let effects = vec![1.0, 2.0];
        let landscape = FitnessLandscape::additive(&effects);
        let start = Genotype::wildtype(2);

        let walk = greedy_adaptive_walk(&landscape, &start).unwrap();
        assert!(walk.reached_optimum, "Greedy walk reaches local optimum");
        assert!(walk.fitness_gain() > 0.0, "Fitness increased");
    }

    #[test]
    fn test_ruggedness_additive_landscape() {
        let effects = vec![1.0, 2.0, 3.0];
        let landscape = FitnessLandscape::additive(&effects);

        let ruggedness = analyze_ruggedness(&landscape);
        assert!(
            ruggedness.ruggedness_index < 0.2,
            "Additive landscape has low ruggedness"
        );
        assert!(
            ruggedness.autocorrelation_d1 > 0.3,
            "Additive landscape has positive autocorrelation"
        );
    }

    #[test]
    fn test_landscape_searchability() {
        let effects = vec![1.0, 2.0, 3.0, 4.0];
        let landscape = FitnessLandscape::additive(&effects);

        let verdict = analyze_landscape(&landscape);
        assert!(verdict.is_searchable, "Additive landscape is searchable");
        assert_eq!(
            verdict.local_optima_count, 1,
            "Single local (global) optimum"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fitness_landscape.rs
