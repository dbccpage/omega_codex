
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct FitnessVector {
    pub sbe_yield: f64,
    pub morphism_productivity: f64,
    pub quality: f64,
    pub domain_novelty: f64,
    pub genealogical_influence: f64,
    pub pagerank_centrality: f64,
    pub epistemic_value: f64,
    pub epistemic_exploration_value: f64,
    pub phase_coherence: f64,

    pub trap_trigger_rate: f64,
    pub conceptual_loop_count: u32,
    pub textbook_regression_rate: f64,
    pub epistemic_cost: f64,

    #[serde(default)]
    pub crowding_distance: f64,
}

impl Default for FitnessVector {
    fn default() -> Self {
        Self {
            sbe_yield: 0.0,
            morphism_productivity: 0.0,
            quality: 0.0,
            domain_novelty: 0.0,
            genealogical_influence: 0.0,
            pagerank_centrality: 0.0,
            epistemic_value: 0.0,
            epistemic_exploration_value: 0.0,
            phase_coherence: 0.0,
            trap_trigger_rate: 0.0,
            conceptual_loop_count: 0,
            textbook_regression_rate: 0.0,
            epistemic_cost: 0.0,
            crowding_distance: 0.0,
        }
    }
}

impl FitnessVector {
    pub fn pareto_dominates(&self, other: &FitnessVector) -> bool {
        let mut dominated_in_any = false;
        let mut strictly_better_in_any = false;

        for (s, o) in self
            .positive_dims()
            .iter()
            .zip(other.positive_dims().iter())
        {
            if s < o {
                dominated_in_any = true;
            }
            if s > o {
                strictly_better_in_any = true;
            }
        }

        for (s, o) in self.anti_dims().iter().zip(other.anti_dims().iter()) {
            if s > o {
                dominated_in_any = true;
            }
            if s < o {
                strictly_better_in_any = true;
            }
        }

        !dominated_in_any && strictly_better_in_any
    }

    pub fn pareto_cmp(&self, other: &FitnessVector) -> std::cmp::Ordering {
        if self.pareto_dominates(other) {
            std::cmp::Ordering::Greater
        } else if other.pareto_dominates(self) {
            std::cmp::Ordering::Less
        } else {
            let cd_cmp = self.crowding_distance.partial_cmp(&other.crowding_distance);
            match cd_cmp {
                Some(std::cmp::Ordering::Equal) | None => {
                    self.composite_score()
                        .partial_cmp(&other.composite_score())
                        .unwrap_or(std::cmp::Ordering::Equal)
                }
                Some(ord) => ord,
            }
        }
    }

    fn positive_dims(&self) -> [f64; 9] {
        [
            self.sbe_yield,
            self.morphism_productivity,
            self.quality,
            self.domain_novelty,
            self.genealogical_influence,
            self.pagerank_centrality,
            self.epistemic_value,
            self.epistemic_exploration_value,
            self.phase_coherence,
        ]
    }

    fn anti_dims(&self) -> [f64; 4] {
        [
            self.trap_trigger_rate,
            self.conceptual_loop_count as f64,
            self.textbook_regression_rate,
            self.epistemic_cost,
        ]
    }

    pub fn composite_score(&self) -> f64 {
        let positive = self.epistemic_value * 5.0
            + self.quality * 4.0
            + self.sbe_yield * 3.0
            + self.morphism_productivity * 2.0
            + self.domain_novelty * 1.0
            + self.genealogical_influence * 3.0
            + self.pagerank_centrality * 2.0
            + self.epistemic_exploration_value * 2.0
            + self.phase_coherence * 2.0;

        let negative = self.trap_trigger_rate * 4.0
            + (self.conceptual_loop_count as f64).min(5.0) * 2.0
            + self.textbook_regression_rate * 1.5
            + self.epistemic_cost * 3.0;

        positive - negative
    }

    pub fn is_alive(&self) -> bool {
        if self.phase_coherence < 0.0 {
            return true;
        }
        if self.epistemic_value < 0.05 {
            return false;
        }
        if self.trap_trigger_rate > self.quality {
            return false;
        }
        if self.conceptual_loop_count >= 3 {
            return false;
        }
        true
    }

    pub fn update(&mut self, observation: &FitnessObservation) {
        let alpha = 0.3; // EMA smoothing factor

        self.sbe_yield = ema(self.sbe_yield, observation.sbe_score, alpha);
        self.quality = ema(
            self.quality,
            if observation.curator_approved {
                1.0
            } else {
                0.0
            },
            alpha,
        );
        self.trap_trigger_rate = ema(
            self.trap_trigger_rate,
            observation.trap_alerts as f64 / (observation.trap_alerts as f64 + 1.0),
            alpha,
        );
        self.textbook_regression_rate = ema(
            self.textbook_regression_rate,
            if observation.textbook_regression {
                1.0
            } else {
                0.0
            },
            alpha,
        );

        if observation.conceptual_loop {
            self.conceptual_loop_count += 1;
        }

        self.epistemic_value = ema(
            self.epistemic_value,
            observation.epistemic_value_estimate,
            alpha,
        );

        let exploration_signal = if observation.curator_approved {
            observation.exploration_novelty
        } else if observation.trap_alerts > 0 {
            -observation.exploration_novelty * 0.5
        } else {
            0.0
        };
        self.epistemic_exploration_value = ema(
            self.epistemic_exploration_value,
            exploration_signal.clamp(0.0, 1.0),
            alpha,
        );

        self.phase_coherence = ema(self.phase_coherence, observation.phase_coherence, alpha);

        self.epistemic_cost = ema(self.epistemic_cost, observation.epistemic_cost, alpha);

        self.morphism_productivity = ema(
            self.morphism_productivity,
            observation.morphism_reuse_count,
            alpha,
        );

        self.domain_novelty = ema(self.domain_novelty, observation.domain_tag_diversity, alpha);

        self.genealogical_influence = ema(
            self.genealogical_influence,
            observation.descendant_survival_rate,
            alpha,
        );
    }
}

fn ema(old: f64, new: f64, alpha: f64) -> f64 {
    alpha * new + (1.0 - alpha) * old
}

pub fn crowding_distances(population: &[FitnessVector]) -> Vec<f64> {
    let n = population.len();
    if n == 0 {
        return vec![];
    }
    if n <= 2 {
        return vec![f64::INFINITY; n];
    }

    let mut distances = vec![0.0f64; n];

    let objective_extractors: Vec<Box<dyn Fn(&FitnessVector) -> f64>> = vec![
        Box::new(|f: &FitnessVector| f.sbe_yield),
        Box::new(|f: &FitnessVector| f.morphism_productivity),
        Box::new(|f: &FitnessVector| f.quality),
        Box::new(|f: &FitnessVector| f.domain_novelty),
        Box::new(|f: &FitnessVector| f.genealogical_influence),
        Box::new(|f: &FitnessVector| f.pagerank_centrality),
        Box::new(|f: &FitnessVector| f.epistemic_value),
        Box::new(|f: &FitnessVector| f.epistemic_exploration_value),
        Box::new(|f: &FitnessVector| f.phase_coherence),
        Box::new(|f: &FitnessVector| -f.trap_trigger_rate),
        Box::new(|f: &FitnessVector| -(f.conceptual_loop_count as f64)),
        Box::new(|f: &FitnessVector| -f.textbook_regression_rate),
        Box::new(|f: &FitnessVector| -f.epistemic_cost),
    ];

    objective_extractors.iter().for_each(|extractor| {
        let mut indices: Vec<usize> = (0..n).collect();
        indices.sort_by(|&a, &b| {
            let va = extractor(&population[a]);
            let vb = extractor(&population[b]);
            va.partial_cmp(&vb).unwrap_or(std::cmp::Ordering::Equal)
        });

        let values: Vec<f64> = indices.iter().map(|&i| extractor(&population[i])).collect();

        let f_min = values.first().copied().unwrap_or(0.0);
        let f_max = values.last().copied().unwrap_or(0.0);
        let range = f_max - f_min;

        distances[indices[0]] = f64::INFINITY;
        distances[indices[n - 1]] = f64::INFINITY;

        if range > 1e-10 {
            let finite_indices: Vec<usize> = (1..(n - 1))
                .filter(|&i| distances[indices[i]].is_finite())
                .collect();
            for i in finite_indices {
                let idx = indices[i];
                distances[idx] += (values[i + 1] - values[i - 1]) / range;
            }
        }
    });

    distances
}

pub fn update_crowding_distances(population: &mut [FitnessVector]) {
    let distances = crowding_distances(population);
    population
        .iter_mut()
        .zip(distances)
        .for_each(|(fitness, dist)| {
            fitness.crowding_distance = dist;
        });
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct FitnessObservation {
    pub sbe_score: f64,
    pub curator_approved: bool,
    pub trap_alerts: u32,
    pub textbook_regression: bool,
    pub conceptual_loop: bool,
    pub epistemic_value_estimate: f64,
    pub exploration_novelty: f64,
    pub epistemic_cost: f64,
    pub phase_coherence: f64,
    #[serde(default)]
    pub morphism_reuse_count: f64,
    #[serde(default)]
    pub domain_tag_diversity: f64,
    #[serde(default)]
    pub descendant_survival_rate: f64,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_default_fitness() {
        let f = FitnessVector::default();
        assert_eq!(f.composite_score(), 0.0);
        assert!(!f.is_alive()); // Epistemic value too low
    }

    #[test]
    fn test_alive_morphism() {
        let f = FitnessVector {
            epistemic_value: 0.8,
            quality: 0.7,
            sbe_yield: 0.9,
            trap_trigger_rate: 0.1,
            conceptual_loop_count: 0,
            ..Default::default()
        };
        assert!(f.is_alive());
        assert!(f.composite_score() > 0.0);
    }

    #[test]
    fn test_dead_from_loops() {
        let f = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            conceptual_loop_count: 3,
            ..Default::default()
        };
        assert!(!f.is_alive());
    }

    #[test]
    fn test_dead_from_traps() {
        let f = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.3,
            trap_trigger_rate: 0.5, // Traps > quality
            ..Default::default()
        };
        assert!(!f.is_alive());
    }

    #[test]
    fn test_pareto_dominance_clear() {
        let strong = FitnessVector {
            epistemic_value: 0.8,
            quality: 0.7,
            sbe_yield: 0.9,
            domain_novelty: 0.5,
            trap_trigger_rate: 0.1,
            ..Default::default()
        };
        let weak = FitnessVector {
            epistemic_value: 0.3,
            quality: 0.3,
            sbe_yield: 0.3,
            domain_novelty: 0.2,
            trap_trigger_rate: 0.5,
            ..Default::default()
        };
        assert!(strong.pareto_dominates(&weak));
        assert!(!weak.pareto_dominates(&strong));
    }

    #[test]
    fn test_pareto_incomparable() {
        let a = FitnessVector {
            epistemic_value: 0.9,
            quality: 0.2,
            sbe_yield: 0.5,
            ..Default::default()
        };
        let b = FitnessVector {
            epistemic_value: 0.3,
            quality: 0.9,
            sbe_yield: 0.5,
            ..Default::default()
        };
        assert!(!a.pareto_dominates(&b));
        assert!(!b.pareto_dominates(&a));
        assert_ne!(a.pareto_cmp(&b), std::cmp::Ordering::Equal);
    }

    #[test]
    fn test_pareto_equal_vectors() {
        let a = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            ..Default::default()
        };
        let b = a.clone();
        assert!(!a.pareto_dominates(&b));
        assert_eq!(a.pareto_cmp(&b), std::cmp::Ordering::Equal);
    }

    #[test]
    fn test_pareto_anti_dimension_matters() {
        let a = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            trap_trigger_rate: 0.1,
            ..Default::default()
        };
        let b = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            trap_trigger_rate: 0.5,
            ..Default::default()
        };
        assert!(a.pareto_dominates(&b));
        assert_eq!(a.pareto_cmp(&b), std::cmp::Ordering::Greater);
    }

    #[test]
    fn test_update_ema() {
        let mut f = FitnessVector::default();
        let obs = FitnessObservation {
            sbe_score: 1.0,
            curator_approved: true,
            trap_alerts: 0,
            textbook_regression: false,
            conceptual_loop: false,
            epistemic_value_estimate: 0.9,
            exploration_novelty: 0.0,
            epistemic_cost: 0.0,
            phase_coherence: 0.0,
            ..Default::default()
        };

        f.update(&obs);

        assert!((f.sbe_yield - 0.3).abs() < 1e-10); // 0.3 * 1.0 + 0.7 * 0.0
        assert!((f.epistemic_value - 0.27).abs() < 1e-10); // 0.3 * 0.9 + 0.7 * 0.0
    }

    use proptest::prelude::*;

    proptest! {
        #[test]
        fn test_fitness_update_bounds(
            sbe_score in 0.0..=1.0f64,
            epistemic_cost in 0.0..=1.0f64,
            epistemic_value_estimate in 0.0..=1.0f64,
            exploration_novelty in 0.0..=1.0f64,
            phase_coherence in 0.0..=1.0f64,
            trap_alerts in 0..10u32,
            curator_approved in any::<bool>(),
            textbook_regression in any::<bool>(),
            conceptual_loop in any::<bool>()
        ) {
            let mut f = FitnessVector::default();
            let obs = FitnessObservation {
                sbe_score,
                curator_approved,
                trap_alerts,
                textbook_regression,
                conceptual_loop,
                epistemic_value_estimate,
                exploration_novelty,
                epistemic_cost,
                phase_coherence,
                ..Default::default()
            };

            f.update(&obs);

            assert!(f.sbe_yield >= 0.0 && f.sbe_yield <= 1.0);
            assert!(f.quality >= 0.0 && f.quality <= 1.0);
            assert!(f.trap_trigger_rate >= 0.0 && f.trap_trigger_rate <= 1.0);
            assert!(f.textbook_regression_rate >= 0.0 && f.textbook_regression_rate <= 1.0);
            assert!(f.epistemic_value >= 0.0 && f.epistemic_value <= 1.0);
            assert!(f.epistemic_exploration_value >= 0.0 && f.epistemic_exploration_value <= 1.0);
            assert!(f.epistemic_cost >= 0.0 && f.epistemic_cost <= 1.0);
            assert!(f.phase_coherence >= 0.0 && f.phase_coherence <= 1.0);

            let score = f.composite_score();
            assert!(score.is_finite());
        }
    }

    #[test]
    fn test_phase_coherence_tracks_sign_oscillation() {
        let mut f = FitnessVector::default();
        assert!(
            (f.phase_coherence - 0.0).abs() < 1e-10,
            "Default phase_coherence should be 0.0"
        );

        let obs1 = FitnessObservation {
            sbe_score: 0.8,
            curator_approved: true,
            trap_alerts: 0,
            textbook_regression: false,
            conceptual_loop: false,
            epistemic_value_estimate: 0.7,
            exploration_novelty: 0.3,
            epistemic_cost: 0.1,
            phase_coherence: 0.9, // High coherence = stable phase
            ..Default::default()
        };
        f.update(&obs1);
        assert!(
            f.phase_coherence > 0.2,
            "Phase coherence should increase from observation"
        );

        let obs2 = FitnessObservation {
            sbe_score: 0.7,
            curator_approved: true,
            trap_alerts: 0,
            textbook_regression: false,
            conceptual_loop: false,
            epistemic_value_estimate: 0.6,
            exploration_novelty: 0.2,
            epistemic_cost: 0.1,
            phase_coherence: 0.1, // Low coherence = oscillating phase
            ..Default::default()
        };
        f.update(&obs2);

        assert!(
            f.phase_coherence < 0.5,
            "Phase coherence should decrease with oscillation"
        );
        assert!(
            f.is_alive(),
            "Morphism should remain alive despite low phase coherence"
        );
    }

    #[test]
    fn test_phase_coherence_contributes_to_composite_score() {
        let high_coherence = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            sbe_yield: 0.5,
            phase_coherence: 0.9,
            ..Default::default()
        };

        let low_coherence = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            sbe_yield: 0.5,
            phase_coherence: 0.1,
            ..Default::default()
        };

        assert!(
            high_coherence.composite_score() > low_coherence.composite_score(),
            "High phase_coherence should improve composite score"
        );

        let score_diff = high_coherence.composite_score() - low_coherence.composite_score();
        assert!(
            (score_diff - 1.6).abs() < 0.1,
            "Score difference should be ~1.6 (0.8 * 2.0 weight), got {}",
            score_diff
        );
    }

    #[test]
    fn test_phase_coherence_negative_observation_keeps_morphism_alive() {

        let mut f = FitnessVector {
            epistemic_value: 0.6,
            quality: 0.6,
            sbe_yield: 0.7,
            phase_coherence: 0.5,
            trap_trigger_rate: 0.1,
            conceptual_loop_count: 0,
            ..Default::default()
        };

        assert!(f.is_alive(), "Initial morphism should be alive");

        (0..5).for_each(|_| {
            let obs = FitnessObservation {
                sbe_score: 0.5,
                curator_approved: false, // Not approved
                trap_alerts: 1,          // Some traps
                textbook_regression: false,
                conceptual_loop: true, // Would normally kill at 3
                epistemic_value_estimate: 0.4,
                exploration_novelty: 0.1,
                epistemic_cost: 0.2,
                phase_coherence: 0.1, // Low coherence (oscillating)
                ..Default::default()
            };
            f.update(&obs);
        });

        assert!(
            f.phase_coherence < 0.2,
            "Phase coherence should be low after oscillating observations"
        );
        assert!(
            f.conceptual_loop_count >= 3,
            "Conceptual loop count should be >= 3"
        );
        assert!(
            !f.is_alive(),
            "Morphism dies from conceptual_loop_count, not phase_coherence"
        );
    }

    #[test]
    fn test_phase_coherence_oscillation_without_loop() {
        let mut f = FitnessVector {
            epistemic_value: 0.6,
            quality: 0.6,
            sbe_yield: 0.7,
            phase_coherence: 0.5,
            trap_trigger_rate: 0.1,
            conceptual_loop_count: 0,
            ..Default::default()
        };

        for _ in 0..5 {
            let obs = FitnessObservation {
                sbe_score: 0.5,
                curator_approved: true,
                trap_alerts: 0,
                textbook_regression: false,
                conceptual_loop: false, // NOT a loop - just oscillation
                epistemic_value_estimate: 0.5,
                exploration_novelty: 0.1,
                epistemic_cost: 0.1,
                phase_coherence: 0.1, // Low coherence = oscillation
                ..Default::default()
            };
            f.update(&obs);
        }

        assert!(f.phase_coherence < 0.2, "Phase coherence should be low");
        assert_eq!(
            f.conceptual_loop_count, 0,
            "No conceptual loops were recorded"
        );
        assert!(
            f.is_alive(),
            "Morphism with low phase_coherence but no loops should SURVIVE"
        );
    }

    #[test]
    fn test_phase_coherence_pareto_comparison() {
        let high_phase = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            phase_coherence: 0.9,
            ..Default::default()
        };

        let low_phase = FitnessVector {
            epistemic_value: 0.5,
            quality: 0.5,
            phase_coherence: 0.1,
            ..Default::default()
        };

        assert!(
            high_phase.pareto_dominates(&low_phase),
            "Higher phase_coherence should Pareto-dominate"
        );
        assert!(
            !low_phase.pareto_dominates(&high_phase),
            "Lower phase_coherence should not dominate"
        );
    }

    #[test]
    fn test_phase_coherence_ema_convergence() {
        let mut f = FitnessVector::default();
        let alpha = 0.3;

        for _ in 0..20 {
            let obs = FitnessObservation {
                sbe_score: 0.8,
                curator_approved: true,
                trap_alerts: 0,
                textbook_regression: false,
                conceptual_loop: false,
                epistemic_value_estimate: 0.7,
                exploration_novelty: 0.2,
                epistemic_cost: 0.1,
                phase_coherence: 0.75, // Target value
                descendant_survival_rate: 0.0,
                domain_tag_diversity: 0.0,
                morphism_reuse_count: 0.0,
            };
            f.update(&obs);
        }

        assert!(
            (f.phase_coherence - 0.75).abs() < 0.05,
            "Phase coherence should converge to ~0.75, got {}",
            f.phase_coherence
        );
    }

    #[test]
    fn test_crowding_distance_empty_population() {
        let distances = crowding_distances(&[]);
        assert!(distances.is_empty());
    }

    #[test]
    fn test_crowding_distance_two_individuals() {
        let population = vec![
            FitnessVector {
                epistemic_value: 0.3,
                ..Default::default()
            },
            FitnessVector {
                epistemic_value: 0.7,
                ..Default::default()
            },
        ];
        let distances = crowding_distances(&population);
        assert_eq!(distances.len(), 2);
        assert!(distances[0].is_infinite(), "First should be infinity");
        assert!(distances[1].is_infinite(), "Second should be infinity");
    }

    #[test]
    fn test_crowding_distance_three_individuals() {
        let population = vec![
            FitnessVector {
                epistemic_value: 0.1,
                quality: 0.1,
                ..Default::default()
            },
            FitnessVector {
                epistemic_value: 0.5,
                quality: 0.5,
                ..Default::default()
            },
            FitnessVector {
                epistemic_value: 0.9,
                quality: 0.9,
                ..Default::default()
            },
        ];
        let distances = crowding_distances(&population);
        assert_eq!(distances.len(), 3);

        assert!(
            distances.iter().any(|d| d.is_infinite()),
            "Boundary individuals should have infinite distance"
        );

        let finite_count = distances.iter().filter(|d| d.is_finite()).count();
        assert!(
            finite_count <= 1,
            "At most 1 individual should have finite distance (the middle one)"
        );
    }

    #[test]
    fn test_crowding_distance_identical_individuals() {
        let population = vec![
            FitnessVector {
                epistemic_value: 0.5,
                ..Default::default()
            },
            FitnessVector {
                epistemic_value: 0.5,
                ..Default::default()
            },
            FitnessVector {
                epistemic_value: 0.5,
                ..Default::default()
            },
        ];
        let distances = crowding_distances(&population);
        assert_eq!(distances.len(), 3);
    }

    #[test]
    fn test_update_crowding_distances() {
        let mut population = vec![
            FitnessVector {
                epistemic_value: 0.2,
                ..Default::default()
            },
            FitnessVector {
                epistemic_value: 0.5,
                ..Default::default()
            },
            FitnessVector {
                epistemic_value: 0.8,
                ..Default::default()
            },
        ];

        for f in &population {
            assert_eq!(f.crowding_distance, 0.0);
        }

        update_crowding_distances(&mut population);

        assert!(
            population.iter().any(|f| f.crowding_distance > 0.0),
            "At least one should have non-zero crowding distance"
        );
    }

    #[test]
    fn test_morphism_productivity_wired() {
        let mut f = FitnessVector::default();
        assert_eq!(f.morphism_productivity, 0.0, "Default should be 0");

        let obs = FitnessObservation {
            sbe_score: 0.8,
            curator_approved: true,
            trap_alerts: 0,
            textbook_regression: false,
            conceptual_loop: false,
            epistemic_value_estimate: 0.7,
            exploration_novelty: 0.3,
            epistemic_cost: 0.1,
            phase_coherence: 0.8,
            morphism_reuse_count: 0.6, // Non-zero reuse count
            domain_tag_diversity: 0.0,
            descendant_survival_rate: 0.0,
        };

        f.update(&obs);

        assert!(
            f.morphism_productivity > 0.0,
            "morphism_productivity should be wired, got {}",
            f.morphism_productivity
        );
    }

    #[test]
    fn test_domain_novelty_wired() {
        let mut f = FitnessVector::default();
        assert_eq!(f.domain_novelty, 0.0, "Default should be 0");

        let obs = FitnessObservation {
            sbe_score: 0.8,
            curator_approved: true,
            trap_alerts: 0,
            textbook_regression: false,
            conceptual_loop: false,
            epistemic_value_estimate: 0.7,
            exploration_novelty: 0.3,
            epistemic_cost: 0.1,
            phase_coherence: 0.8,
            morphism_reuse_count: 0.0,
            domain_tag_diversity: 0.8, // High domain diversity
            descendant_survival_rate: 0.0,
        };

        f.update(&obs);

        assert!(
            f.domain_novelty > 0.0,
            "domain_novelty should be wired, got {}",
            f.domain_novelty
        );
    }

    #[test]
    fn test_genealogical_influence_wired() {
        let mut f = FitnessVector::default();
        assert_eq!(f.genealogical_influence, 0.0, "Default should be 0");

        let obs = FitnessObservation {
            sbe_score: 0.8,
            curator_approved: true,
            trap_alerts: 0,
            textbook_regression: false,
            conceptual_loop: false,
            epistemic_value_estimate: 0.7,
            exploration_novelty: 0.3,
            epistemic_cost: 0.1,
            phase_coherence: 0.8,
            morphism_reuse_count: 0.0,
            domain_tag_diversity: 0.0,
            descendant_survival_rate: 0.9, // High descendant survival
        };

        f.update(&obs);

        assert!(
            f.genealogical_influence > 0.0,
            "genealogical_influence should be wired, got {}",
            f.genealogical_influence
        );
    }

    #[test]
    fn test_all_three_dimensions_update_together() {
        let mut f = FitnessVector::default();

        let obs = FitnessObservation {
            sbe_score: 0.7,
            curator_approved: true,
            trap_alerts: 0,
            textbook_regression: false,
            conceptual_loop: false,
            epistemic_value_estimate: 0.6,
            exploration_novelty: 0.2,
            epistemic_cost: 0.15,
            phase_coherence: 0.7,
            morphism_reuse_count: 0.5,
            domain_tag_diversity: 0.6,
            descendant_survival_rate: 0.7,
        };

        f.update(&obs);

        assert!(
            f.morphism_productivity > 0.0,
            "morphism_productivity should update"
        );
        assert!(f.domain_novelty > 0.0, "domain_novelty should update");
        assert!(
            f.genealogical_influence > 0.0,
            "genealogical_influence should update"
        );

        let f_with_dims = f.clone();
        let f_without_dims = FitnessVector {
            morphism_productivity: 0.0,
            domain_novelty: 0.0,
            genealogical_influence: 0.0,
            ..f_with_dims.clone()
        };

        assert!(
            f_with_dims.composite_score() > f_without_dims.composite_score(),
            "Non-zero dimensions should improve composite score"
        );
    }
}
