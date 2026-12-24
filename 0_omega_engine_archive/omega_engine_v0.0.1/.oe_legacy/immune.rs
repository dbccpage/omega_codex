
use crate::omega_engine::omega_engine_sieve::TrapDetector;
use aho_corasick::AhoCorasick;
use serde::{Deserialize, Serialize};
use std::collections::HashSet; // Upgraded for O(1) binding checks

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AntiMorphism {
    pub id: String,
    pub derived_from: String,
    pub trap_signature: Vec<TrapDetector>,
    pub attractor_label: String,

    pub forbidden_patterns: HashSet<String>,

    #[serde(skip)]
    pub compiled_automaton: Option<AhoCorasick>,

    pub mandatory_reframes: HashSet<String>,
    pub escape_strategy: EscapeStrategy,

    #[serde(default)]
    pub attractor_clusters: Vec<Vec<f64>>, // Known failure basins in embedding space

    #[serde(default)]
    pub projection_matrix: Option<Vec<Vec<f64>>>,

    pub immune_strength: f64,
    pub activation_count: u64,
    pub last_activated_timestamp: f64, // Enables thermodynamic decay
    pub decay_rate: f64,               // lambda in N(t) = N_0 * e^(-lambda*t)
}

impl AntiMorphism {
    pub fn new(
        id: String,
        derived_from: String,
        traps: Vec<TrapDetector>,
        label: String,
        strategy: EscapeStrategy,
        current_time: f64,
    ) -> Self {
        Self {
            id,
            derived_from,
            trap_signature: traps,
            attractor_label: label,
            forbidden_patterns: HashSet::new(),
            compiled_automaton: None,
            mandatory_reframes: HashSet::new(),
            escape_strategy: strategy,
            attractor_clusters: Vec::new(),
            projection_matrix: None,
            immune_strength: 0.1, // Starts weak
            activation_count: 0,
            last_activated_timestamp: current_time,
            decay_rate: 0.05, // Customizable physical half-life
        }
    }

    pub fn from_adjunction_falsification(
        id: String,
        derived_from: String,
        label: String,
        failure_manifold: Vec<f64>,
        projection_matrix: Option<Vec<Vec<f64>>>,
        current_time: f64,
    ) -> Self {
        let mut antibody = Self::new(
            id,
            derived_from,
            vec![], // Geometric failure bypasses text traps
            label,
            EscapeStrategy::OrthonormalRotation {
                orthogonal_vector: failure_manifold.clone(),
            },
            current_time,
        );
        antibody.attractor_clusters.push(failure_manifold);
        antibody.projection_matrix = projection_matrix;
        antibody.immune_strength = 0.5; // Starts near the critical threshold
        antibody.activation_count = 1;
        antibody
    }

    pub fn boost(&mut self, severity: f64, current_time: f64) {
        self.apply_thermodynamic_decay(current_time);

        let k = 5.0; // Steepness of the logistic curve
        let midpoint = 0.5;
        let new_strength = self.immune_strength + severity;

        self.immune_strength = 1.0 / (1.0 + (-k * (new_strength - midpoint)).exp());

        self.activation_count += 1;
        self.last_activated_timestamp = current_time;
    }

    pub fn apply_thermodynamic_decay(&mut self, current_time: f64) {
        let dt = current_time - self.last_activated_timestamp;
        if dt > 0.0 && self.activation_count > 0 {
            let dynamic_decay_rate = self.decay_rate / (1.0 + (self.activation_count as f64).ln());
            self.immune_strength *= (-dynamic_decay_rate * dt).exp();
        }
    }

    #[allow(dead_code)]
    pub fn polyreactive_affinity(&self, antigen_embedding: &[f64]) -> f64 {
        let projected_antigen = if let Some(proj) = &self.projection_matrix {
            apply_projection(proj, antigen_embedding)
        } else {
            antigen_embedding.to_vec()
        };

        self.attractor_clusters
            .iter()
            .map(|cluster| {
                let projected_cluster = if let Some(proj) = &self.projection_matrix {
                    apply_projection(proj, cluster)
                } else {
                    cluster.to_vec()
                };
                cosine_similarity(&projected_cluster, &projected_antigen)
            })
            .fold(0.0, f64::max) // Return the maximum affinity (closest cluster)
    }

    pub fn forbid(&mut self, pattern: &str) {
        if self.forbidden_patterns.insert(pattern.to_string()) {
            let patterns: Vec<&String> = self.forbidden_patterns.iter().collect();
            self.compiled_automaton = AhoCorasick::new(&patterns).ok();
        }
    }

    #[allow(dead_code)]
    pub fn triggers_steric_hindrance(&self, prompt_text: &str) -> bool {
        if let Some(automaton) = &self.compiled_automaton {
            automaton.is_match(prompt_text)
        } else {
            false
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum EscapeStrategy {
    ReframeDomain,
    ConstraintInjection,
    FormalismShift,
    AntiTextbookMode,
    DimensionalGrounding,
    Silence,
    OrthonormalRotation { orthogonal_vector: Vec<f64> },
}

fn cosine_similarity(a: &[f64], b: &[f64]) -> f64 {
    let dot: f64 = a.iter().zip(b).map(|(x, y)| x * y).sum();
    let norm_a: f64 = a.iter().map(|x| x * x).sum::<f64>().sqrt();
    let norm_b: f64 = b.iter().map(|x| x * x).sum::<f64>().sqrt();
    if norm_a == 0.0 || norm_b == 0.0 {
        0.0
    } else {
        dot / (norm_a * norm_b)
    }
}

fn apply_projection(matrix: &[Vec<f64>], vector: &[f64]) -> Vec<f64> {
    matrix
        .iter()
        .map(|row| row.iter().zip(vector).map(|(m, v)| m * v).sum())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_boost_logistic_kinetics() {
        let mut am = AntiMorphism::new(
            "test-1".into(),
            "parent".into(),
            vec![TrapDetector::ConceptualAttractorLoop],
            "test-attractor".into(),
            EscapeStrategy::ReframeDomain,
            1.0, // created at t=1.0
        );
        assert!(
            am.immune_strength < 0.2,
            "starts weak: {}",
            am.immune_strength
        );
        am.boost(0.8, 2.0); // boost at t=2.0
        assert!(
            am.immune_strength > 0.3,
            "grew after boost: {}",
            am.immune_strength
        );
        let s1 = am.immune_strength;
        am.boost(0.8, 3.0); // boost again at t=3.0
        assert!(
            am.immune_strength > s1,
            "still growing: {} > {}",
            am.immune_strength,
            s1
        );
        assert!(
            am.immune_strength <= 1.0,
            "bounded by logistic: {}",
            am.immune_strength
        );
    }

    #[test]
    fn test_thermodynamic_decay() {
        let mut am = AntiMorphism::new(
            "test-2".into(),
            "parent".into(),
            vec![],
            "decay-test".into(),
            EscapeStrategy::ReframeDomain,
            0.0,
        );
        am.immune_strength = 0.8;
        am.activation_count = 1;
        am.apply_thermodynamic_decay(100.0); // large time gap
        assert!(am.immune_strength < 0.8, "decayed: {}", am.immune_strength);
        assert!(am.immune_strength > 0.0, "not zero: {}", am.immune_strength);
    }

    #[test]
    fn test_polyreactive_affinity() {
        let mut am = AntiMorphism::new(
            "test-3".into(),
            "parent".into(),
            vec![],
            "affinity-test".into(),
            EscapeStrategy::ReframeDomain,
            0.0,
        );
        am.attractor_clusters.push(vec![1.0, 0.0, 0.0]);

        let affinity = am.polyreactive_affinity(&[1.0, 0.0, 0.0]);
        assert!(
            affinity > 0.99,
            "Same vector should have ~1.0 affinity, got {}",
            affinity
        );

        let affinity = am.polyreactive_affinity(&[0.0, 1.0, 0.0]);
        assert!(
            affinity.abs() < 0.01,
            "Orthogonal should have ~0.0 affinity, got {}",
            affinity
        );
    }

    #[test]
    fn test_steric_hindrance() {
        let mut am = AntiMorphism::new(
            "test-4".into(),
            "parent".into(),
            vec![],
            "steric-test".into(),
            EscapeStrategy::ReframeDomain,
            0.0,
        );
        am.forbid("forbidden phrase");
        assert!(am.triggers_steric_hindrance("this contains a forbidden phrase here"));
        assert!(!am.triggers_steric_hindrance("this is clean text"));
    }

    #[test]
    fn test_from_adjunction_falsification() {
        let am = AntiMorphism::from_adjunction_falsification(
            "adj-1".into(),
            "parent".into(),
            "failure-label".into(),
            vec![1.0, 2.0, 3.0],
            None,
            1.0,
        );
        assert_eq!(am.immune_strength, 0.5);
        assert_eq!(am.activation_count, 1);
        assert_eq!(am.attractor_clusters.len(), 1);
    }

    #[test]
    fn test_decay_rate_scales_with_activation() {
        let mut am_low = AntiMorphism::new(
            "test-low".into(),
            "parent".into(),
            vec![],
            "low-activation".into(),
            EscapeStrategy::ReframeDomain,
            0.0,
        );
        am_low.immune_strength = 0.8;
        am_low.activation_count = 1;

        let mut am_high = AntiMorphism::new(
            "test-high".into(),
            "parent".into(),
            vec![],
            "high-activation".into(),
            EscapeStrategy::ReframeDomain,
            0.0,
        );
        am_high.immune_strength = 0.8;
        am_high.activation_count = 100; // Many activations

        am_low.apply_thermodynamic_decay(50.0);
        am_high.apply_thermodynamic_decay(50.0);

        assert!(
            am_high.immune_strength > am_low.immune_strength,
            "High activation ({}) should decay slower than low ({})",
            am_high.immune_strength,
            am_low.immune_strength
        );
    }

    #[test]
    fn test_cosine_similarity_helper() {
        let sim = cosine_similarity(&[1.0, 0.0], &[2.0, 0.0]);
        assert!((sim - 1.0).abs() < 1e-10);

        let sim = cosine_similarity(&[1.0, 0.0], &[0.0, 1.0]);
        assert!(sim.abs() < 1e-10);

        let sim = cosine_similarity(&[1.0, 0.0], &[-1.0, 0.0]);
        assert!((sim + 1.0).abs() < 1e-10);

        let sim = cosine_similarity(&[0.0, 0.0], &[1.0, 0.0]);
        assert_eq!(sim, 0.0);
    }
}
