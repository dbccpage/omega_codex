// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__immune.rs bytes=14846 sha256=a2b0525263277a3f6b7f1cd4d5237aa5752e3261aaefdb0f32d3a2da6e4b4574
//! --- yaml
//! title: immune
//! file_name: immune.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l108/immune.rs
//! status: Coal
//! invariance_level: Tier 9 (Biological Physics)
//! logic_system: Subobject Classifier (Omega) with Continuous Attractor Dynamics
//! substrate: Rust
//! lambda: L108
//! tower_address: ascent.lambdas.l108.immune
//! content_hash: dd9b678e87103e1b3aa4d758dd0e5820ed4283926a60fbf5e1cc084b0e59b18a
//! version: 1
//! ---
//! # Epistemic Immune System
//!
//! "A negative constraint morphism: (Problem, History_of_Failure) -> Forbidden_Reasoning_Region"
//!
//! This module implements the system's ability to learn from failure.
//! Instead of relying on brittle syntactical string matching, it utilizes
//! polyreactivity (semantic embedding distances), thermodynamic decay (half-lives),
//! and logistic binding kinetics to prevent anaphylactic shock and auto-immunity.

use crate::omega_engine::omega_engine_sieve::TrapDetector;
use aho_corasick::AhoCorasick;
use serde::{Deserialize, Serialize};
use std::collections::HashSet; // Upgraded for O(1) binding checks

/// An "Anti-Morphism" – a crystallized memory of a failure pattern.
///
/// Operates as an artificial antibody in continuous space. It decays over time
/// to prevent system paralysis and uses embedding distance to catch "semantic drift"
/// in LLM hallucination paths.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AntiMorphism {
    /// Unique ID of this antibody
    pub id: String,
    /// The parent morphism that generated this failure (the pathogen)
    pub derived_from: String,
    /// The trap signature that triggered this antibody
    pub trap_signature: Vec<TrapDetector>,
    /// Label for the attractor basin (e.g. "canonical_qft_loop")
    pub attractor_label: String,

    // The Payload (O(1) Steric Hindrance)
    pub forbidden_patterns: HashSet<String>,

    // True O(N) trie search
    #[serde(skip)]
    pub compiled_automaton: Option<AhoCorasick>,

    pub mandatory_reframes: HashSet<String>,
    pub escape_strategy: EscapeStrategy,

    // Polyreactivity (Epitope Drift Defense)
    #[serde(default)]
    pub attractor_clusters: Vec<Vec<f64>>, // Known failure basins in embedding space

    // Phase-shifted embedding filtering
    #[serde(default)]
    pub projection_matrix: Option<Vec<Vec<f64>>>,

    // Kinetic & Thermodynamic Parameters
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

    /// Adjunction Falsification Integration
    /// Automatically derives an AntiMorphism payload directly from the geometric failure
    /// of an adjunction triangle identity, bypassing string-matching regex.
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

    /// Logistic Affinity Maturation
    /// Replaces brittle linear addition with sigmoidal kinetics to prevent instant
    /// saturation and auto-immunity.
    pub fn boost(&mut self, severity: f64, current_time: f64) {
        // 1. Apply decay since the last activation
        self.apply_thermodynamic_decay(current_time);

        // 2. Logistic growth function (Michaelis-Menten style B-cell expansion)
        let k = 5.0; // Steepness of the logistic curve
        let midpoint = 0.5;
        let new_strength = self.immune_strength + severity;

        self.immune_strength = 1.0 / (1.0 + (-k * (new_strength - midpoint)).exp());

        // 3. Update kinetic trackers
        self.activation_count += 1;
        self.last_activated_timestamp = current_time;
    }

    /// Thermodynamic Decay
    /// Dynamically parameterized to scale inversely with activation_count.
    /// Highly recurrent pathogens mutate the antibody to decay slower.
    pub fn apply_thermodynamic_decay(&mut self, current_time: f64) {
        let dt = current_time - self.last_activated_timestamp;
        if dt > 0.0 && self.activation_count > 0 {
            // T_{1/2} = f(freq): Logarithmic scaling dampens decay for frequent activations
            let dynamic_decay_rate = self.decay_rate / (1.0 + (self.activation_count as f64).ln());
            // N(t) = N_0 * e^(-lambda*t)
            self.immune_strength *= (-dynamic_decay_rate * dt).exp();
        }
    }

    /// Polyreactivity: Semantic Drift Defense
    /// Uses a projection matrix (if available) to phase-shift the embeddings and strip
    /// orthogonal "junk" variance, resolving the Epitope Masking vulnerability.
    // TODO: wire into selection logic in forge.rs (violates_anti_morphism_constraints)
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

    /// True O(N) Steric Hindrance
    /// Inserts pattern and recompiles the Aho-Corasick automaton,
    /// decoupling search time from the number of stored patterns.
    pub fn forbid(&mut self, pattern: &str) {
        if self.forbidden_patterns.insert(pattern.to_string()) {
            // Rebuild the trie when the payload mutates
            let patterns: Vec<&String> = self.forbidden_patterns.iter().collect();
            self.compiled_automaton = AhoCorasick::new(&patterns).ok();
        }
    }

    /// Checks if a generated prompt contains forbidden text in O(N) time.
    /// Solves the Cytokine Storm vulnerability (Denial-of-Service via linear iteration).
    // TODO: wire into selection logic in forge.rs (violates_anti_morphism_constraints)
    #[allow(dead_code)]
    pub fn triggers_steric_hindrance(&self, prompt_text: &str) -> bool {
        if let Some(automaton) = &self.compiled_automaton {
            automaton.is_match(prompt_text)
        } else {
            false
        }
    }
}

/// Strategies to escape conceptual attractor basins.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum EscapeStrategy {
    ReframeDomain,
    ConstraintInjection,
    FormalismShift,
    AntiTextbookMode,
    DimensionalGrounding,
    Silence,
    // Actively computes and stores the orthogonal escape vector space
    OrthonormalRotation { orthogonal_vector: Vec<f64> },
}

/// Helper: Continuous space geometric matching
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

/// Helper: Matrix-vector multiplication to project embeddings onto desired manifold
fn apply_projection(matrix: &[Vec<f64>], vector: &[f64]) -> Vec<f64> {
    matrix
        .iter()
        .map(|row| row.iter().zip(vector).map(|(m, v)| m * v).sum())
        .collect()
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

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

        // Same direction -> high affinity
        let affinity = am.polyreactive_affinity(&[1.0, 0.0, 0.0]);
        assert!(
            affinity > 0.99,
            "Same vector should have ~1.0 affinity, got {}",
            affinity
        );

        // Orthogonal -> low affinity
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
        // Highly recurrent pathogens should decay slower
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

        // Apply same time gap
        am_low.apply_thermodynamic_decay(50.0);
        am_high.apply_thermodynamic_decay(50.0);

        // High activation count should decay slower
        assert!(
            am_high.immune_strength > am_low.immune_strength,
            "High activation ({}) should decay slower than low ({})",
            am_high.immune_strength,
            am_low.immune_strength
        );
    }

    #[test]
    fn test_cosine_similarity_helper() {
        // Parallel vectors
        let sim = cosine_similarity(&[1.0, 0.0], &[2.0, 0.0]);
        assert!((sim - 1.0).abs() < 1e-10);

        // Orthogonal vectors
        let sim = cosine_similarity(&[1.0, 0.0], &[0.0, 1.0]);
        assert!(sim.abs() < 1e-10);

        // Anti-parallel vectors
        let sim = cosine_similarity(&[1.0, 0.0], &[-1.0, 0.0]);
        assert!((sim + 1.0).abs() < 1e-10);

        // Zero vector handling
        let sim = cosine_similarity(&[0.0, 0.0], &[1.0, 0.0]);
        assert_eq!(sim, 0.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l108__immune.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__immune.rs bytes=10724 sha256=cada28a07e6935cee1498dd6f12f6bd2f7730bc542f5d981379c7db83eab07bc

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__immune.rs
// --- begin source: omega_engine_v0/immune.rs bytes=3375 sha256=a48a9b29a9622123c7f0ea4e2d6fce756a0191c6240bf9a64349d5582e9706b4
//! --- yaml
//! title: immune
//! file_name: immune.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/immune.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Epistemic Immune System
//!
//! "A negative constraint morphism: (Problem, History_of_Failure) → Forbidden_Reasoning_Region"
//!
//! This module implements the system's ability to learn from failure.
//! Instead of just evolving *better* prompts, we evolve *anti-prompts* 
//! that explicitly forbid known attractor basins (traps).

use serde::{Deserialize, Serialize};
use super::sieve::TrapDetector;

/// An "Anti-Morphism" – a crystallized memory of a failure pattern.
///
/// It acts as a negative constraint on future generations.
/// If a lineage repeatedly falls into "The Textbook Loop", an AntiMorphism
/// is born that says: "FORBIDDEN: Standard Textbook Derivations".
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AntiMorphism {
    /// Unique ID of this antibody
    pub id: String,
    /// The parent morphism that generated this failure (the pathogen)
    pub derived_from: String,
    /// The trap signature that triggered this antibody
    pub trap_signature: Vec<TrapDetector>,
    /// Label for the attractor basin (e.g. "canonical_qft_loop")
    pub attractor_label: String,
    
    // The actual immune payload (Constraints)
    pub forbidden_patterns: Vec<String>,
    pub mandatory_reframes: Vec<String>,
    pub escape_strategy: EscapeStrategy,
    
    /// Strength grows with repeated failures (0.0 - 1.0)
    pub immune_strength: f64,
}

impl AntiMorphism {
    pub fn new(
        id: String,
        derived_from: String,
        traps: Vec<TrapDetector>,
        label: String,
        strategy: EscapeStrategy,
    ) -> Self {
        Self {
            id,
            derived_from,
            trap_signature: traps,
            attractor_label: label,
            forbidden_patterns: Vec::new(),
            mandatory_reframes: Vec::new(),
            escape_strategy: strategy,
            immune_strength: 0.1, // Starts weak
        }
    }

    /// Strengthen the antibody based on confirmation of the trap.
    pub fn boost(&mut self, severity: f64) {
        self.immune_strength = (self.immune_strength + severity).min(1.0);
    }
    
    /// Add a specific forbidden pattern (e.g. "Do not use commutators")
    pub fn forbid(&mut self, pattern: &str) {
        if !self.forbidden_patterns.contains(&pattern.to_string()) {
            self.forbidden_patterns.push(pattern.to_string());
        }
    }
}

/// Strategies to escape conceptual attractor basins.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum EscapeStrategy {
    /// Shift the domain definition (e.g. QFT -> Effective Field Theory)
    ReframeDomain,
    /// Force explicit testable invariants (break soft reasoning)
    ConstraintInjection,
    /// Switch mathematical formalism (Symbolic -> Geometric)
    FormalismShift,
    /// Explicitly forbid canonical derivations ("Anti-Textbook Mode")
    AntiTextbookMode,
    /// Force physical scale anchoring (units, orders of magnitude)
    DimensionalGrounding,
    /// Randomized orthogonal basis (break the loop)
    OrthonormalRotation,
}
// --- end source: omega_engine_v0/immune.rs
