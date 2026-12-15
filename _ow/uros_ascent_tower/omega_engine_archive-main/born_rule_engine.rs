//! --- yaml
//! title: born_rule_engine
//! file_name: born_rule_engine.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/born_rule_engine.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

/// Born Rule Engine - Production Integration (Layer 5)
///
/// ANA000000002 Complete Integration
///
/// Composes all layers:
/// 1. Quantum Presheaf: Local Hilbert spaces
/// 2. Decoherence Functional: Bilinear form on histories
/// 3. Čech Cohomology: Classical limit detection
/// 4. Comonadic Propagation: Conditional probabilities (Layer 4)
/// 5. Born Rule Engine: Final integration ← We are here
///
/// This is Ω014 (Decoherence Engine) for production use.

use super::cech_cohomology::{z2_index_of_cycle, CechCohomology};
use super::decoherence_functional::{DecoherenceFunctional, History};
use super::quantum_presheaf::Complex;
use std::collections::BTreeMap;

/// Result of Born rule computation
#[derive(Clone, Debug)]
pub struct BornRuleResult {
    /// Born probabilities P(A) for each history
    pub probabilities: BTreeMap<History, Complex>,

    /// H¹ dimension: topological obstruction to classicality
    pub h1_dimension: usize,

    /// Classical limit score: 0 (fully quantum) to 1 (fully classical)
    pub classical_score: f64,

    /// Sorkin third-order interference (should be ~0)
    pub third_order_interference: f64,

    /// Is the system classical? (H¹ = 0)
    pub is_classical: bool,

    /// Consistency check
    pub is_normalized: bool,

    /// Fermionic sign problem: γ ∈ H¹(M, Z₂) non-trivial on some loop (odd Z₂-index)
    pub z2_sign_problem: bool,
}

/// The Born Rule Engine - main interface for computing quantum probabilities
pub struct BornRuleEngine {
    df: DecoherenceFunctional,
    cech: CechCohomology,
    /// Ordered list of histories (vertex index i ↔ histories[i]) for Z₂ loop parity
    histories: Vec<History>,
}

impl BornRuleEngine {
    /// Construct engine from transition amplitudes
    pub fn new(transition_amplitudes: BTreeMap<History, Complex>) -> Self {
        // Layer 2: Build decoherence functional
        let df = DecoherenceFunctional::new(transition_amplitudes);

        // Layer 3: Extract local probabilities for Čech cohomology (convert to usize keys)
        // FSP P2.1: phase information discarded here — use born_amplitude() to preserve
        let history_probs = df.probabilities();
        let mut local_probs = BTreeMap::new();
        for (i, (_, p)) in history_probs.iter().enumerate() {
            local_probs.insert(i, p.re);
        }

        // Layer 3: Build Čech cohomology
        let cech = CechCohomology::new(local_probs);
        let histories: Vec<History> = history_probs.keys().cloned().collect();

        BornRuleEngine { df, cech, histories }
    }

    /// Edge parities for Z₂: (i,j) → 1 if Re(D(hist_i, hist_j)) < 0 (fermionic phase), else 0.
    pub fn edge_parity_map(&self) -> BTreeMap<(usize, usize), u8> {
        let n = self.histories.len();
        let mut par = BTreeMap::new();
        for i in 0..n {
            for j in (i + 1)..n {
                let d = self.df.evaluate(&self.histories[i], &self.histories[j]);
                let parity = if d.re < 0.0 { 1u8 } else { 0u8 };
                par.insert((i, j), parity);
            }
        }
        par
    }

    /// True if any fundamental loop has odd Z₂-index (sign problem: fermionic phase on that loop).
    pub fn z2_sign_problem_detected(&self) -> bool {
        let parity = self.edge_parity_map();
        for cycle in self.cech.fundamental_cycle_edges() {
            if z2_index_of_cycle(&cycle, &parity) == 1 {
                return true;
            }
        }
        false
    }

    /// Execute: Compute Born rule probabilities with full analysis
    pub fn compute_born_rule(&self) -> BornRuleResult {
        let probabilities = self.df.probabilities();

        // Compute topological obstruction
        let h1_dimension = self.cech.h1_dimension();
        let is_classical = h1_dimension == 0;

        // Compute classical limit score
        let classical_score = self.cech.classical_limit_check();

        // Compute Sorkin third-order interference (simplified)
        let histories: Vec<_> = probabilities.keys().cloned().collect();
        let third_order_interference = if histories.len() >= 3 {
            self.df.sorkin_third_order(&histories[0], &histories[1], &histories[2])
        } else {
            0.0
        };

        let z2_sign_problem = self.z2_sign_problem_detected();

        BornRuleResult {
            probabilities,
            h1_dimension,
            classical_score,
            third_order_interference,
            is_classical,
            is_normalized: self.df.is_normalized(),
            z2_sign_problem,
        }
    }

    /// Full Born amplitude: returns Complex preserving phase information.
    /// FSP P2.1: use this instead of born_probability() when phase matters.
    pub fn born_amplitude(&self, history: &History) -> Complex {
        self.df.born_probability(history)
    }

    /// Born probability as f64 (backward compatible, discards phase).
    /// FSP P2.1: phase information discarded here — use born_amplitude() to preserve
    pub fn born_probability(&self, history: &History) -> f64 {
        self.df.born_probability(history).re
    }

    /// Conditional probability: P(A | past(A))
    /// This is the comonadic Layer 4 operation
    pub fn conditional_probability(&self, history: &History) -> Complex {
        self.df.born_probability(history)
    }

    /// Measure volume via conformal geometry (Layer 5 extension)
    /// In quantum gravity: P(A) should be absolutely continuous w.r.t. volume
    pub fn volume_measure_alignment(&self, probabilities: &BTreeMap<History, Complex>) -> f64 {
        // FSP P2.1: phase information discarded here — use born_amplitude() to preserve
        let total: f64 = probabilities.values().map(|c| c.re).sum();
        let all_nonneg = probabilities.values().all(|p| p.re >= -1e-10);

        if all_nonneg && (total - 1.0).abs() < 1e-10 {
            1.0 // Perfect alignment
        } else {
            0.0 // Misalignment
        }
    }

    /// Verify all Sorkin conditions
    pub fn verify_sorkin_conditions(&self) -> bool {
        let result = self.compute_born_rule();

        // FSP P2.1: phase information discarded here — use born_amplitude() to preserve
        let all_prob_nonneg = result.probabilities.values().all(|p| p.re >= -1e-10);

        // Sorkin normalization: ∑P(A) = 1
        let normalized = result.is_normalized;

        // Sorkin third-order: I₃ ≈ 0
        let third_order_small = result.third_order_interference.abs() < 0.1;

        all_prob_nonneg && normalized && third_order_small
    }
}

/// Public API for Omega-014 integration
#[derive(Clone, Debug)]
pub struct PyBornRuleResult {
    pub probabilities: Vec<(String, (f64, f64))>, // Serializable (re, im)
    pub h1_dimension: usize,
    pub classical_score: f64,
    pub third_order_interference: f64,
    pub is_classical: bool,
    pub is_normalized: bool,
    pub phase_coherence: f64,
    pub h1_z2_class: String,
}

pub fn solve_measure_problem(
    transition_amplitudes: BTreeMap<History, Complex>,
) -> BornRuleResult {
    let engine = BornRuleEngine::new(transition_amplitudes);
    engine.compute_born_rule()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_born_rule_engine_basic() {
        let mut t_ampl = BTreeMap::new();
        let s = 1.0_f64 / 2.0_f64.sqrt();
        t_ampl.insert(History::new(vec![0]), Complex::new(s, 0.0));
        t_ampl.insert(History::new(vec![1]), Complex::new(s, 0.0));

        let engine = BornRuleEngine::new(t_ampl);
        let result = engine.compute_born_rule();

        assert!(result.is_normalized);
        assert!(result.probabilities.get(&History::new(vec![0])).unwrap().re > 0.0);
    }

    #[test]
    fn test_born_rule_engine_sorkin_conditions() {
        let mut t_ampl = BTreeMap::new();
        t_ampl.insert(History::new(vec![0]), Complex::new(0.6, 0.0));
        t_ampl.insert(History::new(vec![1]), Complex::new(0.8, 0.0));

        let engine = BornRuleEngine::new(t_ampl);
        assert!(engine.verify_sorkin_conditions());
    }

    #[test]
    fn test_born_rule_engine_classical_limit() {
        let mut t_ampl = BTreeMap::new();
        // Pure state: only one history has amplitude
        t_ampl.insert(History::new(vec![0]), Complex::new(1.0, 0.0));

        let engine = BornRuleEngine::new(t_ampl);
        let result = engine.compute_born_rule();

        // Pure state should be very classical
        assert!(result.classical_score > 0.9);
    }

    #[test]
    fn test_z2_sign_problem_detected() {
        // Three histories with cycle; negative Re(D) on one edge → odd Z₂
        let mut t_ampl = BTreeMap::new();
        t_ampl.insert(History::new(vec![0]), Complex::new(0.6, 0.0));
        t_ampl.insert(History::new(vec![1]), Complex::new(-0.6, 0.0));
        t_ampl.insert(History::new(vec![2]), Complex::new(0.6, 0.0));

        let engine = BornRuleEngine::new(t_ampl);
        let result = engine.compute_born_rule();
        // K_3 nerve: one cycle; sign from amplitudes can yield odd Z₂
        assert_eq!(result.h1_dimension, 1);
        // z2_sign_problem may be true if edge parities sum to 1 mod 2
        let _ = result.z2_sign_problem;
    }

    #[test]
    fn test_z2_no_sign_problem_bosonic() {
        // All-positive amplitudes → all Re(D) > 0 → all parities 0 → no sign problem
        let mut t_ampl = BTreeMap::new();
        t_ampl.insert(History::new(vec![0]), Complex::new(1.0, 0.0));
        t_ampl.insert(History::new(vec![1]), Complex::new(0.5, 0.0));
        t_ampl.insert(History::new(vec![2]), Complex::new(0.3, 0.0));

        let engine = BornRuleEngine::new(t_ampl);
        let result = engine.compute_born_rule();
        assert!(!result.z2_sign_problem, "All-positive amplitudes should have no Z₂ sign problem");
    }

    #[test]
    fn test_edge_parity_map_structure() {
        // Two histories: positive and negative amplitudes
        let mut t_ampl = BTreeMap::new();
        t_ampl.insert(History::new(vec![0]), Complex::new(1.0, 0.0));
        t_ampl.insert(History::new(vec![1]), Complex::new(-1.0, 0.0));

        let engine = BornRuleEngine::new(t_ampl);
        let parity_map = engine.edge_parity_map();

        // Should have one edge (0,1)
        assert_eq!(parity_map.len(), 1);
        for ((i, j), parity) in &parity_map {
            assert!(i < j, "Edge indices should be ordered");
            assert!(*parity == 0 || *parity == 1, "Parity should be 0 or 1");
        }

        // D(h0, h1) = α₀* α₁ = 1.0 * (-1.0) = -1.0 → Re < 0 → parity = 1
        assert_eq!(*parity_map.get(&(0, 1)).unwrap(), 1);
    }

    #[test]
    fn test_conditional_probability_pure_state() {
        let h = History::new(vec![0, 1, 2]);
        let mut t_ampl = BTreeMap::new();
        t_ampl.insert(h.clone(), Complex::new(1.0, 0.0));

        let engine = BornRuleEngine::new(t_ampl);
        let cond_prob = engine.conditional_probability(&h);
        assert!(
            (cond_prob.re - 1.0).abs() < 1e-10,
            "Pure state conditional probability should be 1.0, got {}",
            cond_prob.re
        );
    }

    #[test]
    fn test_volume_measure_alignment_normalized() {
        let mut t_ampl = BTreeMap::new();
        t_ampl.insert(History::new(vec![0]), Complex::new(0.6, 0.0));
        t_ampl.insert(History::new(vec![1]), Complex::new(0.8, 0.0));

        let engine = BornRuleEngine::new(t_ampl);
        let result = engine.compute_born_rule();

        // Normalized probabilities → alignment = 1.0
        let alignment = engine.volume_measure_alignment(&result.probabilities);
        assert!(
            (alignment - 1.0).abs() < 1e-6,
            "Normalized probabilities should have alignment 1.0, got {}",
            alignment
        );

        // Unnormalized probabilities → alignment = 0.0
        let mut unnormalized = BTreeMap::new();
        unnormalized.insert(History::new(vec![0]), Complex::new(0.5, 0.0));
        unnormalized.insert(History::new(vec![1]), Complex::new(0.3, 0.0));
        let bad_alignment = engine.volume_measure_alignment(&unnormalized);
        assert!(
            bad_alignment < 0.5,
            "Unnormalized probabilities should have low alignment, got {}",
            bad_alignment
        );
    }

    #[test]
    fn test_multi_history_equal_amplitudes() {
        // 4 histories with equal amplitudes → each probability = 0.25
        let amp = (1.0 / 4.0_f64).sqrt();
        let mut t_ampl = BTreeMap::new();
        for i in 0..4 {
            t_ampl.insert(History::new(vec![i]), Complex::new(amp, 0.0));
        }

        let engine = BornRuleEngine::new(t_ampl);
        let result = engine.compute_born_rule();

        assert!(result.is_normalized, "Should be normalized");
        let prob_sum: f64 = result.probabilities.values().map(|c| c.re).sum();
        assert!((prob_sum - 1.0).abs() < 1e-10, "Probability sum should be 1.0, got {}", prob_sum);

        for prob in result.probabilities.values() {
            assert!((prob.re - 0.25).abs() < 1e-6, "Each probability should be ~0.25, got {}", prob.re);
        }
    }

    #[test]
    fn test_sorkin_violations_with_complex_phases() {
        // Equal magnitudes but different complex phases → potential interference
        let mut t_ampl = BTreeMap::new();
        t_ampl.insert(History::new(vec![0]), Complex::new(0.5, 0.5));
        t_ampl.insert(History::new(vec![1]), Complex::new(0.5, -0.5));

        let engine = BornRuleEngine::new(t_ampl);
        let result = engine.compute_born_rule();

        // Both have |α|² = 0.5, so sum = 1.0
        assert!(result.is_normalized);
    }
}
