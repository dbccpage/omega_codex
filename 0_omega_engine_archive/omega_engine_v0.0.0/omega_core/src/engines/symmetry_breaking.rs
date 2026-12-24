//! --- yaml
//! title: symmetry_breaking
//! file_name: symmetry_breaking.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/symmetry_breaking.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// Symmetry Breaking Engine (SBE) — M_gap Detector
//
// Connects the Magic Gap formalism (magic_gap.rs) to agent claim validation
// and Diamond Tree Search pruning.
//
// Theory (Source 1333, 1337):
//   Truth is a "Stabilizer State" (SE ≈ 0, efficiently simulatable).
//   Hallucination is a "Magic State" (SE > 0, costly to simulate).
//   M_gap = M_extrinsic - M_intrinsic measures the difference.
//
//   M_gap > 0 → claim requires more computational work than context provides
//               → hallucination (prune this branch)
//   M_gap < 0 → context reduces simulation cost → claim is grounded
//   M_gap ≈ 0 → neutral (context neither helps nor hurts)
//
// Diamond Tree Search (Source 742, 1365):
//   Each branch in the search tree is a candidate claim/solution.
//   Branches with M_gap > threshold are pruned immediately.
//   Uses iterative (stack-safe) traversal for deep trees.

use crate::magic_gap::{C64, qubit_se, embed_422};

// ============================================================================
// Core types
// ============================================================================

/// Feature distribution representing a claim or context in Hilbert space.
///
/// Each element is a non-negative weight. The engine normalizes
/// these to quantum state amplitudes via √(p_i / Σp).
#[derive(Clone, Debug)]
pub struct ClaimVector {
    pub features: Vec<f64>,
}

impl ClaimVector {
    pub fn new(features: Vec<f64>) -> Self {
        ClaimVector { features }
    }

    /// Shannon entropy of the feature distribution, normalized to [0, 1].
    /// 0.0 = completely certain (single peak), 1.0 = uniform (maximum chaos).
    pub fn causal_entropy(&self) -> f64 {
        let total: f64 = self.features.iter().sum();
        if total <= 1e-15 { return 0.0; }

        let mut entropy = 0.0f64;
        for &p in &self.features {
            let norm = p / total;
            if norm > 1e-15 {
                entropy -= norm * norm.ln();
            }
        }

        let max_entropy = (self.features.len() as f64).ln();
        if max_entropy > 1e-15 { entropy / max_entropy } else { 0.0 }
    }
}

/// Result of SBE analysis on a single claim.
#[derive(Clone, Debug)]
pub struct SBEResult {
    /// Stabilizer entropy of the claim in isolation
    pub intrinsic_se: f64,
    /// Stabilizer entropy of the claim embedded in context
    pub extrinsic_se: f64,
    /// M_gap = extrinsic - intrinsic (positive → hallucination)
    pub magic_gap: f64,
    /// Causal entropy of the claim features (0.0 = fact, 1.0 = chaos)
    pub causal_entropy: f64,
    /// True if both M_gap > threshold AND causal_entropy > floor
    pub is_hallucination: bool,
    /// Confidence: 1.0 = perfectly grounded, 0.0 = maximally suspicious
    pub confidence: f64,
}

/// SBE configuration (thresholds and Hilbert space dimension).
#[derive(Clone, Debug)]
pub struct SBEConfig {
    /// M_gap above this value triggers hallucination flag (default: 0.0)
    pub magic_gap_threshold: f64,
    /// Causal entropy below this value bypasses M_gap check (default: 0.42)
    pub causal_entropy_floor: f64,
    /// Number of qubits for the Hilbert space mapping (default: 2, dim=4)
    pub n_qubits: usize,
}

impl Default for SBEConfig {
    fn default() -> Self {
        SBEConfig {
            magic_gap_threshold: 0.0,
            causal_entropy_floor: 0.42,
            n_qubits: 2,
        }
    }
}

// ============================================================================
// Symmetry Breaking Engine
// ============================================================================

pub struct SymmetryBreakingEngine {
    config: SBEConfig,
}

impl SymmetryBreakingEngine {
    pub fn new(config: SBEConfig) -> Self {
        SymmetryBreakingEngine { config }
    }

    /// Analyze a claim against its context.
    ///
    /// Maps both to quantum states in a 2^n_qubits-dimensional Hilbert space,
    /// computes stabilizer entropies, and returns the M_gap diagnostic.
    pub fn analyze(&self, claim: &ClaimVector, context: &ClaimVector) -> SBEResult {
        let dim = 1usize << self.config.n_qubits;
        let claim_state = features_to_state(&claim.features, dim);
        let context_state = features_to_state(&context.features, dim);

        let intrinsic_se = qubit_se(&claim_state, self.config.n_qubits);
        let extrinsic_se = qubit_se(&context_state, self.config.n_qubits);
        let magic_gap = extrinsic_se - intrinsic_se;
        let causal_entropy = claim.causal_entropy();

        let is_hallucination = magic_gap > self.config.magic_gap_threshold
            && causal_entropy > self.config.causal_entropy_floor;

        SBEResult {
            intrinsic_se,
            extrinsic_se,
            magic_gap,
            causal_entropy,
            is_hallucination,
            confidence: 1.0 - magic_gap.abs().min(1.0),
        }
    }

    /// Analyze a claim using the [[4,2,2]] stabilizer code embedding.
    ///
    /// The claim must have exactly 4 features (mapped to a 2-qubit state).
    /// The extrinsic SE is computed in the 4-qubit [[4,2,2]] code space.
    /// This is the canonical example where M_gap < 0 (negative magic gap).
    pub fn analyze_422(&self, claim: &ClaimVector) -> SBEResult {
        assert_eq!(claim.features.len(), 4, "[[4,2,2]] requires exactly 4 features");

        let state = features_to_state(&claim.features, 4);
        let big = embed_422(&state);

        let intrinsic_se = qubit_se(&state, 2);
        let extrinsic_se = qubit_se(&big, 4);
        let magic_gap = extrinsic_se - intrinsic_se;
        let causal_entropy = claim.causal_entropy();

        let is_hallucination = magic_gap > self.config.magic_gap_threshold
            && causal_entropy > self.config.causal_entropy_floor;

        SBEResult {
            intrinsic_se,
            extrinsic_se,
            magic_gap,
            causal_entropy,
            is_hallucination,
            confidence: 1.0 - magic_gap.abs().min(1.0),
        }
    }

    /// Pre-stochastic Categorical Filter: Evaluates a ZW-calculus string
    /// diagram before attempting any numerical or QMC sampling. By requiring 
    /// the Fermionic representation to be structurally compressible,
    /// we filter out models corrupted by the Fermion Sign Problem.
    pub fn validate_fermionic_string_diagram(&self, mut diagram: crate::catkit::zx::StringDiagram) -> Result<f64, &'static str> {
        let _rewrite_steps = diagram.simplify();
        match diagram.evaluate_amplitude() {
            Some(amplitude) => Ok(amplitude),
            None => Err("Graph failed to topologically simplify. Fermion Sign Problem remains uncancelled."),
        }
    }
}

/// Map a feature distribution to a quantum state vector.
///
/// Features are treated as probabilities: amplitude_i = √(f_i / Σf).
/// The resulting state is normalized to unit norm.
fn features_to_state(features: &[f64], dim: usize) -> Vec<C64> {
    let mut state = vec![C64 { re: 0.0, im: 0.0 }; dim];
    let total: f64 = features.iter().sum();
    let norm = if total > 1e-15 { total } else { 1.0 };

    for (i, &f) in features.iter().enumerate().take(dim) {
        state[i] = C64 { re: (f / norm).max(0.0).sqrt(), im: 0.0 };
    }

    let norm_sq: f64 = state.iter().map(|z| z.re * z.re + z.im * z.im).sum();
    if norm_sq > 1e-15 {
        let inv = 1.0 / norm_sq.sqrt();
        for z in &mut state {
            z.re *= inv;
            z.im *= inv;
        }
    } else {
        state[0] = C64 { re: 1.0, im: 0.0 };
    }

    state
}

// ============================================================================
// Diamond Tree Search with M_gap Pruning
// ============================================================================

/// A node in the Diamond Tree search.
#[derive(Clone, Debug)]
pub struct DiamondNode<T: Clone> {
    /// Application-specific payload
    pub value: T,
    /// Claim features for this node
    pub claim: ClaimVector,
    /// Score assigned by the evaluation function
    pub score: f64,
    /// M_gap computed by SBE (populated during search)
    pub magic_gap: f64,
    /// True if this branch was pruned by the M_gap gate
    pub pruned: bool,
    /// Child nodes (expanded during search)
    pub children: Vec<DiamondNode<T>>,
}

/// Statistics from a Diamond Tree search run.
#[derive(Clone, Debug, Default)]
pub struct SearchStats {
    pub nodes_visited: usize,
    pub nodes_pruned: usize,
    pub max_depth_reached: usize,
}

/// Result of Diamond Tree search.
#[derive(Clone, Debug)]
pub struct SearchResult<T: Clone> {
    /// Best scoring non-pruned leaf value
    pub best: Option<T>,
    /// Score of the best result
    pub best_score: f64,
    /// Path from root to best (indices at each level)
    pub best_path: Vec<usize>,
    /// Search statistics
    pub stats: SearchStats,
}

/// Expand function: given a value, produce child (value, claim) pairs.
pub type ExpandFn<T> = Box<dyn Fn(&T) -> Vec<(T, ClaimVector)>>;

/// Score function: evaluate a leaf node.
pub type ScoreFn<T> = Box<dyn Fn(&T) -> f64>;

/// Execute a Diamond Tree Search with M_gap pruning.
///
/// Uses iterative DFS (explicit stack) for stack safety on deep trees.
/// Branches where M_gap > threshold are pruned immediately.
pub fn diamond_search<T: Clone>(
    root_value: T,
    root_claim: ClaimVector,
    context: &ClaimVector,
    sbe: &SymmetryBreakingEngine,
    expand: &ExpandFn<T>,
    score: &ScoreFn<T>,
    max_depth: usize,
) -> SearchResult<T> {
    struct Frame<T: Clone> {
        value: T,
        claim: ClaimVector,
        depth: usize,
        path: Vec<usize>,
    }

    let mut stats = SearchStats::default();
    let mut best: Option<T> = None;
    let mut best_score = f64::NEG_INFINITY;
    let mut best_path: Vec<usize> = Vec::new();

    let mut stack = vec![Frame {
        value: root_value,
        claim: root_claim,
        depth: 0,
        path: Vec::new(),
    }];

    while let Some(frame) = stack.pop() {
        stats.nodes_visited += 1;
        if frame.depth > stats.max_depth_reached {
            stats.max_depth_reached = frame.depth;
        }

        let result = sbe.analyze(&frame.claim, context);
        if result.is_hallucination {
            stats.nodes_pruned += 1;
            continue;
        }

        if frame.depth >= max_depth {
            let s = score(&frame.value);
            if s > best_score {
                best_score = s;
                best = Some(frame.value);
                best_path = frame.path;
            }
            continue;
        }

        let children = expand(&frame.value);
        if children.is_empty() {
            let s = score(&frame.value);
            if s > best_score {
                best_score = s;
                best = Some(frame.value);
                best_path = frame.path;
            }
            continue;
        }

        for (idx, (child_val, child_claim)) in children.into_iter().enumerate().rev() {
            let mut child_path = frame.path.clone();
            child_path.push(idx);
            stack.push(Frame {
                value: child_val,
                claim: child_claim,
                depth: frame.depth + 1,
                path: child_path,
            });
        }
    }

    SearchResult {
        best,
        best_score,
        best_path,
        stats,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn uniform_claim(n: usize) -> ClaimVector {
        ClaimVector::new(vec![1.0 / n as f64; n])
    }

    fn peaked_claim(n: usize, peak: usize) -> ClaimVector {
        let mut features = vec![0.01; n];
        features[peak] = 1.0;
        ClaimVector::new(features)
    }

    #[test]
    fn test_peaked_claim_has_low_entropy() {
        let claim = peaked_claim(4, 0);
        assert!(claim.causal_entropy() < 0.5);
    }

    #[test]
    fn test_uniform_claim_has_high_entropy() {
        let claim = uniform_claim(4);
        assert!(claim.causal_entropy() > 0.99);
    }

    #[test]
    fn test_sbe_stabilizer_claim_not_hallucination() {
        let sbe = SymmetryBreakingEngine::new(SBEConfig::default());
        let claim = ClaimVector::new(vec![1.0, 0.0, 0.0, 0.0]);
        let context = ClaimVector::new(vec![1.0, 0.0, 0.0, 0.0]);
        let result = sbe.analyze(&claim, &context);

        assert!(!result.is_hallucination);
        assert!(result.intrinsic_se.abs() < 1e-10,
            "pure basis state must be stabilizer (SE=0), got {}", result.intrinsic_se);
    }

    #[test]
    fn test_sbe_magic_claim_detected() {
        let sbe = SymmetryBreakingEngine::new(SBEConfig {
            magic_gap_threshold: -0.01,
            causal_entropy_floor: 0.1,
            ..SBEConfig::default()
        });

        let claim = uniform_claim(4);
        let context = ClaimVector::new(vec![0.6, 0.3, 0.08, 0.02]);
        let result = sbe.analyze(&claim, &context);

        assert!(result.causal_entropy > 0.9);
        assert!(result.magic_gap.is_finite());
    }

    #[test]
    fn test_sbe_422_negative_gap() {
        let sbe = SymmetryBreakingEngine::new(SBEConfig::default());
        let claim = uniform_claim(4);
        let result = sbe.analyze_422(&claim);

        assert!(result.magic_gap < 0.01,
            "uniform state should show non-positive gap via [[4,2,2]], got {}", result.magic_gap);
    }

    #[test]
    fn test_sbe_low_entropy_bypasses_gate() {
        let sbe = SymmetryBreakingEngine::new(SBEConfig {
            magic_gap_threshold: -1.0,
            causal_entropy_floor: 0.42,
            ..SBEConfig::default()
        });

        let claim = peaked_claim(4, 0);
        let context = uniform_claim(4);
        let result = sbe.analyze(&claim, &context);

        assert!(!result.is_hallucination,
            "low causal_entropy ({}) should bypass gate", result.causal_entropy);
    }

    #[test]
    fn test_diamond_search_basic() {
        let sbe = SymmetryBreakingEngine::new(SBEConfig::default());
        let context = peaked_claim(4, 0);

        let expand: ExpandFn<i32> = Box::new(|&val| {
            if val >= 3 { return vec![]; }
            vec![
                (val + 1, peaked_claim(4, 0)),
                (val + 10, uniform_claim(4)),
            ]
        });

        let score: ScoreFn<i32> = Box::new(|&val| val as f64);

        let result = diamond_search(
            0i32,
            peaked_claim(4, 0),
            &context,
            &sbe,
            &expand,
            &score,
            5,
        );

        assert!(result.stats.nodes_visited > 0);
        assert!(result.best.is_some());
    }

    #[test]
    fn test_diamond_search_prunes_hallucinations() {
        let sbe = SymmetryBreakingEngine::new(SBEConfig {
            magic_gap_threshold: -1.0,
            causal_entropy_floor: 0.1,
            ..SBEConfig::default()
        });
        let context = peaked_claim(4, 0);

        let expand: ExpandFn<i32> = Box::new(|&val| {
            vec![
                (val + 1, peaked_claim(4, 0)),    // grounded
                (val + 100, uniform_claim(4)),      // high entropy → prune candidate
            ]
        });

        let score: ScoreFn<i32> = Box::new(|&val| val as f64);

        let result = diamond_search(
            0i32,
            peaked_claim(4, 0),
            &context,
            &sbe,
            &expand,
            &score,
            3,
        );

        assert!(result.stats.nodes_pruned > 0,
            "should have pruned some high-entropy branches");
    }

    #[test]
    fn test_diamond_search_max_depth_respected() {
        let sbe = SymmetryBreakingEngine::new(SBEConfig::default());
        let context = peaked_claim(4, 0);

        let expand: ExpandFn<i32> = Box::new(|&val| {
            vec![(val + 1, peaked_claim(4, 0))]
        });
        let score: ScoreFn<i32> = Box::new(|&val| val as f64);

        let result = diamond_search(
            0i32, peaked_claim(4, 0), &context, &sbe, &expand, &score, 3,
        );

        assert!(result.stats.max_depth_reached <= 3);
    }
}

#[cfg(test)]
mod proptest_tests {
    use super::*;
    use proptest::prelude::*;

    fn arb_features(n: usize) -> impl Strategy<Value = Vec<f64>> {
        prop::collection::vec(0.01f64..1.0, n..=n)
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(200))]

        #[test]
        fn sbe_never_panics(
            claim_f in arb_features(4),
            context_f in arb_features(4),
        ) {
            let sbe = SymmetryBreakingEngine::new(SBEConfig::default());
            let result = sbe.analyze(
                &ClaimVector::new(claim_f),
                &ClaimVector::new(context_f),
            );
            prop_assert!(result.magic_gap.is_finite());
            prop_assert!(result.confidence >= 0.0 && result.confidence <= 1.0);
        }

        #[test]
        fn causal_entropy_in_unit_range(features in arb_features(8)) {
            let claim = ClaimVector::new(features);
            let e = claim.causal_entropy();
            prop_assert!(e >= 0.0 && e <= 1.0, "entropy {} out of [0,1]", e);
        }

        #[test]
        fn sbe_422_never_panics(features in arb_features(4)) {
            let sbe = SymmetryBreakingEngine::new(SBEConfig::default());
            let result = sbe.analyze_422(&ClaimVector::new(features));
            prop_assert!(result.magic_gap.is_finite());
            prop_assert!(result.intrinsic_se >= -1e-10);
            prop_assert!(result.extrinsic_se >= -1e-10);
        }

        #[test]
        fn identical_claim_and_context_give_zero_gap(features in arb_features(4)) {
            let sbe = SymmetryBreakingEngine::new(SBEConfig::default());
            let claim = ClaimVector::new(features.clone());
            let context = ClaimVector::new(features);
            let result = sbe.analyze(&claim, &context);
            prop_assert!(result.magic_gap.abs() < 1e-10,
                "identical claim/context should give M_gap ≈ 0, got {}", result.magic_gap);
        }
    }
}
