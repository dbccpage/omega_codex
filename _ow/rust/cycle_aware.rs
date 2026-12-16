//! Cycle-Aware Generator.
//!
//! When the obstruction runtime detects low structural coherence (Ξ < threshold),
//! a standard generator has no information about *where* the incoherence lives.
//! This module provides a `XiWitness` that localizes incoherence to specific
//! edges in the cycle space, and a `CycleAwareGenerator` that uses these
//! witnesses to propose candidates targeting the worst cycle obstructions.
//!
//! Architecture:
//! ```text
//! State → XiDiagnostic → XiWitness (localized cycle incoherence)
//!                           ↓
//!                    CycleAwareGenerator → Candidate<S> with cycle-repair provenance
//! ```
//!
//! The generator remains non-judging: it proposes corrections but does not
//! evaluate or accept them. The evaluator decides.

use crate::obstruction_engine::runtime::obstruction_runtime::{Candidate, CandidateGenerator, OperatorId};

// ─── Xi Witness ──────────────────────────────────────────────

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum XiWitnessError {
    DimensionMismatch { omega: usize, harmonic: usize },
    InvalidXiValue,
    NonFiniteEdgeValue,
}

/// A witness that localizes structural incoherence to specific edges.
///
/// When Ξ is low, the Xi witness identifies which edges contribute most to
/// the gap between the raw representative and the canonical harmonic
/// representative. Each entry in `edge_distortions` corresponds to an edge
/// in the graph and records how much that edge deviates from the harmonic
/// projection.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct XiWitness {
    /// Per-edge distortion magnitude: |ω_e - h₁ᶜ_e|.
    /// Indices correspond to the edge list of the underlying graph.
    pub edge_distortions: Vec<f64>,

    /// Indices of the top-k most distorted edges, sorted by descending distortion.
    pub worst_edges: Vec<usize>,

    /// The overall Ξ value that produced this witness.
    pub xi_value: f64,
}

impl XiWitness {
    /// Constructs a witness from pre-validated per-edge distortions.
    ///
    /// This is the unchecked path — callers must ensure distortions are
    /// non-negative and finite, and xi_value is in [0, 1].
    /// Prefer `try_from_distortions` for external/untrusted inputs.
    fn from_distortions_unchecked(edge_distortions: Vec<f64>, xi_value: f64, top_k: usize) -> Self {
        let k = if top_k == 0 || top_k > edge_distortions.len() {
            edge_distortions.len()
        } else {
            top_k
        };

        let mut indexed: Vec<(usize, f64)> = edge_distortions
            .iter()
            .enumerate()
            .map(|(i, &d)| (i, d))
            .collect();

        // Sort descending by distortion magnitude
        indexed.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));

        let worst_edges: Vec<usize> = indexed.iter().take(k).map(|(i, _)| *i).collect();

        Self {
            edge_distortions,
            worst_edges,
            xi_value,
        }
    }

    /// Constructs a `XiWitness` from raw distortions.
    ///
    /// Validates dimensions and bounds but does not require distortions to be non-empty.
    /// An empty witness is valid and represents no localizable cycle repair target.
    pub fn try_from_distortions(
        edge_distortions: Vec<f64>,
        xi_value: f64,
        top_k: usize,
    ) -> Result<Self, XiWitnessError> {
        if !xi_value.is_finite() || !(0.0..=1.0).contains(&xi_value) {
            return Err(XiWitnessError::InvalidXiValue);
        }

        if edge_distortions.iter().any(|d| !d.is_finite() || *d < 0.0) {
            return Err(XiWitnessError::NonFiniteEdgeValue);
        }

        Ok(Self::from_distortions_unchecked(edge_distortions, xi_value, top_k))
    }

    /// Validates the witness fields.
    pub fn is_valid(&self) -> bool {
        self.xi_value.is_finite()
            && (0.0..=1.0).contains(&self.xi_value)
            && self.edge_distortions.iter().all(|d| d.is_finite() && *d >= 0.0)
            && self.worst_edges.iter().all(|&i| i < self.edge_distortions.len())
    }

    /// Returns true if all edge distortions are below `tol`.
    pub fn is_coherent(&self, tol: f64) -> bool {
        tol.is_finite()
            && tol >= 0.0
            && self.edge_distortions.iter().all(|d| *d < tol)
    }

    /// Returns the maximum single-edge distortion.
    pub fn max_distortion(&self) -> f64 {
        self.edge_distortions
            .iter()
            .copied()
            .fold(0.0_f64, f64::max)
    }
}

// ─── Xi Diagnostic ───────────────────────────────────────────

/// Computes an `XiWitness` from a raw representative and harmonic structure.
///
/// This safely bridges `functionals::xi` with localized per-edge information.
pub fn try_compute_xi_witness(
    omega: &[f64],
    harmonic_projection: &[f64],
    xi_value: f64,
    top_k: usize,
) -> Result<XiWitness, XiWitnessError> {
    if omega.len() != harmonic_projection.len() {
        return Err(XiWitnessError::DimensionMismatch {
            omega: omega.len(),
            harmonic: harmonic_projection.len(),
        });
    }

    if !xi_value.is_finite() || !(0.0..=1.0).contains(&xi_value) {
        return Err(XiWitnessError::InvalidXiValue);
    }

    if omega.iter().chain(harmonic_projection.iter()).any(|v| !v.is_finite()) {
        return Err(XiWitnessError::NonFiniteEdgeValue);
    }

    let distortions: Vec<f64> = omega
        .iter()
        .zip(harmonic_projection.iter())
        .map(|(w, h)| (w - h).abs())
        .collect();

    Ok(XiWitness::from_distortions_unchecked(distortions, xi_value, top_k))
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum XiDiagnosticError {
    WitnessError(XiWitnessError),
    InvalidState,
    InvalidDiagnostic,
}

impl From<XiWitnessError> for XiDiagnosticError {
    fn from(e: XiWitnessError) -> Self {
        Self::WitnessError(e)
    }
}

/// The diagnostic artifact consumed by the cycle-aware generator.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct XiDiagnostic {
    pub harmonic_projection: Vec<f64>,
    pub xi_value: f64,
    pub witness: XiWitness,
}

impl XiDiagnostic {
    /// Validates that the diagnostic is internally consistent and matches
    /// the expected edge count from the state.
    pub fn is_valid_for_edge_count(&self, edge_count: usize) -> bool {
        self.harmonic_projection.len() == edge_count
            && self.xi_value.is_finite()
            && (0.0..=1.0).contains(&self.xi_value)
            && self.witness.is_valid()
            && (self.xi_value - self.witness.xi_value).abs() <= 1e-12
            && self
                .harmonic_projection
                .iter()
                .all(|value| value.is_finite())
    }
}

/// A functional that safely evaluates structural coherence and returns a diagnostic.
pub trait XiDiagnosticFunctional<S> {
    fn diagnose(&self, state: &S) -> Result<XiDiagnostic, XiDiagnosticError>;
}

// ─── Cycle Correction Strategy ───────────────────────────────

/// Describes how a cycle-aware generator should correct a distorted edge.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum CorrectionStrategy {
    /// Replace the edge value with its harmonic projection.
    HarmonicSnap,
    /// Nudge the edge value toward the harmonic projection by a fraction `alpha`.
    GradientStep { alpha: f64 },
}

impl Default for CorrectionStrategy {
    fn default() -> Self {
        Self::GradientStep { alpha: 0.5 }
    }
}

impl CorrectionStrategy {
    pub fn is_valid(&self) -> bool {
        match self {
            CorrectionStrategy::HarmonicSnap => true,
            CorrectionStrategy::GradientStep { alpha } => {
                alpha.is_finite() && (0.0..=1.0).contains(alpha)
            }
        }
    }
}

// ─── Cycle-Aware Generator ──────────────────────────────────

/// Configuration for the cycle-aware generator.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct CycleAwareConfig {
    /// Xi threshold below which cycle-aware generation activates.
    pub xi_activation_threshold: f64,
    /// Number of worst edges to target per correction candidate.
    pub top_k_edges: usize,
    /// Correction strategy to apply.
    pub strategy: CorrectionStrategy,
}

impl Default for CycleAwareConfig {
    fn default() -> Self {
        Self {
            xi_activation_threshold: 0.5,
            top_k_edges: 3,
            strategy: CorrectionStrategy::default(),
        }
    }
}

impl CycleAwareConfig {
    pub fn validate(&self) -> Result<(), &'static str> {
        if !self.xi_activation_threshold.is_finite()
            || !(0.0..=1.0).contains(&self.xi_activation_threshold)
        {
            return Err("xi_activation_threshold must be in [0,1]");
        }

        if !self.strategy.is_valid() {
            return Err("invalid correction strategy");
        }

        Ok(())
    }
}

/// A graph-based state that can be corrected by the cycle-aware generator.
///
/// Implementors expose their edge values and graph structure so the generator
/// can propose corrected states.
pub trait CycleCorrectableState: Clone {
    /// Returns the current edge values (the raw representative ω).
    fn edge_values(&self) -> &[f64];

    /// Returns the edges as (source, target) pairs.
    fn edges(&self) -> &[(usize, usize)];

    /// Returns the number of nodes.
    fn node_count(&self) -> usize;

    /// Creates a new state with the given corrected edge values.
    fn with_corrected_edges(&self, corrected: Vec<f64>) -> Self;

    /// Validates internal consistency.
    fn validate_cycle_correctable(&self) -> bool {
        self.edge_values().len() == self.edges().len()
            && self.edges().iter().all(|(u, v)| *u < self.node_count() && *v < self.node_count())
            && self.edge_values().iter().all(|x| x.is_finite())
    }
}

/// A generator that proposes candidates targeting cycle obstructions
/// identified by Xi witnesses.
///
/// When the parent state has low Ξ, this generator:
/// 1. Consumes a `XiDiagnostic` to compute harmonic projection and witness.
/// 2. Identifies the worst distorted edges via `XiWitness`.
/// 3. Proposes candidates that correct those edges (snap or nudge toward harmonic).
///
/// When Ξ is already high, this generator produces no candidates, deferring
/// to other generators in the scheduler's mixture.
pub struct CycleAwareGenerator<D> {
    pub config: CycleAwareConfig,
    /// A diagnostic functional that securely computes harmonic projection and Xi value.
    pub diagnostic: D,
}

impl<S, D> CandidateGenerator<S> for CycleAwareGenerator<D>
where
    S: CycleCorrectableState,
    D: XiDiagnosticFunctional<S>,
{
    fn generate(&self, state: &S) -> Vec<Candidate<S>> {
        if self.config.validate().is_err() {
            return Vec::new();
        }

        if !state.validate_cycle_correctable() {
            return Vec::new();
        }

        let diagnostic = match self.diagnostic.diagnose(state) {
            Ok(d) => d,
            Err(_) => return Vec::new(),
        };

        // Validate diagnostic consistency against state
        if !diagnostic.is_valid_for_edge_count(state.edge_values().len()) {
            return Vec::new();
        }

        // Only activate when coherence is below threshold
        if diagnostic.xi_value >= self.config.xi_activation_threshold {
            return vec![];
        }

        let witness = diagnostic.witness;
        if witness.worst_edges.is_empty() {
            return vec![];
        }

        let worst_edges: Vec<usize> = witness
            .worst_edges
            .iter()
            .copied()
            .take(self.config.top_k_edges)
            .collect();

        if worst_edges.is_empty() {
            return vec![];
        }

        let mut candidates = Vec::new();

        // Strategy 1: Correct ALL worst edges simultaneously
        let corrected_all = apply_correction(
            state.edge_values(),
            &diagnostic.harmonic_projection,
            &worst_edges,
            &self.config.strategy,
        );
        candidates.push(Candidate::new(
            state.with_corrected_edges(corrected_all),
            "cycle_aware.bulk_correction",
            format!(
                "corrects {} worst edges (max_distortion={:.4}, xi={:.4})",
                worst_edges.len(),
                witness.max_distortion(),
                diagnostic.xi_value,
            ),
        ));

        // Strategy 2: Correct each worst edge individually (one candidate per edge)
        for &edge_idx in &worst_edges {
            let corrected_single = apply_correction(
                state.edge_values(),
                &diagnostic.harmonic_projection,
                &[edge_idx],
                &self.config.strategy,
            );
            candidates.push(Candidate::new(
                state.with_corrected_edges(corrected_single),
                "cycle_aware.single_edge",
                format!(
                    "corrects edge {} (distortion={:.4})",
                    edge_idx,
                    witness.edge_distortions[edge_idx],
                ),
            ));
        }

        candidates
    }
}

/// Applies the correction strategy to the specified edges.
fn apply_correction(
    omega: &[f64],
    harmonic: &[f64],
    target_edges: &[usize],
    strategy: &CorrectionStrategy,
) -> Vec<f64> {
    if !strategy.is_valid() {
        return omega.to_vec();
    }

    let mut corrected = omega.to_vec();

    for &idx in target_edges {
        if idx >= corrected.len() || idx >= harmonic.len() {
            continue;
        }
        match strategy {
            CorrectionStrategy::HarmonicSnap => {
                corrected[idx] = harmonic[idx];
            }
            CorrectionStrategy::GradientStep { alpha } => {
                corrected[idx] = omega[idx] + alpha * (harmonic[idx] - omega[idx]);
            }
        }
    }

    corrected
}

#[cfg(test)]
mod tests {
    use super::*;

    // ─── Test state ──────────────────────────────────────

    #[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
    struct GraphState {
        node_count: usize,
        edges: Vec<(usize, usize)>,
        edge_values: Vec<f64>,
    }

    impl CycleCorrectableState for GraphState {
        fn edge_values(&self) -> &[f64] {
            &self.edge_values
        }
        fn edges(&self) -> &[(usize, usize)] {
            &self.edges
        }
        fn node_count(&self) -> usize {
            self.node_count
        }
        fn with_corrected_edges(&self, corrected: Vec<f64>) -> Self {
            Self {
                node_count: self.node_count,
                edges: self.edges.clone(),
                edge_values: corrected,
            }
        }
    }

    fn triangle_state(edge_vals: Vec<f64>) -> GraphState {
        GraphState {
            node_count: 3,
            edges: vec![(0, 1), (1, 2), (2, 0)],
            edge_values: edge_vals,
        }
    }

    // ─── Mock Diagnostic ─────────────────────────────────

    struct MockDiagnostic(Vec<f64>, f64);

    impl XiDiagnosticFunctional<GraphState> for MockDiagnostic {
        fn diagnose(&self, state: &GraphState) -> Result<XiDiagnostic, XiDiagnosticError> {
            let witness = try_compute_xi_witness(state.edge_values(), &self.0, self.1, 0)?;
            Ok(XiDiagnostic {
                harmonic_projection: self.0.clone(),
                xi_value: self.1,
                witness,
            })
        }
    }

    // ─── Xi Witness tests ────────────────────────────────

    #[test]
    fn witness_identifies_worst_edges() {
        let distortions = vec![0.1, 0.9, 0.3, 0.7, 0.2];
        let witness = XiWitness::try_from_distortions(distortions, 0.3, 2).unwrap();
        assert_eq!(witness.worst_edges, vec![1, 3]);
        assert!((witness.max_distortion() - 0.9).abs() < 1e-10);
        assert!(witness.is_valid());
    }

    #[test]
    fn witness_coherent_when_all_below_tol() {
        let distortions = vec![0.01, 0.02, 0.005];
        let witness = XiWitness::try_from_distortions(distortions, 0.98, 3).unwrap();
        assert!(witness.is_coherent(0.05));
        assert!(!witness.is_coherent(0.01));
    }

    #[test]
    fn try_from_distortions_rejects_nan() {
        let result = XiWitness::try_from_distortions(vec![f64::NAN, 0.1], 0.5, 2);
        assert!(matches!(result, Err(XiWitnessError::NonFiniteEdgeValue)));
    }

    #[test]
    fn try_from_distortions_rejects_invalid_xi() {
        let result = XiWitness::try_from_distortions(vec![0.1, 0.2], 2.0, 2);
        assert!(matches!(result, Err(XiWitnessError::InvalidXiValue)));
    }

    #[test]
    fn try_compute_xi_witness_matches_element_wise() {
        let omega = vec![3.0, 1.0, 2.0];
        let harmonic = vec![2.0, 2.0, 2.0];
        let witness = try_compute_xi_witness(&omega, &harmonic, 0.4, 2).unwrap();

        assert_eq!(witness.edge_distortions, vec![1.0, 1.0, 0.0]);
        assert_eq!(witness.worst_edges.len(), 2);
        assert!((witness.xi_value - 0.4).abs() < 1e-10);
    }

    #[test]
    fn xi_witness_rejects_dimension_mismatch() {
        let omega = vec![1.0, 2.0, 3.0];
        let harmonic = vec![1.0];

        let result = try_compute_xi_witness(&omega, &harmonic, 0.5, 2);

        assert!(matches!(
            result,
            Err(XiWitnessError::DimensionMismatch { omega: 3, harmonic: 1 })
        ));
    }

    #[test]
    fn invalid_alpha_produces_no_candidates() {
        let state = triangle_state(vec![3.0, 1.0, 2.0]);

        let gen = CycleAwareGenerator {
            config: CycleAwareConfig {
                xi_activation_threshold: 0.5,
                top_k_edges: 2,
                strategy: CorrectionStrategy::GradientStep { alpha: f64::NAN },
            },
            diagnostic: MockDiagnostic(vec![2.0, 2.0, 2.0], 0.3),
        };

        assert!(gen.generate(&state).is_empty());
    }

    #[test]
    fn invalid_state_edge_lengths_produce_no_candidates() {
        let state = GraphState {
            node_count: 3,
            edges: vec![(0, 1), (1, 2), (2, 0)],
            edge_values: vec![1.0], // mismatch length
        };

        let gen = CycleAwareGenerator {
            config: CycleAwareConfig::default(),
            diagnostic: MockDiagnostic(vec![1.0], 0.2), // length 1 harmonic matches omega length but fails state cycle check
        };

        assert!(gen.generate(&state).is_empty());
    }

    // ─── Correction tests ────────────────────────────────

    #[test]
    fn harmonic_snap_replaces_values() {
        let omega = vec![3.0, 1.0, 2.0];
        let harmonic = vec![2.0, 2.0, 2.0];
        let corrected = apply_correction(&omega, &harmonic, &[0, 2], &CorrectionStrategy::HarmonicSnap);
        assert_eq!(corrected, vec![2.0, 1.0, 2.0]);
    }

    #[test]
    fn gradient_step_nudges_toward_harmonic() {
        let omega = vec![4.0, 0.0];
        let harmonic = vec![2.0, 2.0];
        let corrected = apply_correction(
            &omega,
            &harmonic,
            &[0, 1],
            &CorrectionStrategy::GradientStep { alpha: 0.5 },
        );
        assert!((corrected[0] - 3.0).abs() < 1e-10); // 4 + 0.5*(2-4) = 3
        assert!((corrected[1] - 1.0).abs() < 1e-10); // 0 + 0.5*(2-0) = 1
    }

    // ─── Generator tests ─────────────────────────────────

    #[test]
    fn generator_produces_no_candidates_when_xi_high() {
        let state = triangle_state(vec![1.0, 1.0, 1.0]);
        let gen = CycleAwareGenerator {
            config: CycleAwareConfig {
                xi_activation_threshold: 0.5,
                top_k_edges: 3,
                strategy: CorrectionStrategy::default(),
            },
            diagnostic: MockDiagnostic(vec![1.0, 1.0, 1.0], 0.95),
        };

        let candidates = gen.generate(&state);
        assert!(candidates.is_empty(), "should not generate when xi is high");
    }

    #[test]
    fn generator_produces_candidates_when_xi_low() {
        let state = triangle_state(vec![3.0, 1.0, 2.0]);
        let gen = CycleAwareGenerator {
            config: CycleAwareConfig {
                xi_activation_threshold: 0.5,
                top_k_edges: 2,
                strategy: CorrectionStrategy::GradientStep { alpha: 0.5 },
            },
            diagnostic: MockDiagnostic(vec![2.0, 2.0, 2.0], 0.3),
        };

        let candidates = gen.generate(&state);

        // 1 bulk + 2 single-edge = 3 candidates
        assert_eq!(candidates.len(), 3);

        assert_eq!(candidates[0].operator_id, OperatorId::from("cycle_aware.bulk_correction"));
        assert!(candidates[0].provenance.0.contains("corrects 2 worst edges"));

        assert_eq!(candidates[1].operator_id, OperatorId::from("cycle_aware.single_edge"));
        assert_eq!(candidates[2].operator_id, OperatorId::from("cycle_aware.single_edge"));
    }

    #[test]
    fn bulk_correction_moves_state_toward_harmonic() {
        let state = triangle_state(vec![4.0, 0.0, 2.0]);
        let gen = CycleAwareGenerator {
            config: CycleAwareConfig {
                xi_activation_threshold: 0.5,
                top_k_edges: 3,
                strategy: CorrectionStrategy::GradientStep { alpha: 1.0 },
            },
            diagnostic: MockDiagnostic(vec![2.0, 2.0, 2.0], 0.1),
        };

        let candidates = gen.generate(&state);
        let bulk = &candidates[0];

        // With alpha=1.0 on all edges, the corrected state should equal the harmonic
        assert_eq!(
            bulk.state.edge_values,
            vec![2.0, 2.0, 2.0],
            "full step should snap to harmonic"
        );
    }

    // ─── Diagnostic validation tests ─────────────────────

    struct BadDiagnostic;

    impl XiDiagnosticFunctional<GraphState> for BadDiagnostic {
        fn diagnose(&self, _state: &GraphState) -> Result<XiDiagnostic, XiDiagnosticError> {
            Ok(XiDiagnostic {
                harmonic_projection: vec![1.0, 1.0, 1.0],
                xi_value: 0.2,
                witness: XiWitness {
                    edge_distortions: vec![f64::NAN],
                    worst_edges: vec![0],
                    xi_value: 0.2,
                },
            })
        }
    }

    #[test]
    fn invalid_diagnostic_produces_no_candidates() {
        let state = triangle_state(vec![3.0, 1.0, 2.0]);
        let gen = CycleAwareGenerator {
            config: CycleAwareConfig::default(),
            diagnostic: BadDiagnostic,
        };

        assert!(gen.generate(&state).is_empty());
    }

    #[test]
    fn diagnostic_xi_mismatch_produces_no_candidates() {
        struct MismatchDiagnostic;

        impl XiDiagnosticFunctional<GraphState> for MismatchDiagnostic {
            fn diagnose(&self, state: &GraphState) -> Result<XiDiagnostic, XiDiagnosticError> {
                let witness = try_compute_xi_witness(
                    state.edge_values(),
                    &[2.0, 2.0, 2.0],
                    0.9,
                    3,
                )?;

                // xi_value intentionally mismatched with witness.xi_value
                Ok(XiDiagnostic {
                    harmonic_projection: vec![2.0, 2.0, 2.0],
                    xi_value: 0.2,
                    witness,
                })
            }
        }

        let state = triangle_state(vec![3.0, 1.0, 2.0]);
        let gen = CycleAwareGenerator {
            config: CycleAwareConfig::default(),
            diagnostic: MismatchDiagnostic,
        };

        assert!(gen.generate(&state).is_empty());
    }

    #[test]
    fn invalid_edge_endpoint_produces_no_candidates() {
        let state = GraphState {
            node_count: 3,
            edges: vec![(0, 99), (1, 2), (2, 0)],
            edge_values: vec![1.0, 1.0, 1.0],
        };

        let gen = CycleAwareGenerator {
            config: CycleAwareConfig::default(),
            diagnostic: MockDiagnostic(vec![0.0, 0.0, 0.0], 0.2),
        };

        assert!(gen.generate(&state).is_empty());
    }
}
