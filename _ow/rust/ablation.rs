// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__quip__ablation.rs bytes=14378 sha256=64dd822b4f4477c714a43ca2cb6e1d3aa3999ef561b905674afb1876d1de380b
//! Fragment ablation study — importance classification.
//!
//! For each fragment, remove it from the density matrix, recompute entropy,
//! and classify the fragment's structural importance based on the delta.
//! This approximates mutual information between the fragment and the rest.
//!
//! ## Algorithm
//!
//! Given N fragments encoded as an N×N density matrix ρ:
//! 1. Compute S(ρ) — full system entropy
//! 2. For each fragment i:
//!    a. Construct ρ' by removing row i and column i (partial trace)
//!    b. Renormalize: ρ' = ρ' / Tr(ρ')
//!    c. Compute S(ρ')
//!    d. ΔS = S(ρ') - S(ρ)
//!    e. Classify: Structural (|ΔS| > threshold), Decorative (≈0), Conflicting (ΔS < -threshold)
//!
//! ## Tower bridges
//!
//! ```text
//! l097/sbe/density_matrix.rs  — DensityMatrix, von_neumann_entropy()
//! l097/quip/state.rs          — QuipState → density matrix
//! l108/hamiltonian_antibody   — consumes AblationResult for constraint injection
//! ```

use crate::ascent::lambdas::l097::sbe::complex::C64;
use crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix;
use serde::{Deserialize, Serialize};

// ============================================================================
// Ablation types
// ============================================================================

/// Result of removing a single fragment from the density matrix.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AblationResult {
    /// Index of the removed fragment.
    pub removed_fragment: usize,
    /// Entropy before removal.
    pub entropy_before: f64,
    /// Entropy after removal (of reduced system).
    pub entropy_after: f64,
    /// Delta = entropy_after - entropy_before.
    pub entropy_delta: f64,
    /// Classification based on the delta.
    pub importance: FragmentImportance,
}

/// Classification of a fragment's structural importance.
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
pub enum FragmentImportance {
    /// Removing this fragment significantly changes entropy (|delta| > threshold).
    /// The fragment carries real information.
    Structural,
    /// Removing this fragment barely changes entropy. It's redundant or inert.
    Decorative,
    /// Removing this fragment decreases entropy. It was adding noise/confusion.
    Conflicting,
}

/// Classify fragment importance based on entropy delta.
pub fn classify_importance(entropy_delta: f64, _full_entropy: f64) -> FragmentImportance {
    if entropy_delta < -0.1 {
        FragmentImportance::Conflicting
    } else if entropy_delta.abs() < 0.05 {
        FragmentImportance::Decorative
    } else {
        FragmentImportance::Structural
    }
}

// ============================================================================
// Ablation engine
// ============================================================================

/// Remove fragment `idx` from a density matrix by striking row/column and
/// renormalizing. Returns the reduced (n-1)×(n-1) density matrix.
///
/// This is a partial trace over the single-fragment subspace: Tr_{idx}(ρ).
/// For computational states (diagonal-dominant ρ), this is equivalent to
/// removing the idx-th basis vector and renormalizing.
pub fn remove_fragment(rho: &DensityMatrix, idx: usize) -> DensityMatrix {
    let n = rho.dim;
    assert!(idx < n, "fragment index out of bounds");
    assert!(n > 1, "cannot reduce a 1×1 density matrix");

    let new_dim = n - 1;
    let mut data = vec![C64::ZERO; new_dim * new_dim];

    let mut ri = 0;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    if i == idx {
                        continue;
                    }
                    let mut rj = 0;
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    if j == idx {
                                        continue;
                                    }
                                    data[ri * new_dim + rj] = rho.data[i * n + j];
                                    rj += 1;
                                }
                                None => break,
                            }
                        }
                    }
                    ri += 1;
                }
                None => break,
            }
        }
    }

    // Renormalize trace to 1
    let tr: f64 = (0..new_dim).map(|i| data[i * new_dim + i].re).sum();
    if tr > 1e-30 {
        let inv = 1.0 / tr;
        {
            let mut __iter = (&mut data).into_iter();
            loop {
                match __iter.next() {
                    Some(x) => {
                        *x = C64::new(x.re * inv, x.im * inv);
                    }
                    None => break,
                }
            }
        }
    }

    DensityMatrix { dim: new_dim, data }
}

/// Run a full ablation study on a density matrix.
///
/// For each of `n` fragments, removes it, measures the entropy change,
/// and classifies the fragment's importance.
///
/// Returns results sorted by |entropy_delta| descending (most important first).
pub fn run_ablation_study(rho: &DensityMatrix) -> Vec<AblationResult> {
    let n = rho.dim;
    if n <= 1 {
        return vec![];
    }

    let entropy_full = rho.von_neumann_entropy();
    let mut results = Vec::with_capacity(n);

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(idx) => {
                    let reduced = remove_fragment(rho, idx);
                    let entropy_reduced = reduced.von_neumann_entropy();
                    let delta = entropy_reduced - entropy_full;

                    results.push(AblationResult {
                        removed_fragment: idx,
                        entropy_before: entropy_full,
                        entropy_after: entropy_reduced,
                        entropy_delta: delta,
                        importance: classify_importance(delta, entropy_full),
                    });
                }
                None => break,
            }
        }
    }

    // Sort by |delta| descending — most informative fragments first
    results.sort_by(|a, b| {
        b.entropy_delta
            .abs()
            .partial_cmp(&a.entropy_delta.abs())
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    results
}

/// Extract only the conflicting fragments (noise sources).
///
/// These are the fragments that, when removed, decrease entropy — they
/// were adding confusion. Feed these to HamiltonianAntibodyEngine for
/// constraint synthesis.
pub fn conflicting_fragments(results: &[AblationResult]) -> Vec<usize> {
    results
        .iter()
        .filter(|r| r.importance == FragmentImportance::Conflicting)
        .map(|r| r.removed_fragment)
        .collect()
}

/// Extract the structural fragments (information carriers).
pub fn structural_fragments(results: &[AblationResult]) -> Vec<usize> {
    results
        .iter()
        .filter(|r| r.importance == FragmentImportance::Structural)
        .map(|r| r.removed_fragment)
        .collect()
}

/// Extract the decorative fragments (redundant/inert).
pub fn decorative_fragments(results: &[AblationResult]) -> Vec<usize> {
    results
        .iter()
        .filter(|r| r.importance == FragmentImportance::Decorative)
        .map(|r| r.removed_fragment)
        .collect()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::sbe::complex::C64;
    use crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix;

    #[test]
    fn test_remove_fragment_reduces_dimension() {
        let rho = DensityMatrix::maximally_mixed(4);
        let reduced = remove_fragment(&rho, 1);
        assert_eq!(reduced.dim, 3);
    }

    #[test]
    fn test_remove_fragment_preserves_trace() {
        let rho = DensityMatrix::maximally_mixed(4);
        let reduced = remove_fragment(&rho, 0);
        assert!(
            (reduced.trace() - 1.0).abs() < 1e-10,
            "trace should be renormalized to 1"
        );
    }

    #[test]
    fn test_ablation_study_returns_all_fragments() {
        let rho = DensityMatrix::maximally_mixed(5);
        let results = run_ablation_study(&rho);
        assert_eq!(results.len(), 5, "should have one result per fragment");
    }

    #[test]
    fn test_maximally_mixed_all_equal() {
        // In a maximally mixed state I/N, all fragments are equivalent.
        // Removing any one gives I/(N-1), with the same delta for all fragments.
        // The delta = ln(N-1) - ln(N) < 0 (dimension reduction lowers entropy).
        let rho = DensityMatrix::maximally_mixed(4);
        let results = run_ablation_study(&rho);
        // All deltas should be identical (all fragments symmetric)
        let first_delta = results[0].entropy_delta;
        {
            let mut __iter = (&results).into_iter();
            loop {
                match __iter.next() {
                    Some(r) => {
                        assert!(
                            (r.entropy_delta - first_delta).abs() < 1e-10,
                            "all fragments in maximally mixed state should have equal delta"
                        );
                    }
                    None => break,
                }
            }
        }
        // Delta should be negative (entropy decreases when removing a dimension)
        assert!(
            first_delta < 0.0,
            "removing a fragment should decrease entropy"
        );
    }

    #[test]
    fn test_pure_state_entropy_deltas() {
        // Pure state |0⟩ has entropy=0. Removing any fragment gives a smaller
        // pure state with entropy still ≈0. The interesting signal is whether
        // removing the dominant fragment changes the trace structure.
        let rho = DensityMatrix::pure(&[C64::real(1.0), C64::ZERO, C64::ZERO, C64::ZERO]);
        let results = run_ablation_study(&rho);
        assert_eq!(results.len(), 4);
        // All entropy_before should be 0 (pure state)
        {
            let mut __iter = (&results).into_iter();
            loop {
                match __iter.next() {
                    Some(r) => {
                        assert!(
                            r.entropy_before.abs() < 1e-10,
                            "pure state should have zero entropy, got {}",
                            r.entropy_before
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_conflicting_fragments_extraction() {
        // Build a result set with known classifications
        let results = vec![
            AblationResult {
                removed_fragment: 0,
                entropy_before: 1.0,
                entropy_after: 0.5,
                entropy_delta: -0.5,
                importance: FragmentImportance::Conflicting,
            },
            AblationResult {
                removed_fragment: 1,
                entropy_before: 1.0,
                entropy_after: 1.3,
                entropy_delta: 0.3,
                importance: FragmentImportance::Structural,
            },
            AblationResult {
                removed_fragment: 2,
                entropy_before: 1.0,
                entropy_after: 1.01,
                entropy_delta: 0.01,
                importance: FragmentImportance::Decorative,
            },
        ];
        assert_eq!(conflicting_fragments(&results), vec![0]);
        assert_eq!(structural_fragments(&results), vec![1]);
        assert_eq!(decorative_fragments(&results), vec![2]);
    }

    #[test]
    fn test_classify_importance_thresholds() {
        assert_eq!(
            classify_importance(-0.2, 1.0),
            FragmentImportance::Conflicting
        );
        assert_eq!(
            classify_importance(0.01, 1.0),
            FragmentImportance::Decorative
        );
        assert_eq!(
            classify_importance(-0.01, 1.0),
            FragmentImportance::Decorative
        );
        assert_eq!(
            classify_importance(0.5, 1.0),
            FragmentImportance::Structural
        );
    }

    #[test]
    fn test_ablation_sorted_by_importance() {
        let rho = DensityMatrix::from_probabilities(&[0.7, 0.1, 0.1, 0.1]);
        let results = run_ablation_study(&rho);
        // Results should be sorted by |delta| descending
        {
            let mut __iter = (1..results.len()).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(
                            results[i - 1].entropy_delta.abs()
                                >= results[i].entropy_delta.abs() - 1e-12,
                            "results should be sorted by |delta| descending"
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_remove_fragment_each_index() {
        // Ensure we can remove any fragment without panic
        let rho = DensityMatrix::maximally_mixed(3);
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let reduced = remove_fragment(&rho, i);
                        assert_eq!(reduced.dim, 2);
                        assert!((reduced.trace() - 1.0).abs() < 1e-10);
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__quip__ablation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__ablation.rs bytes=10176 sha256=12a2fb0677b1b001c5f4d0f60872443349cde53a71ecb751910a0e95f5aac833

use crate::ascent::lambdas::l097::sbe::complex::C64;
use crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AblationResult {
    pub removed_fragment: usize,
    pub entropy_before: f64,
    pub entropy_after: f64,
    pub entropy_delta: f64,
    pub importance: FragmentImportance,
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
pub enum FragmentImportance {
    Structural,
    Decorative,
    Conflicting,
}

pub fn classify_importance(entropy_delta: f64, _full_entropy: f64) -> FragmentImportance {
    if entropy_delta < -0.1 {
        FragmentImportance::Conflicting
    } else if entropy_delta.abs() < 0.05 {
        FragmentImportance::Decorative
    } else {
        FragmentImportance::Structural
    }
}

pub fn remove_fragment(rho: &DensityMatrix, idx: usize) -> DensityMatrix {
    let n = rho.dim;
    assert!(idx < n, "fragment index out of bounds");
    assert!(n > 1, "cannot reduce a 1×1 density matrix");

    let new_dim = n - 1;
    let mut data = vec![C64::ZERO; new_dim * new_dim];

    let mut ri = 0;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    if i == idx {
                        continue;
                    }
                    let mut rj = 0;
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    if j == idx {
                                        continue;
                                    }
                                    data[ri * new_dim + rj] = rho.data[i * n + j];
                                    rj += 1;
                                }
                                None => break,
                            }
                        }
                    }
                    ri += 1;
                }
                None => break,
            }
        }
    }

    let tr: f64 = (0..new_dim).map(|i| data[i * new_dim + i].re).sum();
    if tr > 1e-30 {
        let inv = 1.0 / tr;
        {
            let mut __iter = (&mut data).into_iter();
            loop {
                match __iter.next() {
                    Some(x) => {
                        *x = C64::new(x.re * inv, x.im * inv);
                    }
                    None => break,
                }
            }
        }
    }

    DensityMatrix { dim: new_dim, data }
}

pub fn run_ablation_study(rho: &DensityMatrix) -> Vec<AblationResult> {
    let n = rho.dim;
    if n <= 1 {
        return vec![];
    }

    let entropy_full = rho.von_neumann_entropy();
    let mut results = Vec::with_capacity(n);

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(idx) => {
                    let reduced = remove_fragment(rho, idx);
                    let entropy_reduced = reduced.von_neumann_entropy();
                    let delta = entropy_reduced - entropy_full;

                    results.push(AblationResult {
                        removed_fragment: idx,
                        entropy_before: entropy_full,
                        entropy_after: entropy_reduced,
                        entropy_delta: delta,
                        importance: classify_importance(delta, entropy_full),
                    });
                }
                None => break,
            }
        }
    }

    results.sort_by(|a, b| {
        b.entropy_delta
            .abs()
            .partial_cmp(&a.entropy_delta.abs())
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    results
}

pub fn conflicting_fragments(results: &[AblationResult]) -> Vec<usize> {
    results
        .iter()
        .filter(|r| r.importance == FragmentImportance::Conflicting)
        .map(|r| r.removed_fragment)
        .collect()
}

pub fn structural_fragments(results: &[AblationResult]) -> Vec<usize> {
    results
        .iter()
        .filter(|r| r.importance == FragmentImportance::Structural)
        .map(|r| r.removed_fragment)
        .collect()
}

pub fn decorative_fragments(results: &[AblationResult]) -> Vec<usize> {
    results
        .iter()
        .filter(|r| r.importance == FragmentImportance::Decorative)
        .map(|r| r.removed_fragment)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::sbe::complex::C64;
    use crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix;

    #[test]
    fn test_remove_fragment_reduces_dimension() {
        let rho = DensityMatrix::maximally_mixed(4);
        let reduced = remove_fragment(&rho, 1);
        assert_eq!(reduced.dim, 3);
    }

    #[test]
    fn test_remove_fragment_preserves_trace() {
        let rho = DensityMatrix::maximally_mixed(4);
        let reduced = remove_fragment(&rho, 0);
        assert!(
            (reduced.trace() - 1.0).abs() < 1e-10,
            "trace should be renormalized to 1"
        );
    }

    #[test]
    fn test_ablation_study_returns_all_fragments() {
        let rho = DensityMatrix::maximally_mixed(5);
        let results = run_ablation_study(&rho);
        assert_eq!(results.len(), 5, "should have one result per fragment");
    }

    #[test]
    fn test_maximally_mixed_all_equal() {
        let rho = DensityMatrix::maximally_mixed(4);
        let results = run_ablation_study(&rho);
        let first_delta = results[0].entropy_delta;
        {
            let mut __iter = (&results).into_iter();
            loop {
                match __iter.next() {
                    Some(r) => {
                        assert!(
                            (r.entropy_delta - first_delta).abs() < 1e-10,
                            "all fragments in maximally mixed state should have equal delta"
                        );
                    }
                    None => break,
                }
            }
        }
        assert!(
            first_delta < 0.0,
            "removing a fragment should decrease entropy"
        );
    }

    #[test]
    fn test_pure_state_entropy_deltas() {
        let rho = DensityMatrix::pure(&[C64::real(1.0), C64::ZERO, C64::ZERO, C64::ZERO]);
        let results = run_ablation_study(&rho);
        assert_eq!(results.len(), 4);
        {
            let mut __iter = (&results).into_iter();
            loop {
                match __iter.next() {
                    Some(r) => {
                        assert!(
                            r.entropy_before.abs() < 1e-10,
                            "pure state should have zero entropy, got {}",
                            r.entropy_before
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_conflicting_fragments_extraction() {
        let results = vec![
            AblationResult {
                removed_fragment: 0,
                entropy_before: 1.0,
                entropy_after: 0.5,
                entropy_delta: -0.5,
                importance: FragmentImportance::Conflicting,
            },
            AblationResult {
                removed_fragment: 1,
                entropy_before: 1.0,
                entropy_after: 1.3,
                entropy_delta: 0.3,
                importance: FragmentImportance::Structural,
            },
            AblationResult {
                removed_fragment: 2,
                entropy_before: 1.0,
                entropy_after: 1.01,
                entropy_delta: 0.01,
                importance: FragmentImportance::Decorative,
            },
        ];
        assert_eq!(conflicting_fragments(&results), vec![0]);
        assert_eq!(structural_fragments(&results), vec![1]);
        assert_eq!(decorative_fragments(&results), vec![2]);
    }

    #[test]
    fn test_classify_importance_thresholds() {
        assert_eq!(
            classify_importance(-0.2, 1.0),
            FragmentImportance::Conflicting
        );
        assert_eq!(
            classify_importance(0.01, 1.0),
            FragmentImportance::Decorative
        );
        assert_eq!(
            classify_importance(-0.01, 1.0),
            FragmentImportance::Decorative
        );
        assert_eq!(
            classify_importance(0.5, 1.0),
            FragmentImportance::Structural
        );
    }

    #[test]
    fn test_ablation_sorted_by_importance() {
        let rho = DensityMatrix::from_probabilities(&[0.7, 0.1, 0.1, 0.1]);
        let results = run_ablation_study(&rho);
        {
            let mut __iter = (1..results.len()).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(
                            results[i - 1].entropy_delta.abs()
                                >= results[i].entropy_delta.abs() - 1e-12,
                            "results should be sorted by |delta| descending"
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_remove_fragment_each_index() {
        let rho = DensityMatrix::maximally_mixed(3);
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let reduced = remove_fragment(&rho, i);
                        assert_eq!(reduced.dim, 2);
                        assert!((reduced.trace() - 1.0).abs() < 1e-10);
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__ablation.rs
