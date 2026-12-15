// ═══════════════════════════════════════════════════════════════════
// Axiom Importance Tracker
// ═══════════════════════════════════════════════════════════════════
//
// Tracks how frequently each axiom (by semantic label) appears in
// unsat cores. This is a pure diagnostic — no scoring, no acceptance.
//
// Usage:
//   let mut tracker = AxiomImportanceTracker::new();
//   tracker.observe_core(&core1);
//   tracker.observe_core(&core2);
//   let top = tracker.top_blamed(3);
//   let fragile = tracker.high_frequency_axioms(0.5);
//
// MUST NOT contain acceptance logic, scoring heuristics, or ranking.
// Downstream consumers (e.g., CoreGuidedMutator) make policy decisions.

use std::collections::{HashMap, HashSet};

use crate::obstruction_engine::solvers::solver_cadical_unsat_core::UnsatCoreLocalization;

/// Tracks blame frequency of axioms across unsat core observations.
///
/// Each call to `observe_core` accumulates a size-normalized blame weight for
/// every axiom in the core's `semantic_trace`, and tracks co-occurrence.
/// The frequency of an axiom is its normalized blame weight divided by the
/// total number of observed cores.
#[derive(Debug, Clone, Default)]
pub struct AxiomImportanceTracker {
    /// Tracks the size-normalized blame weight for each axiom.
    blame_count: HashMap<String, f64>,
    /// Tracks size-normalized co-occurrence weights for pairs of axioms.
    /// The keys are always sorted lexicographically to ensure (A, B) == (B, A).
    co_occurrence: HashMap<(String, String), f64>,
    /// Total number of cores observed.
    total_cores: usize,
}

impl AxiomImportanceTracker {
    pub fn new() -> Self {
        Self::default()
    }

    /// Record a detected unsat core. Increments normalized blame for each semantic label
    /// and tracks co-occurrence of labels within the core.
    pub fn observe_core(&mut self, core: &UnsatCoreLocalization) {
        if core.semantic_trace.is_empty() {
            return;
        }

        self.total_cores += 1;
        let weight = 1.0 / core.semantic_trace.len() as f64;

        for label in &core.semantic_trace {
            *self.blame_count.entry(label.clone()).or_insert(0.0) += weight;
        }

        // Track co-occurrences
        for i in 0..core.semantic_trace.len() {
            for j in (i + 1)..core.semantic_trace.len() {
                let mut a = core.semantic_trace[i].clone();
                let mut b = core.semantic_trace[j].clone();
                if a > b {
                    std::mem::swap(&mut a, &mut b);
                }
                *self.co_occurrence.entry((a, b)).or_insert(0.0) += weight;
            }
        }
    }

    /// Total number of cores observed.
    pub fn total_cores(&self) -> usize {
        self.total_cores
    }

    /// Normalized blame frequency of a specific axiom: [0.0, 1.0].
    ///
    /// Returns 0.0 if the axiom has never been blamed or no cores observed.
    pub fn blame_frequency(&self, label: &str) -> f64 {
        let count = self.blame_count.get(label).copied().unwrap_or(0.0);
        count / self.total_cores.max(1) as f64
    }

    /// Raw accumulated blame weight for a specific axiom.
    pub fn blame_weight(&self, label: &str) -> f64 {
        self.blame_count.get(label).copied().unwrap_or(0.0)
    }

    /// Normalized co-occurrence frequency of two axioms: [0.0, 1.0].
    pub fn co_occurrence_frequency(&self, label_a: &str, label_b: &str) -> f64 {
        let (a, b) = if label_a <= label_b {
            (label_a, label_b)
        } else {
            (label_b, label_a)
        };
        let count = self
            .co_occurrence
            .get(&(a.to_string(), b.to_string()))
            .copied()
            .unwrap_or(0.0);
        count / self.total_cores.max(1) as f64
    }

    /// Top N most frequently blamed axioms, sorted descending by blame frequency.
    ///
    /// **WARNING**: These values MUST NOT be used as acceptance scores.
    /// They are strictly for diagnostic and policy guidance (e.g., mutation).
    #[must_use]
    pub fn top_blamed(&self, n: usize) -> Vec<(String, f64)> {
        let mut scores: Vec<_> = self
            .blame_count
            .iter()
            .map(|(k, &v)| (k.clone(), v / self.total_cores.max(1) as f64))
            .collect();
        scores.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));
        scores.into_iter().take(n).collect()
    }

    /// Set of axioms whose blame frequency exceeds the threshold.
    ///
    /// **WARNING**: These values MUST NOT be used as acceptance scores.
    /// They are strictly for diagnostic and policy guidance.
    pub fn high_frequency_axioms(&self, threshold: f64) -> HashSet<String> {
        self.blame_count
            .iter()
            .filter_map(|(k, &v)| {
                if v / self.total_cores.max(1) as f64 >= threshold {
                    Some(k.clone())
                } else {
                    None
                }
            })
            .collect()
    }

    /// All axioms that have been blamed at least once.
    pub fn all_blamed_axioms(&self) -> Vec<String> {
        self.blame_count.keys().cloned().collect()
    }

    /// Reset all state.
    pub fn reset(&mut self) {
        self.blame_count.clear();
        self.co_occurrence.clear();
        self.total_cores = 0;
    }
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    fn make_core(labels: &[&str]) -> UnsatCoreLocalization {
        UnsatCoreLocalization {
            core_indices: (0..labels.len()).collect(),
            semantic_trace: labels.iter().map(|s| s.to_string()).collect(),
        }
    }

    #[test]
    fn test_single_core_observation() {
        let mut tracker = AxiomImportanceTracker::new();
        let core = make_core(&["axiom_a", "axiom_b"]);
        tracker.observe_core(&core);

        assert_eq!(tracker.total_cores(), 1);
        assert!((tracker.blame_frequency("axiom_a") - 0.5).abs() < 1e-12);
        assert!((tracker.blame_frequency("axiom_b") - 0.5).abs() < 1e-12);
        assert!((tracker.blame_frequency("axiom_c") - 0.0).abs() < 1e-12);

        assert!((tracker.co_occurrence_frequency("axiom_a", "axiom_b") - 0.5).abs() < 1e-12);
    }

    #[test]
    fn test_multiple_core_observations() {
        let mut tracker = AxiomImportanceTracker::new();
        tracker.observe_core(&make_core(&["axiom_a", "axiom_b"])); // weight 0.5
        tracker.observe_core(&make_core(&["axiom_a", "axiom_c"])); // weight 0.5
        tracker.observe_core(&make_core(&["axiom_a"])); // weight 1.0

        assert_eq!(tracker.total_cores(), 3);
        assert!((tracker.blame_frequency("axiom_a") - 2.0 / 3.0).abs() < 1e-12);
        assert!((tracker.blame_frequency("axiom_b") - 0.5 / 3.0).abs() < 1e-12);
        assert!((tracker.blame_frequency("axiom_c") - 0.5 / 3.0).abs() < 1e-12);

        assert!((tracker.co_occurrence_frequency("axiom_a", "axiom_b") - 0.5 / 3.0).abs() < 1e-12);
        assert!((tracker.co_occurrence_frequency("axiom_b", "axiom_c") - 0.0).abs() < 1e-12);
    }

    #[test]
    fn test_top_blamed_ordering() {
        let mut tracker = AxiomImportanceTracker::new();
        tracker.observe_core(&make_core(&["a", "b"])); // weight 0.5
        tracker.observe_core(&make_core(&["a"])); // weight 1.0

        let top = tracker.top_blamed(2);
        assert_eq!(top[0].0, "a");
        assert!((top[0].1 - 0.75).abs() < 1e-12);
    }

    #[test]
    fn test_high_frequency_axioms_threshold() {
        let mut tracker = AxiomImportanceTracker::new();
        tracker.observe_core(&make_core(&["a", "b"])); // 0.5
        tracker.observe_core(&make_core(&["a"])); // 1.0

        let fragile = tracker.high_frequency_axioms(0.70);
        assert!(fragile.contains("a"));
        assert!(!fragile.contains("b"));
    }

    #[test]
    fn test_reset() {
        let mut tracker = AxiomImportanceTracker::new();
        tracker.observe_core(&make_core(&["a", "b"]));
        assert_eq!(tracker.total_cores(), 1);

        tracker.reset();
        assert_eq!(tracker.total_cores(), 0);
        assert!((tracker.blame_frequency("a") - 0.0).abs() < 1e-12);
        assert!((tracker.co_occurrence_frequency("a", "b") - 0.0).abs() < 1e-12);
    }

    #[test]
    fn test_empty_importance() {
        let tracker = AxiomImportanceTracker::new();
        assert_eq!(tracker.total_cores(), 0);
        assert!((tracker.blame_frequency("anything") - 0.0).abs() < 1e-12);
    }
}
