use rayon::prelude::*;
use std::sync::Mutex;

/// A candidate for iterative optimization via Phi descent.
/// The goal is to minimize `phi`, a structural cost (e.g., Hodge-Cech energy).
///
/// SAFETY CONTRACT:
/// Candidate mutations must be state-isolated.
/// No shared mutable graph/cache unless internally synchronized.
pub trait PhiDescentCandidate {
    /// Estimate the improvement (delta_phi = phi_old - phi_new_est) from this mutation.
    /// Should be fast. Larger values are better.
    fn estimate_delta_phi(&self) -> f64;

    /// Attempt to apply the mutation.
    /// Returns `false` if the mutation is logically invalid or blocked.
    fn apply(&mut self) -> bool;

    /// Recompute the exact `phi` value after mutation (e.g., via Warm-Started Constraint Propagation).
    /// This may involve expensive structural analysis.
    /// Post-condition: current state reflects this `phi` value.
    fn recompute_phi_exact(&mut self) -> f64;

    /// Undo the last mutation. Must restore state such that `phi` returns to previous value.
    /// Called when exact evaluation fails to meet descent criterion.
    fn rollback(&mut self);

    /// Current exact `phi` value (before any mutation).
    fn current_phi(&self) -> f64;
}

/// Parallel, beam-pruned Phi descent search operator.
pub struct PhiDescentBeamSearch;

impl PhiDescentBeamSearch {
    /// Perform beam search with:
    /// - Estimation-based sorting
    /// - Beam pruning (top k)
    /// - Parallel exact evaluation
    /// - Strict descent enforcement
    ///
    /// # Arguments
    /// - `candidates`: mutable list of candidates (will be sorted)
    /// - `eps`: minimum required improvement (phi_after < phi_before - eps)
    /// - `beam_width`: maximum number of top candidates to evaluate exactly
    ///
    /// # Returns
    /// Number of successfully applied mutations.
    pub fn search<T: PhiDescentCandidate + Send>(
        candidates: &mut [T],
        eps: f64,
        beam_width: usize,
    ) -> usize {
        // Sort by estimated improvement (descending)
        candidates.sort_by(|a, b| {
            let da = a.estimate_delta_phi();
            let db = b.estimate_delta_phi();
            db.total_cmp(&da)
        });

        // Prune to beam: only consider top `beam_width` candidates
        let end = beam_width.min(candidates.len());
        let beam = &mut candidates[..end];

        // Shared success counter
        let successful_applies = Mutex::new(0usize);

        // Parallel exact evaluation and descent check
        beam.par_iter_mut().for_each(|candidate| {
            let phi_before = candidate.current_phi();

            if !phi_before.is_finite() {
                return;
            }

            // Step 1: Tentatively apply mutation
            if !candidate.apply() {
                return; // Invalid mutation
            }

            // Step 2: Recompute exact phi (possibly expensive)
            let phi_after = candidate.recompute_phi_exact();

            if !phi_after.is_finite() {
                candidate.rollback();
                debug_assert!(
                    (candidate.current_phi() - phi_before).abs() < eps.max(1e-12),
                    "rollback failed to restore phi"
                );
                return;
            }

            // Step 3: Check strict descent
            if phi_after < phi_before - eps {
                // Success: leave applied
                let mut count = successful_applies.lock().unwrap();
                *count += 1;
            } else {
                // Roll back if no sufficient gain
                candidate.rollback();
                debug_assert!(
                    (candidate.current_phi() - phi_before).abs() < eps.max(1e-12),
                    "rollback failed to restore phi"
                );
            }
        });

        successful_applies.into_inner().unwrap()
    }
}
