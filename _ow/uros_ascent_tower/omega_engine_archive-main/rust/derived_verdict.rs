// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_32__derived_verdict.rs bytes=9137 sha256=32e923c92d02d9b1bcff95929ed997a2b4d3578aca1385e9cfe1c779b07ce685
//! --- yaml
//! title: derived_verdict
//! file_name: derived_verdict.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l084/derived_verdict.rs
//! lambda: L084
//! tower_address: ascent/lambdas/l084/derived_verdict.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 1b554385f1f15c2b74193ca8f7ca1421bdc64f53f54158b9fc603fd2453d133a
//! version: 1
//! ---
//!
//! # Derived Verdict — Enriched verdict preserving homological structure
//!
//! Does not collapse to the 4-symbol OmegaVerdict; keeps graded Betti numbers,
//! Euler sign, H² obstruction, and optional spectral page data. `decategorify()`
//! recovers the aggressive boundary projection fоr backward compatibility.

use crate::ascent::lambdas::l096::heyting::HeytingValue;
use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;
use std::collections::BTreeMap;

// ============================================================================
// SpectralSnapshot
// ============================================================================

/// Serializable summary of a spectral sequence page (e.g. E_1): bidegree (p, q) → rank.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SpectralSnapshot {
    /// (p, q) → rank. Sparse; only non-zero entries.
    pub bidegree_rank: BTreeMap<(i32, i32), usize>,
}

impl SpectralSnapshot {
    pub fn new() -> Self {
        Self {
            bidegree_rank: BTreeMap::new(),
        }
    }

    pub fn with_entry(mut self, p: i32, q: i32, rank: usize) -> Self {
        if rank > 0 {
            self.bidegree_rank.insert((p, q), rank);
        }
        self
    }
}

// ============================================================================
// DerivedVerdict
// ============================================================================

/// Enriched verdict that preserves graded homology instead of collapsing to 4 symbols.
///
/// - `graded_betti`: (even, odd) Betti numbers per degree (H_0, H_1, ...).
/// - `euler_sign`: Euler characteristic of the fermionic complex.
/// - `h2_obstruction`: dim H² (higher obstruction).
/// - `n_frustrated_cycles`: cycles carrying non-trivial Z₂ phase.
/// - `n_total_cycles`: total independent cycles (dim H¹).
/// - `decategorify()`: recover OmegaVerdict (Diamond/Coal/Goo/Void) from global_truth + cocycle.
#[derive(Clone, Debug)]
pub struct DerivedVerdict {
    /// Graded Betti numbers by degree: index 0 = H_0 (even, odd), index 1 = H_1, etc.
    pub graded_betti: Vec<(usize, usize)>,
    /// Euler characteristic of the fermionic complex (sign-weighted).
    pub euler_sign: i64,
    /// dim H² (higher obstruction layer).
    pub h2_obstruction: usize,
    /// Number of independent cycles with non-trivial Z₂ phase.
    pub n_frustrated_cycles: usize,
    /// Total number of independent H¹ cycles.
    pub n_total_cycles: usize,
    /// Optional E_1 (or other) spectral page snapshot.
    pub spectral_page: Option<SpectralSnapshot>,
    /// Free-fermion partition function Z_free (when weighted complex available).
    pub z_free: Option<f64>,
    /// η-invariant: spectral asymmetry of K (when available).
    pub eta_invariant: Option<i32>,
    /// Number of topologically protected zero modes (when available).
    pub n_zero_modes: Option<usize>,
    /// Interaction correction Z_exact / Z_free (when available).
    pub interaction_ratio: Option<f64>,
    /// Cached fоr decategorify: was the cocycle trivial (H¹ = 0)?
    cocycle_trivial: bool,
    /// Cached fоr decategorify: global Heyting value (Top/Bot/Many).
    global_truth: HeytingValue,
}

impl DerivedVerdict {
    pub fn new(
        graded_betti: Vec<(usize, usize)>,
        euler_sign: i64,
        h2_obstruction: usize,
        n_frustrated_cycles: usize,
        n_total_cycles: usize,
        spectral_page: Option<SpectralSnapshot>,
        cocycle_trivial: bool,
        global_truth: HeytingValue,
    ) -> Self {
        Self::new_with_physical(
            graded_betti,
            euler_sign,
            h2_obstruction,
            n_frustrated_cycles,
            n_total_cycles,
            spectral_page,
            None,
            None,
            None,
            None,
            cocycle_trivial,
            global_truth,
        )
    }

    /// Constructor including optional physical invariants (Z_free, η, zero modes, interaction ratio).
    pub fn new_with_physical(
        graded_betti: Vec<(usize, usize)>,
        euler_sign: i64,
        h2_obstruction: usize,
        n_frustrated_cycles: usize,
        n_total_cycles: usize,
        spectral_page: Option<SpectralSnapshot>,
        z_free: Option<f64>,
        eta_invariant: Option<i32>,
        n_zero_modes: Option<usize>,
        interaction_ratio: Option<f64>,
        cocycle_trivial: bool,
        global_truth: HeytingValue,
    ) -> Self {
        Self {
            graded_betti,
            euler_sign,
            h2_obstruction,
            n_frustrated_cycles,
            n_total_cycles,
            spectral_page,
            z_free,
            eta_invariant,
            n_zero_modes,
            interaction_ratio,
            cocycle_trivial,
            global_truth,
        }
    }

    /// Recover the 4-symbol boundary verdict (backward compatibility).
    pub fn decategorify(&self) -> OmegaVerdict {
        match self.global_truth {
            HeytingValue::Bot => OmegaVerdict::Void,
            HeytingValue::Many => OmegaVerdict::Goo,
            HeytingValue::Top => {
                if self.cocycle_trivial {
                    OmegaVerdict::Diamond
                } else {
                    OmegaVerdict::Coal
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_decategorify_diamond() {
        let verdict = DerivedVerdict::new(
            vec![(1, 0)],
            1,
            0,
            0,
            0,
            None,
            true,              // cocycle trivial
            HeytingValue::Top, // global truth = top
        );
        assert_eq!(verdict.decategorify(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_decategorify_coal() {
        let verdict = DerivedVerdict::new(
            vec![(1, 1)],
            0,
            0,
            1,
            1,
            None,
            false, // cocycle NOT trivial
            HeytingValue::Top,
        );
        assert_eq!(verdict.decategorify(), OmegaVerdict::Coal);
    }

    #[test]
    fn test_decategorify_goo() {
        let verdict = DerivedVerdict::new(vec![], 0, 0, 0, 0, None, true, HeytingValue::Many);
        assert_eq!(verdict.decategorify(), OmegaVerdict::Goo);
    }

    #[test]
    fn test_decategorify_void() {
        let verdict = DerivedVerdict::new(vec![], 0, 0, 0, 0, None, true, HeytingValue::Bot);
        assert_eq!(verdict.decategorify(), OmegaVerdict::Void);
    }

    #[test]
    fn test_spectral_snapshot_empty() {
        let snap = SpectralSnapshot::new();
        assert!(snap.bidegree_rank.is_empty());
    }

    #[test]
    fn test_spectral_snapshot_with_entries() {
        let snap = SpectralSnapshot::new()
            .with_entry(0, 0, 1)
            .with_entry(1, 0, 2)
            .with_entry(0, 1, 0); // zero rank should not be stored

        assert_eq!(snap.bidegree_rank.len(), 2);
        assert_eq!(snap.bidegree_rank[&(0, 0)], 1);
        assert_eq!(snap.bidegree_rank[&(1, 0)], 2);
        assert!(!snap.bidegree_rank.contains_key(&(0, 1)));
    }

    #[test]
    fn test_derived_verdict_with_physical_invariants() {
        let verdict = DerivedVerdict::new_with_physical(
            vec![(2, 1), (0, 1)],
            1,
            1,
            1,
            2,
            None,
            Some(3.14), // z_free
            Some(-1),   // eta_invariant
            Some(2),    // n_zero_modes
            Some(0.95), // interaction_ratio
            false,
            HeytingValue::Top,
        );
        assert_eq!(verdict.z_free, Some(3.14));
        assert_eq!(verdict.eta_invariant, Some(-1));
        assert_eq!(verdict.n_zero_modes, Some(2));
        assert_eq!(verdict.interaction_ratio, Some(0.95));
        assert_eq!(verdict.decategorify(), OmegaVerdict::Coal);
    }

    #[test]
    fn test_derived_verdict_preserves_betti() {
        let verdict = DerivedVerdict::new(
            vec![(3, 0), (1, 2), (0, 1)],
            0,
            1,
            2,
            3,
            None,
            true,
            HeytingValue::Top,
        );
        assert_eq!(verdict.graded_betti.len(), 3);
        assert_eq!(verdict.graded_betti[0], (3, 0));
        assert_eq!(verdict.h2_obstruction, 1);
        assert_eq!(verdict.n_frustrated_cycles, 2);
        assert_eq!(verdict.n_total_cycles, 3);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_32__derived_verdict.rs
// --- begin source: omega_engine_v0/derived_verdict.rs bytes=5692 sha256=cc8916022a834894751485462b226190649dc93f4186dc4525d070a013919e79
//! --- yaml
//! title: derived_verdict
//! file_name: derived_verdict.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/derived_verdict.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//!
//! # Derived Verdict — Enriched verdict preserving homological structure
//!
//! Does not collapse to the 4-symbol OmegaVerdict; keeps graded Betti numbers,
//! Euler sign, H² obstruction, and optional spectral page data. `decategorify()`
//! recovers the aggressive boundary projection for backward compatibility.

use super::anomalon::OmegaVerdict;
use super::heyting::HeytingValue;
use std::collections::BTreeMap;

// ============================================================================
// SpectralSnapshot
// ============================================================================

/// Serializable summary of a spectral sequence page (e.g. E_1): bidegree (p, q) → rank.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SpectralSnapshot {
    /// (p, q) → rank. Sparse; only non-zero entries.
    pub bidegree_rank: BTreeMap<(i32, i32), usize>,
}

impl SpectralSnapshot {
    pub fn new() -> Self {
        Self {
            bidegree_rank: BTreeMap::new(),
        }
    }

    pub fn with_entry(mut self, p: i32, q: i32, rank: usize) -> Self {
        if rank > 0 {
            self.bidegree_rank.insert((p, q), rank);
        }
        self
    }
}

// ============================================================================
// DerivedVerdict
// ============================================================================

/// Enriched verdict that preserves graded homology instead of collapsing to 4 symbols.
///
/// - `graded_betti`: (even, odd) Betti numbers per degree (H_0, H_1, ...).
/// - `euler_sign`: Euler characteristic of the fermionic complex.
/// - `h2_obstruction`: dim H² (higher obstruction).
/// - `n_frustrated_cycles`: cycles carrying non-trivial Z₂ phase.
/// - `n_total_cycles`: total independent cycles (dim H¹).
/// - `decategorify()`: recover OmegaVerdict (Diamond/Coal/Goo/Void) from global_truth + cocycle.
#[derive(Clone, Debug)]
pub struct DerivedVerdict {
    /// Graded Betti numbers by degree: index 0 = H_0 (even, odd), index 1 = H_1, etc.
    pub graded_betti: Vec<(usize, usize)>,
    /// Euler characteristic of the fermionic complex (sign-weighted).
    pub euler_sign: i64,
    /// dim H² (higher obstruction layer).
    pub h2_obstruction: usize,
    /// Number of independent cycles with non-trivial Z₂ phase.
    pub n_frustrated_cycles: usize,
    /// Total number of independent H¹ cycles.
    pub n_total_cycles: usize,
    /// Optional E_1 (or other) spectral page snapshot.
    pub spectral_page: Option<SpectralSnapshot>,
    /// Free-fermion partition function Z_free (when weighted complex available).
    pub z_free: Option<f64>,
    /// η-invariant: spectral asymmetry of K (when available).
    pub eta_invariant: Option<i32>,
    /// Number of topologically protected zero modes (when available).
    pub n_zero_modes: Option<usize>,
    /// Interaction correction Z_exact / Z_free (when available).
    pub interaction_ratio: Option<f64>,
    /// Cached for decategorify: was the cocycle trivial (H¹ = 0)?
    cocycle_trivial: bool,
    /// Cached for decategorify: global Heyting value (Top/Bot/Many).
    global_truth: HeytingValue,
}

impl DerivedVerdict {
    pub fn new(
        graded_betti: Vec<(usize, usize)>,
        euler_sign: i64,
        h2_obstruction: usize,
        n_frustrated_cycles: usize,
        n_total_cycles: usize,
        spectral_page: Option<SpectralSnapshot>,
        cocycle_trivial: bool,
        global_truth: HeytingValue,
    ) -> Self {
        Self::new_with_physical(
            graded_betti,
            euler_sign,
            h2_obstruction,
            n_frustrated_cycles,
            n_total_cycles,
            spectral_page,
            None,
            None,
            None,
            None,
            cocycle_trivial,
            global_truth,
        )
    }

    /// Constructor including optional physical invariants (Z_free, η, zero modes, interaction ratio).
    pub fn new_with_physical(
        graded_betti: Vec<(usize, usize)>,
        euler_sign: i64,
        h2_obstruction: usize,
        n_frustrated_cycles: usize,
        n_total_cycles: usize,
        spectral_page: Option<SpectralSnapshot>,
        z_free: Option<f64>,
        eta_invariant: Option<i32>,
        n_zero_modes: Option<usize>,
        interaction_ratio: Option<f64>,
        cocycle_trivial: bool,
        global_truth: HeytingValue,
    ) -> Self {
        Self {
            graded_betti,
            euler_sign,
            h2_obstruction,
            n_frustrated_cycles,
            n_total_cycles,
            spectral_page,
            z_free,
            eta_invariant,
            n_zero_modes,
            interaction_ratio,
            cocycle_trivial,
            global_truth,
        }
    }

    /// Recover the 4-symbol boundary verdict (backward compatibility).
    pub fn decategorify(&self) -> OmegaVerdict {
        match self.global_truth {
            HeytingValue::Bot => OmegaVerdict::Void,
            HeytingValue::Many => OmegaVerdict::Goo,
            HeytingValue::Top => {
                if self.cocycle_trivial {
                    OmegaVerdict::Diamond
                } else {
                    OmegaVerdict::Coal
                }
            }
        }
    }
}
// --- end source: omega_engine_v0/derived_verdict.rs
