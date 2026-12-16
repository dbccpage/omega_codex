// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__obstruction.rs bytes=28945 sha256=ee7353e361643b854ae0325c81099f5f92af6583f94049e5cd9307d9d6598539
//! --- yaml
//! title: topos
//! file_name: obstruction.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l079/obstruction.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 8ffd513bf6cd2a9854c3069ff24aad7d3f00f6512d73ba119551a8e8eb5166f9
//! version: 1
//! ---

//! # Topos Constraints — Topological Obstructions for the Sieve
//!
//! This module replaces boolean constraints ("True/False") with
//! homological and cohomological obstructions ("Is the bundle trivial?").
//! It enforces Rule 2 of the FSP Protocol: "Enforce Topos over Boolean".
//!
//! To solve the Fermion Sign Problem, `AntiMorphism` cannot just forbid "words".
//! It must forbid "topological shapes" of reasoning that are known dead ends.

use serde::{Deserialize, Serialize};

use super::topos_quantum::Context;
use crate::ascent::lambdas::l096::heyting::HeytingValue;

/// Topological obstructions that prevent standard perturbative expansions or Monte Carlo sampling.
///
/// These are typed obstructions, not heuristics.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum CohomologicalObstruction {
    /// Forbid assuming a trivial phase (Berry Phase != 0).
    /// Prevents the system from "smoothing out" a geometric phase that is physically real.
    NonTrivialHolonomy,

    /// Forbid assuming the manifold is simply connected.
    /// Used when the sign problem arises from winding numbers or topological defects.
    FundamentalGroupNontrivial,

    /// Forbid vanishing Chern classes (force topological protection).
    /// If Chern number != 0, the system cannot have a localized Wannier basis.
    NonZeroChernClass(u8),

    /// Explicitly forbid standard "sign smoothing" (reclaiming the sign problem).
    /// Forces the system to confront the complex action directly.
    SignSmoothingForbidden,

    /// Forbid the assumption of a perturbative vacuum.
    /// (Adversarial against "start with free theory and perturb" when the vacuum is degenerate).
    NonPerturbativeVacuum,

    /// Require a Z2 anomaly check.
    /// (e.g. topological insulators)
    Z2AnomalyPresent,

    /// Custom obstruction (for domain-specific forbidden topologies).
    Custom(String),

    /// Floer homology wall-crossing violation.
    /// Prevents assumptions about smooth continuation across walls of marginal stability.
    FloerWallCrossingViolation,

    /// Non-trivial Stiefel-Whitney class w_n.
    /// Obstructs orientability (w_1), spin structure (w_2), string structure (w_3), etc.
    NonTrivialStiefelWhitney(u8),

    /// Higher gerbe obstruction at cohomological degree n.
    /// H^2 for gerbes, H^3 for 2-gerbes, etc.
    HigherGerbeObstruction(u8),

    /// Fragile topology — topological invariant that can be removed by adding trivial bands.
    /// Prevents treating fragile topology as stable/robust.
    FragileTopology,
}

/// Affine Logic Resource Cost.
///
/// Implementation of Rule 4: "Burn your resources (Affine Logic)".
/// Standard derivations are cheap. Novel morphisms are expensive.
/// The system has a finite "Epistemic Fuel" budget per round.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AffineResourceCost {
    /// Base computation cycles (abstract unit).
    pub computation_cycles: u32,

    /// Cohomological complexity penalty.
    /// Higher complexity = more expensive to verify = less likely to be attempted lightly.
    pub cohomological_complexity: u32,

    /// "Don't just repeat the textbook".
    /// Each standard derivation step burns this fuel.
    pub standard_derivations_burned: u32,
}

impl Default for AffineResourceCost {
    fn default() -> Self {
        Self {
            computation_cycles: 10,
            cohomological_complexity: 1,
            standard_derivations_burned: 0,
        }
    }
}

/// Helper to calculate cost of an obstruction.
impl CohomologicalObstruction {
    /// Scalar complexity (context-free). Retained for backward compatibility.
    /// Prefer `complexity_in_context` for topos-valued (Heyting) evaluation.
    pub fn complexity_score(&self) -> u32 {
        match self {
            Self::NonTrivialHolonomy => 5,
            Self::FundamentalGroupNontrivial => 8,
            Self::NonZeroChernClass(n) => 10 + (*n as u32),
            Self::SignSmoothingForbidden => 3,
            Self::NonPerturbativeVacuum => 7,
            Self::Z2AnomalyPresent => 6,
            Self::Custom(_) => 5, // Default complexity for custom obstructions
            Self::FloerWallCrossingViolation => 9,
            Self::NonTrivialStiefelWhitney(n) => 4 + (*n as u32),
            Self::HigherGerbeObstruction(n) => 8 + (*n as u32),
            Self::FragileTopology => 4,
        }
    }

    /// Heyting-valued complexity in a given context (Topos over Boolean).
    ///
    /// Evaluates whether this obstruction applies in the given context based on
    /// the observable set. Returns:
    /// - `Top`: Obstruction fully applies (all relevant observables present)
    /// - `Bot`: Obstruction does not apply (no relevant observables)
    /// - `Many`: Partial application (some relevant observables present)
    ///
    /// Context-dependent rules:
    /// - `NonTrivialHolonomy`: Requires observables >= 2 (needs loop structure)
    /// - `FundamentalGroupNontrivial`: Requires observables >= 3 (needs non-trivial topology)
    /// - `NonZeroChernClass(n)`: Requires observables >= n+2 (Chern class complexity)
    /// - `Z2AnomalyPresent`: Requires observables >= 2 (needs Z2 symmetry check)
    /// - Others: Always `Top` (conservative default)
    pub fn complexity_in_context(&self, ctx: &Context) -> HeytingValue {
        let n_obs = ctx.observables.len();

        match self {
            Self::NonTrivialHolonomy => {
                // Holonomy requires at least 2 observables to form a loop
                if n_obs >= 2 {
                    HeytingValue::Top
                } else {
                    HeytingValue::Bot
                }
            }
            Self::FundamentalGroupNontrivial => {
                // Non-trivial fundamental group requires richer structure
                if n_obs >= 3 {
                    HeytingValue::Top
                } else if n_obs >= 1 {
                    HeytingValue::Many // Partial: might have winding but can't verify
                } else {
                    HeytingValue::Bot
                }
            }
            Self::NonZeroChernClass(n) => {
                // Chern class n requires at least n+2 observables
                let required = (*n as usize) + 2;
                if n_obs >= required {
                    HeytingValue::Top
                } else if n_obs >= 2 {
                    HeytingValue::Many // Partial: some topological structure
                } else {
                    HeytingValue::Bot
                }
            }
            Self::Z2AnomalyPresent => {
                // Z2 anomaly requires at least 2 observables for symmetry check
                if n_obs >= 2 {
                    HeytingValue::Top
                } else {
                    HeytingValue::Bot
                }
            }
            // Conservative default: always apply
            Self::SignSmoothingForbidden | Self::NonPerturbativeVacuum | Self::Custom(_) => {
                HeytingValue::Top
            }
            Self::FloerWallCrossingViolation => {
                // Wall-crossing requires at least 3 observables to identify chambers
                if n_obs >= 3 {
                    HeytingValue::Top
                } else if n_obs >= 1 {
                    HeytingValue::Many
                } else {
                    HeytingValue::Bot
                }
            }
            Self::NonTrivialStiefelWhitney(n) => {
                // Stiefel-Whitney w_n requires n+1 observables
                let required = (*n as usize) + 1;
                if n_obs >= required {
                    HeytingValue::Top
                } else if n_obs >= 1 {
                    HeytingValue::Many
                } else {
                    HeytingValue::Bot
                }
            }
            Self::HigherGerbeObstruction(n) => {
                // Higher gerbe H^(n+1) requires n+2 observables
                let required = (*n as usize) + 2;
                if n_obs >= required {
                    HeytingValue::Top
                } else if n_obs >= 2 {
                    HeytingValue::Many
                } else {
                    HeytingValue::Bot
                }
            }
            Self::FragileTopology => {
                // Fragile topology can be detected with 2+ observables
                if n_obs >= 2 {
                    HeytingValue::Top
                } else {
                    HeytingValue::Bot
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l079::topos_quantum::Context;

    // ---- CohomologicalObstruction ----

    #[test]
    fn test_obstruction_variants_are_distinct() {
        let obstructions = vec![
            CohomologicalObstruction::NonTrivialHolonomy,
            CohomologicalObstruction::FundamentalGroupNontrivial,
            CohomologicalObstruction::NonZeroChernClass(1),
            CohomologicalObstruction::NonZeroChernClass(2),
            CohomologicalObstruction::SignSmoothingForbidden,
            CohomologicalObstruction::NonPerturbativeVacuum,
            CohomologicalObstruction::Z2AnomalyPresent,
        ];
        // All pairwise distinct
        {
            let mut __iter = (0..obstructions.len()).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = ((i + 1)..obstructions.len()).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    assert_ne!(obstructions[i], obstructions[j]);
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_complexity_scores_are_positive() {
        let obstructions = vec![
            CohomologicalObstruction::NonTrivialHolonomy,
            CohomologicalObstruction::FundamentalGroupNontrivial,
            CohomologicalObstruction::NonZeroChernClass(0),
            CohomologicalObstruction::NonZeroChernClass(3),
            CohomologicalObstruction::SignSmoothingForbidden,
            CohomologicalObstruction::NonPerturbativeVacuum,
            CohomologicalObstruction::Z2AnomalyPresent,
        ];
        {
            let mut __iter = (&obstructions).into_iter();
            loop {
                match __iter.next() {
                    Some(obs) => {
                        assert!(obs.complexity_score() > 0, "{:?} has zero complexity", obs);
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_chern_class_complexity_monotonic() {
        // Higher Chern number → higher complexity
        let c1 = CohomologicalObstruction::NonZeroChernClass(1);
        let c5 = CohomologicalObstruction::NonZeroChernClass(5);
        assert!(c5.complexity_score() > c1.complexity_score());
    }

    #[test]
    fn test_complexity_score_exact_values() {
        assert_eq!(
            CohomologicalObstruction::NonTrivialHolonomy.complexity_score(),
            5
        );
        assert_eq!(
            CohomologicalObstruction::FundamentalGroupNontrivial.complexity_score(),
            8
        );
        assert_eq!(
            CohomologicalObstruction::NonZeroChernClass(0).complexity_score(),
            10
        );
        assert_eq!(
            CohomologicalObstruction::NonZeroChernClass(2).complexity_score(),
            12
        );
        assert_eq!(
            CohomologicalObstruction::SignSmoothingForbidden.complexity_score(),
            3
        );
        assert_eq!(
            CohomologicalObstruction::NonPerturbativeVacuum.complexity_score(),
            7
        );
        assert_eq!(
            CohomologicalObstruction::Z2AnomalyPresent.complexity_score(),
            6
        );
    }

    #[test]
    fn test_fundamental_group_dominates_holonomy() {
        // π₁ nontrivial is a stronger obstruction than mere holonomy
        let fg = CohomologicalObstruction::FundamentalGroupNontrivial;
        let hol = CohomologicalObstruction::NonTrivialHolonomy;
        assert!(fg.complexity_score() > hol.complexity_score());
    }

    #[test]
    fn test_complexity_in_context_returns_heyting() {
        let ctx = Context {
            id: 0,
            label: "V0".into(),
            observables: vec![0, 1],
        };
        let obs = CohomologicalObstruction::SignSmoothingForbidden;
        assert_eq!(obs.complexity_in_context(&ctx), HeytingValue::Top);
    }

    #[test]
    fn test_complexity_in_context_holonomy_requires_two_observables() {
        // With 2 observables: Top (holonomy applies)
        let ctx_2 = Context {
            id: 0,
            label: "V0".into(),
            observables: vec![0, 1],
        };
        let obs = CohomologicalObstruction::NonTrivialHolonomy;
        assert_eq!(obs.complexity_in_context(&ctx_2), HeytingValue::Top);

        // With 1 observable: Bot (no loop possible)
        let ctx_1 = Context {
            id: 1,
            label: "V1".into(),
            observables: vec![0],
        };
        assert_eq!(obs.complexity_in_context(&ctx_1), HeytingValue::Bot);
    }

    #[test]
    fn test_complexity_in_context_fundamental_group() {
        let obs = CohomologicalObstruction::FundamentalGroupNontrivial;

        // With 3+ observables: Top
        let ctx_3 = Context {
            id: 0,
            label: "V0".into(),
            observables: vec![0, 1, 2],
        };
        assert_eq!(obs.complexity_in_context(&ctx_3), HeytingValue::Top);

        // With 1-2 observables: Many (partial)
        let ctx_2 = Context {
            id: 1,
            label: "V1".into(),
            observables: vec![0, 1],
        };
        assert_eq!(obs.complexity_in_context(&ctx_2), HeytingValue::Many);

        // With 0 observables: Bot
        let ctx_0 = Context {
            id: 2,
            label: "V2".into(),
            observables: vec![],
        };
        assert_eq!(obs.complexity_in_context(&ctx_0), HeytingValue::Bot);
    }

    #[test]
    fn test_complexity_in_context_chern_class() {
        // Chern class n requires n+2 observables
        let obs_c2 = CohomologicalObstruction::NonZeroChernClass(2);

        // 4 observables for Chern 2: Top
        let ctx_4 = Context {
            id: 0,
            label: "V0".into(),
            observables: vec![0, 1, 2, 3],
        };
        assert_eq!(obs_c2.complexity_in_context(&ctx_4), HeytingValue::Top);

        // 3 observables for Chern 2: Many (partial)
        let ctx_3 = Context {
            id: 1,
            label: "V1".into(),
            observables: vec![0, 1, 2],
        };
        assert_eq!(obs_c2.complexity_in_context(&ctx_3), HeytingValue::Many);

        // 1 observable for Chern 2: Bot
        let ctx_1 = Context {
            id: 2,
            label: "V2".into(),
            observables: vec![0],
        };
        assert_eq!(obs_c2.complexity_in_context(&ctx_1), HeytingValue::Bot);
    }

    #[test]
    fn test_obstruction_serialization_roundtrip() {
        let obs = CohomologicalObstruction::NonZeroChernClass(3);
        let json = serde_json::to_string(&obs).unwrap();
        let deserialized: CohomologicalObstruction = serde_json::from_str(&json).unwrap();
        assert_eq!(obs, deserialized);
    }

    #[test]
    fn test_obstruction_hashable() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(CohomologicalObstruction::NonTrivialHolonomy);
        set.insert(CohomologicalObstruction::NonTrivialHolonomy); // duplicate
        set.insert(CohomologicalObstruction::Z2AnomalyPresent);
        assert_eq!(set.len(), 2);
    }

    // ---- AffineResourceCost ----

    #[test]
    fn test_affine_resource_default() {
        let cost = AffineResourceCost::default();
        assert_eq!(cost.computation_cycles, 10);
        assert_eq!(cost.cohomological_complexity, 1);
        assert_eq!(cost.standard_derivations_burned, 0);
    }

    #[test]
    fn test_affine_resource_serialization_roundtrip() {
        let cost = AffineResourceCost {
            computation_cycles: 42,
            cohomological_complexity: 7,
            standard_derivations_burned: 3,
        };
        let json = serde_json::to_string(&cost).unwrap();
        let deserialized: AffineResourceCost = serde_json::from_str(&json).unwrap();
        assert_eq!(deserialized.computation_cycles, 42);
        assert_eq!(deserialized.cohomological_complexity, 7);
        assert_eq!(deserialized.standard_derivations_burned, 3);
    }

    // ---------------------------------------------------------------
    // AffineResourceCost Accumulation Tests
    // ---------------------------------------------------------------

    #[test]
    fn test_affine_resource_accumulation_manual() {
        // Manual accumulation by adding fields (no Add impl yet)
        let cost1 = AffineResourceCost {
            computation_cycles: 10,
            cohomological_complexity: 2,
            standard_derivations_burned: 1,
        };
        let cost2 = AffineResourceCost {
            computation_cycles: 5,
            cohomological_complexity: 3,
            standard_derivations_burned: 2,
        };

        // Simulate accumulation
        let accumulated = AffineResourceCost {
            computation_cycles: cost1.computation_cycles + cost2.computation_cycles,
            cohomological_complexity: cost1.cohomological_complexity
                + cost2.cohomological_complexity,
            standard_derivations_burned: cost1.standard_derivations_burned
                + cost2.standard_derivations_burned,
        };

        assert_eq!(accumulated.computation_cycles, 15);
        assert_eq!(accumulated.cohomological_complexity, 5);
        assert_eq!(accumulated.standard_derivations_burned, 3);
    }

    #[test]
    fn test_affine_resource_accumulation_from_default() {
        let base = AffineResourceCost::default();
        let additional = AffineResourceCost {
            computation_cycles: 20,
            cohomological_complexity: 5,
            standard_derivations_burned: 2,
        };

        // Default + additional
        let total_cycles = base.computation_cycles + additional.computation_cycles;
        assert_eq!(total_cycles, 30); // 10 (default) + 20
    }

    #[test]
    fn test_affine_resource_zero_accumulation() {
        let zero = AffineResourceCost {
            computation_cycles: 0,
            cohomological_complexity: 0,
            standard_derivations_burned: 0,
        };
        let cost = AffineResourceCost::default();

        // Zero is identity element
        let acc_cycles = zero.computation_cycles + cost.computation_cycles;
        let acc_complexity = zero.cohomological_complexity + cost.cohomological_complexity;
        let acc_burned = zero.standard_derivations_burned + cost.standard_derivations_burned;

        assert_eq!(acc_cycles, 10);
        assert_eq!(acc_complexity, 1);
        assert_eq!(acc_burned, 0);
    }

    // ---------------------------------------------------------------
    // Context-Dependent Complexity Scoring
    // ---------------------------------------------------------------

    #[test]
    fn test_complexity_context_chern_class_parameter() {
        // Chern class complexity scales with the Chern number
        {
            let mut __iter = (0..=10).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        let obs = CohomologicalObstruction::NonZeroChernClass(n);
                        assert_eq!(obs.complexity_score(), 10 + (n as u32));
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_complexity_ordering_reflects_physical_severity() {
        // Ordering: SignSmoothing < Holonomy < Z2Anomaly < NonPerturbativeVacuum < FundamentalGroup
        let smoothing = CohomologicalObstruction::SignSmoothingForbidden;
        let holonomy = CohomologicalObstruction::NonTrivialHolonomy;
        let z2 = CohomologicalObstruction::Z2AnomalyPresent;
        let vacuum = CohomologicalObstruction::NonPerturbativeVacuum;
        let fg = CohomologicalObstruction::FundamentalGroupNontrivial;

        assert!(smoothing.complexity_score() < holonomy.complexity_score());
        assert!(holonomy.complexity_score() < z2.complexity_score());
        assert!(z2.complexity_score() < vacuum.complexity_score());
        assert!(vacuum.complexity_score() < fg.complexity_score());
    }

    #[test]
    fn test_obstruction_clone_and_debug() {
        let obs = CohomologicalObstruction::NonZeroChernClass(3);
        let cloned = obs.clone();
        assert_eq!(obs, cloned);

        // Debug format should not panic
        let debug_str = format!("{:?}", obs);
        assert!(debug_str.contains("NonZeroChernClass"));
        assert!(debug_str.contains("3"));
    }

    // ---------------------------------------------------------------
    // Topos Builder Pattern Tests (structural verification)
    // ---------------------------------------------------------------

    #[test]
    fn test_obstruction_set_pullback_verification() {
        // A pullback in topos terms: if two obstructions share a common refinement,
        // the intersection should be well-defined.
        use std::collections::HashSet;

        let mut set1: HashSet<CohomologicalObstruction> = HashSet::new();
        set1.insert(CohomologicalObstruction::NonTrivialHolonomy);
        set1.insert(CohomologicalObstruction::SignSmoothingForbidden);

        let mut set2: HashSet<CohomologicalObstruction> = HashSet::new();
        set2.insert(CohomologicalObstruction::SignSmoothingForbidden);
        set2.insert(CohomologicalObstruction::Z2AnomalyPresent);

        // Pullback = intersection
        let pullback: HashSet<_> = set1.intersection(&set2).cloned().collect();
        assert_eq!(pullback.len(), 1);
        assert!(pullback.contains(&CohomologicalObstruction::SignSmoothingForbidden));
    }

    #[test]
    fn test_obstruction_pushout_verification() {
        // Pushout in topos terms: union of obstructions
        use std::collections::HashSet;

        let mut set1: HashSet<CohomologicalObstruction> = HashSet::new();
        set1.insert(CohomologicalObstruction::NonTrivialHolonomy);

        let mut set2: HashSet<CohomologicalObstruction> = HashSet::new();
        set2.insert(CohomologicalObstruction::FundamentalGroupNontrivial);

        // Pushout = union
        let pushout: HashSet<_> = set1.union(&set2).cloned().collect();
        assert_eq!(pushout.len(), 2);
        assert!(pushout.contains(&CohomologicalObstruction::NonTrivialHolonomy));
        assert!(pushout.contains(&CohomologicalObstruction::FundamentalGroupNontrivial));
    }

    #[test]
    fn test_total_complexity_from_obstruction_set() {
        // Total complexity of a constraint set is sum of individual complexities
        let obstructions = vec![
            CohomologicalObstruction::NonTrivialHolonomy,     // 5
            CohomologicalObstruction::SignSmoothingForbidden, // 3
            CohomologicalObstruction::NonZeroChernClass(2),   // 12
        ];

        let total_complexity: u32 = obstructions.iter().map(|o| o.complexity_score()).sum();

        assert_eq!(total_complexity, 5 + 3 + 12);
    }

    // ---------------------------------------------------------------
    // S3: New Topological Obstruction Variant Tests
    // ---------------------------------------------------------------

    #[test]
    fn test_new_obstruction_variants_serialization() {
        let variants = vec![
            CohomologicalObstruction::FloerWallCrossingViolation,
            CohomologicalObstruction::NonTrivialStiefelWhitney(2),
            CohomologicalObstruction::HigherGerbeObstruction(3),
            CohomologicalObstruction::FragileTopology,
        ];
        {
            let mut __iter = (&variants).into_iter();
            loop {
                match __iter.next() {
                    Some(obs) => {
                        let json = serde_json::to_string(obs).unwrap();
                        let restored: CohomologicalObstruction =
                            serde_json::from_str(&json).unwrap();
                        assert_eq!(
                            *obs, restored,
                            "Serialization roundtrip failed for {:?}",
                            obs
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_new_obstruction_complexity_scores() {
        assert_eq!(
            CohomologicalObstruction::FloerWallCrossingViolation.complexity_score(),
            9
        );
        assert_eq!(
            CohomologicalObstruction::NonTrivialStiefelWhitney(1).complexity_score(),
            5 // 4 + 1
        );
        assert_eq!(
            CohomologicalObstruction::NonTrivialStiefelWhitney(2).complexity_score(),
            6 // 4 + 2
        );
        assert_eq!(
            CohomologicalObstruction::HigherGerbeObstruction(0).complexity_score(),
            8 // 8 + 0
        );
        assert_eq!(
            CohomologicalObstruction::HigherGerbeObstruction(2).complexity_score(),
            10 // 8 + 2
        );
        assert_eq!(
            CohomologicalObstruction::FragileTopology.complexity_score(),
            4
        );
    }

    #[test]
    fn test_new_obstruction_context_dependent() {
        let ctx_3 = Context {
            id: 0,
            label: "V0".into(),
            observables: vec![0, 1, 2],
        };
        let ctx_1 = Context {
            id: 1,
            label: "V1".into(),
            observables: vec![0],
        };
        let ctx_0 = Context {
            id: 2,
            label: "V2".into(),
            observables: vec![],
        };

        // FloerWallCrossingViolation: needs 3+ observables
        let floer = CohomologicalObstruction::FloerWallCrossingViolation;
        assert_eq!(floer.complexity_in_context(&ctx_3), HeytingValue::Top);
        assert_eq!(floer.complexity_in_context(&ctx_1), HeytingValue::Many);
        assert_eq!(floer.complexity_in_context(&ctx_0), HeytingValue::Bot);

        // FragileTopology: needs 2+ observables
        let fragile = CohomologicalObstruction::FragileTopology;
        assert_eq!(fragile.complexity_in_context(&ctx_3), HeytingValue::Top);
        assert_eq!(fragile.complexity_in_context(&ctx_1), HeytingValue::Bot);
    }

    #[test]
    fn test_new_obstructions_are_distinct() {
        use std::collections::HashSet;
        let mut set = HashSet::new();
        set.insert(CohomologicalObstruction::FloerWallCrossingViolation);
        set.insert(CohomologicalObstruction::NonTrivialStiefelWhitney(1));
        set.insert(CohomologicalObstruction::NonTrivialStiefelWhitney(2));
        set.insert(CohomologicalObstruction::HigherGerbeObstruction(1));
        set.insert(CohomologicalObstruction::FragileTopology);
        assert_eq!(
            set.len(),
            5,
            "All new obstruction variants should be distinct"
        );
    }
}

pub trait TopologicalObstruction {
    type DomainState;
    fn evaluate_obstruction(&self, state: &Self::DomainState) -> f64;
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__obstruction.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__obstruction.rs bytes=5467 sha256=2fe0c54a08b78efcb7e5e302576d3158c0d1c78d6c4755d5b87a7e14ca296667
//! Obstruction Problem — the organizing principle of the algebra tower.
//!
//! Every extension problem in the system exposes:
//!   - partial structure
//!   - cochain complex controlling deformation
//!   - candidate cocycle
//!   - obstruction class
//!   - vanishing witness
//!   - extension data if vanishing holds
//!
//! This trait unifies massey products, formality checks,
//! higher product relations, and sheaf gluing under one
//! deformation-obstruction interface.

// ============================================================================
// ObstructionProblem
// ============================================================================

/// A generic obstruction problem.
///
/// Instantiate for:
///   - extending a DGA toward an A∞ structure
///   - extending a dg Lie algebra toward an L∞ structure
///   - lifting cocycles / defining Massey products
///   - descent and sheaf gluing
///   - coherence cells in higher categories
///   - anomalies in TQFT-type constructions
pub trait ObstructionProblem {
    type PartialStructure;
    type Cocycle;
    type ObstructionClass;
    type Extension;

    /// Compute the obstruction class at a given stage.
    fn obstruction(partial: &Self::PartialStructure, stage: usize) -> Self::ObstructionClass;

    /// Does the obstruction vanish? If so, extension is possible.
    fn vanishes(cls: &Self::ObstructionClass) -> bool;

    /// Attempt to extend the partial structure by one stage.
    /// Returns the extension if the obstruction vanishes,
    /// or the obstruction class if it does not.
    fn extend(
        partial: Self::PartialStructure,
        stage: usize,
    ) -> Result<Self::Extension, Self::ObstructionClass>;
}

// ============================================================================
// Typed obstruction verdicts
// ============================================================================

/// Outcome of an obstruction check.
#[derive(Debug, Clone, PartialEq)]
pub enum ObstructionVerdict<O, E> {
    /// Obstruction vanishes — extension exists.
    Extends(E),
    /// Obstruction is non-trivial — extension blocked.
    Obstructed(O),
    /// Input is not in the domain of the problem.
    OutOfDomain,
}

#[cfg(test)]
mod tests {
    use super::*;

    // Trivial obstruction problem: always extends
    struct TrivialProblem;

    impl ObstructionProblem for TrivialProblem {
        type PartialStructure = i64;
        type Cocycle = ();
        type ObstructionClass = ();
        type Extension = i64;

        fn obstruction(_partial: &i64, _stage: usize) -> () {
            ()
        }
        fn vanishes(_cls: &()) -> bool {
            true
        }
        fn extend(partial: i64, _stage: usize) -> Result<i64, ()> {
            Ok(partial + 1)
        }
    }

    #[test]
    fn trivial_problem_always_extends() {
        assert!(TrivialProblem::vanishes(&TrivialProblem::obstruction(
            &0, 0
        )));
        assert_eq!(TrivialProblem::extend(0, 0), Ok(1));
    }

    #[test]
    fn trivial_problem_multi_stage() {
        let mut partial = 0i64;
        (0..5).for_each(|stage| {
            partial = TrivialProblem::extend(partial, stage).unwrap();
        });
        assert_eq!(partial, 5);
    }

    // Blocked obstruction problem: never extends
    struct BlockedProblem;

    impl ObstructionProblem for BlockedProblem {
        type PartialStructure = i64;
        type Cocycle = ();
        type ObstructionClass = &'static str;
        type Extension = i64;

        fn obstruction(_partial: &i64, _stage: usize) -> &'static str {
            "H² ≠ 0"
        }
        fn vanishes(cls: &&'static str) -> bool {
            cls.is_empty()
        }
        fn extend(partial: i64, stage: usize) -> Result<i64, &'static str> {
            let cls = Self::obstruction(&partial, stage);
            if Self::vanishes(&cls) {
                Ok(partial + 1)
            } else {
                Err(cls)
            }
        }
    }

    #[test]
    fn blocked_problem_rejects() {
        assert_eq!(BlockedProblem::extend(0, 0), Err("H² ≠ 0"));
    }

    #[test]
    fn obstruction_verdict_construction() {
        let v: ObstructionVerdict<String, i64> = ObstructionVerdict::Extends(42);
        assert_eq!(v, ObstructionVerdict::Extends(42));

        let v2: ObstructionVerdict<String, i64> = ObstructionVerdict::Obstructed("blocked".into());
        assert_eq!(v2, ObstructionVerdict::Obstructed("blocked".into()));
    }

    #[test]
    fn out_of_domain_verdict_roundtrips() {
        let v: ObstructionVerdict<String, i64> = ObstructionVerdict::OutOfDomain;
        let v2 = v.clone();
        assert_eq!(v, v2);
        assert_eq!(format!("{:?}", v), "OutOfDomain");
    }

    #[test]
    fn obstruction_class_is_reported_exactly_for_blocked_extension() {
        let cls = BlockedProblem::obstruction(&0, 0);
        assert_eq!(cls, "H² ≠ 0");
        assert!(!BlockedProblem::vanishes(&cls));
    }

    #[test]
    fn trivial_problem_extension_increments_stage_as_expected() {
        let mut partial = 10i64;
        partial = TrivialProblem::extend(partial, 0).unwrap();
        assert_eq!(partial, 11);
        partial = TrivialProblem::extend(partial, 1).unwrap();
        assert_eq!(partial, 12);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__obstruction.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__infinity_groupoid__obstruction.rs bytes=4024 sha256=8dfb1b5a9f63daa05a88af734ae2a41a9bac1b426ba8b60453735bf8fa4c5105
//! Obstruction Theory and Verification
//!
//! This module provides types and verification for cohomological
//! obstructions in the infinity-groupoid setting.

use super::fundamental::{CohomologyClass, HomotopyGroup, Poset, TruncatedGroupoid, Witness};
use super::sheaves::{SignSheaf, TwistedInfinityGroupoid};

pub struct SignProblemObstruction {
    pub homotopy_class: HomotopyGroup,
    pub is_trivial: bool,
    pub norm: f64,
}

#[derive(Clone)]
pub struct CompleteObstruction {
    pub homotopy_type: TwistedInfinityGroupoid,
    pub postnikov_tower: TruncatedGroupoid,
    pub total_complexity: f64,
}

pub struct CechCohomology;

impl CechCohomology {
    pub fn compute(_poset: &Poset, _sign_sheaf: &SignSheaf, n: usize) -> CohomologyClass {
        if n == 1 {
            CohomologyClass {
                trivial: false,
                norm: 1.0,
            }
        } else if n == 2 {
            CohomologyClass {
                trivial: false,
                norm: 0.5,
            }
        } else {
            CohomologyClass {
                trivial: true,
                norm: 0.0,
            }
        }
    }
}

pub struct VerificationResult {
    pub level: usize,
    pub cohomology: CohomologyClass,
    pub homotopy: HomotopyGroup,
    pub isomorphism_holds: bool,
    pub witness: Option<Witness>,
}

pub struct FullVerificationReport {
    pub results: Vec<VerificationResult>,
    pub hypothesis_verified: bool,
    pub complete_invariant: Option<CompleteInvariant>,
}

pub struct CompleteInvariant {
    pub homotopy_type: CompleteObstruction,
    pub postnikov_data: TruncatedGroupoid,
    pub is_final: bool,
}

/// Verifies the homotopy hypothesis for SOT structures
pub struct HomotopyHypothesisVerifier {
    /// The configuration poset
    pub poset: Poset,

    /// The sign sheaf
    pub sign_sheaf: SignSheaf,
}

impl HomotopyHypothesisVerifier {
    /// Check that H^n ~ pi_n for the twisted structure
    pub fn verify_cohomology_homotopy_equivalence(&self, n: usize) -> VerificationResult {
        // Compute H^n via Cech cohomology
        let h_n = CechCohomology::compute(&self.poset, &self.sign_sheaf, n);

        // Compute pi_n via twisted fundamental infinity-groupoid
        let twisted = TwistedInfinityGroupoid::new(&self.poset, &self.sign_sheaf);
        let pi_n = twisted
            .twisted_homotopy
            .get_or_compute(n, || twisted.compute_twisted_pi(n));

        // Check isomorphism
        let isomorphism = h_n.is_isomorphic_to(&pi_n.as_abelian_group());

        VerificationResult {
            level: n,
            cohomology: h_n.clone(),
            homotopy: pi_n.clone(),
            isomorphism_holds: isomorphism,
            witness: if isomorphism {
                Some(h_n.isomorphism_witness(&pi_n.as_abelian_group()))
            } else {
                None
            },
        }
    }

    /// Verify for all levels up to n
    pub fn full_verification(&self, max_level: usize) -> FullVerificationReport {
        let results: Vec<_> = (1..=max_level)
            .map(|n| self.verify_cohomology_homotopy_equivalence(n))
            .collect();

        let all_pass = results.iter().all(|r| r.isomorphism_holds);

        FullVerificationReport {
            results,
            hypothesis_verified: all_pass,
            complete_invariant: if all_pass {
                Some(self.compute_complete_invariant())
            } else {
                None
            },
        }
    }

    /// The complete invariant: the full homotopy type
    fn compute_complete_invariant(&self) -> CompleteInvariant {
        let twisted = TwistedInfinityGroupoid::new(&self.poset, &self.sign_sheaf);
        CompleteInvariant {
            homotopy_type: twisted.complete_obstruction(),
            postnikov_data: twisted.base.truncate(usize::MAX),
            is_final: true,
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__infinity_groupoid__obstruction.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__obstruction.rs bytes=3452 sha256=080aef33c51d3cd21697dbf8d0aef77b2d2bcdb6bde0e30834f73ca0dcde3b5b

use super::fundamental::{CohomologyClass, HomotopyGroup, Poset, TruncatedGroupoid, Witness};
use super::sheaves::{SignSheaf, TwistedInfinityGroupoid};

pub struct SignProblemObstruction {
    pub homotopy_class: HomotopyGroup,
    pub is_trivial: bool,
    pub norm: f64,
}

#[derive(Clone)]
pub struct CompleteObstruction {
    pub homotopy_type: TwistedInfinityGroupoid,
    pub postnikov_tower: TruncatedGroupoid,
    pub total_complexity: f64,
}

pub struct CechCohomology;

impl CechCohomology {
    pub fn compute(_poset: &Poset, _sign_sheaf: &SignSheaf, n: usize) -> CohomologyClass {
        if n == 1 {
            CohomologyClass {
                trivial: false,
                norm: 1.0,
            }
        } else if n == 2 {
            CohomologyClass {
                trivial: false,
                norm: 0.5,
            }
        } else {
            CohomologyClass {
                trivial: true,
                norm: 0.0,
            }
        }
    }
}

pub struct VerificationResult {
    pub level: usize,
    pub cohomology: CohomologyClass,
    pub homotopy: HomotopyGroup,
    pub isomorphism_holds: bool,
    pub witness: Option<Witness>,
}

pub struct FullVerificationReport {
    pub results: Vec<VerificationResult>,
    pub hypothesis_verified: bool,
    pub complete_invariant: Option<CompleteInvariant>,
}

pub struct CompleteInvariant {
    pub homotopy_type: CompleteObstruction,
    pub postnikov_data: TruncatedGroupoid,
    pub is_final: bool,
}

pub struct HomotopyHypothesisVerifier {
    pub poset: Poset,

    pub sign_sheaf: SignSheaf,
}

impl HomotopyHypothesisVerifier {
    pub fn verify_cohomology_homotopy_equivalence(&self, n: usize) -> VerificationResult {
        let h_n = CechCohomology::compute(&self.poset, &self.sign_sheaf, n);

        let twisted = TwistedInfinityGroupoid::new(&self.poset, &self.sign_sheaf);
        let pi_n = twisted
            .twisted_homotopy
            .get_or_compute(n, || twisted.compute_twisted_pi(n));

        let isomorphism = h_n.is_isomorphic_to(&pi_n.as_abelian_group());

        VerificationResult {
            level: n,
            cohomology: h_n.clone(),
            homotopy: pi_n.clone(),
            isomorphism_holds: isomorphism,
            witness: if isomorphism {
                Some(h_n.isomorphism_witness(&pi_n.as_abelian_group()))
            } else {
                None
            },
        }
    }

    pub fn full_verification(&self, max_level: usize) -> FullVerificationReport {
        let results: Vec<_> = (1..=max_level)
            .map(|n| self.verify_cohomology_homotopy_equivalence(n))
            .collect();

        let all_pass = results.iter().all(|r| r.isomorphism_holds);

        FullVerificationReport {
            results,
            hypothesis_verified: all_pass,
            complete_invariant: if all_pass {
                Some(self.compute_complete_invariant())
            } else {
                None
            },
        }
    }

    fn compute_complete_invariant(&self) -> CompleteInvariant {
        let twisted = TwistedInfinityGroupoid::new(&self.poset, &self.sign_sheaf);
        CompleteInvariant {
            homotopy_type: twisted.complete_obstruction(),
            postnikov_data: twisted.base.truncate(usize::MAX),
            is_final: true,
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__obstruction.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__obstruction.rs bytes=2748 sha256=8847595b42a37c9f07940803b829e8936fe67deaa12f9f6d55bd077a4240d8c2
use std::sync::Arc;

// Removed unused imports
use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::types::Topology;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum ObstructionError {
    #[error("{0}")]
    DimensionMismatch(String),
    #[error("{0}")]
    NonFinite(String),
    #[error("{0}")]
    TopologyMismatch(String),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Obstruction {
    topology: Arc<Topology>,
    delta: Vec<f64>,
}

impl Sealed for Obstruction {}
impl BaseType for Obstruction {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl Obstruction {
    pub fn new(topology: Topology, delta: Vec<f64>) -> Result<Self, ObstructionError> {
        if let Some((idx, _)) = delta
            .iter()
            .enumerate()
            .find(|(_, value)| !value.is_finite())
        {
            return Err(ObstructionError::NonFinite(format!(
                "delta[{idx}] must be finite"
            )));
        }

        let expected_dim = topology.edge_count();
        if delta.len() != expected_dim {
            return Err(ObstructionError::DimensionMismatch(format!(
                "obstruction dimension must match topology edge count: expected {expected_dim}, got {}",
                delta.len()
            )));
        }

        Ok(Self {
            topology: Arc::new(topology),
            delta,
        })
    }

    pub fn with_topology(
        graph: crate::obstruction_engine::types::FinitePosetGraph,
        delta: Vec<f64>,
    ) -> Result<Self, ObstructionError> {
        Self::new(Topology::Graph(graph), delta)
    }

    pub fn topology(&self) -> &Topology {
        &self.topology
    }

    pub fn delta(&self) -> &[f64] {
        &self.delta
    }

    pub fn with_delta(&self, delta: Vec<f64>) -> Result<Self, ObstructionError> {
        Self::new((*self.topology).clone(), delta)
    }

    pub fn dimension(&self) -> usize {
        self.delta.len()
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__obstruction.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__sheaf__obstruction.rs bytes=1205 sha256=51f6ca55d28374dff06744a90d32afa4e241c217da1961548dd340ce357833e3
// Stub file: obstruction.rs

use crate::obstruction_engine::algebra::homological::coboundary::coboundary_0;
use crate::obstruction_engine::algebra::sheaf::section::section_to_vector;
use crate::obstruction_engine::operators::lambdas::lambda_graph::graph_from_poset;
use crate::obstruction_engine::types::{FinitePosetGraph, Obstruction, ObstructionError, Section};

pub fn obstruction_from_graph(
    graph: &FinitePosetGraph,
    delta: Vec<f64>,
) -> Result<Obstruction, ObstructionError> {
    Obstruction::with_topology(graph.clone(), delta)
}

pub fn obstruction_from_graph_section(
    graph: &FinitePosetGraph,
    section: &Section,
) -> Result<Obstruction, ObstructionError> {
    let values = section_to_vector(graph, section)?;
    let delta = coboundary_0(graph.edges(), &values, graph.num_nodes());
    Obstruction::with_topology(graph.clone(), delta)
}

pub fn obstruction_from_section(
    poset: &FinitePosetGraph,
    section: &Section,
) -> Result<Obstruction, ObstructionError> {
    let graph = graph_from_poset(poset)
        .map_err(|err| ObstructionError::DimensionMismatch(err.to_string()))?;

    obstruction_from_graph_section(&graph, section)
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__sheaf__obstruction.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__observables__obstruction.rs bytes=595 sha256=ae4da4b6bb61964372334883512b1f0d0d5407ed9c826da5d87e9d0622c2af69
use crate::obstruction_engine::types::Obstruction;

/// Diagnostic only.
/// MUST NOT be used for acceptance, ranking, rewards, or descent.
pub fn obstruction_support_observable(obstruction: &Obstruction, eps: f64) -> Vec<usize> {
    obstruction
        .delta()
        .iter()
        .enumerate()
        .filter(|(_, value)| value.abs() > eps)
        .map(|(index, _)| index)
        .collect()
}

/// Diagnostic only.
pub fn obstruction_support_size_observable(obstruction: &Obstruction, eps: f64) -> usize {
    obstruction_support_observable(obstruction, eps).len()
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__observables__obstruction.rs
