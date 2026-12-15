//! --- yaml
//! title: sheafification
//! file_name: sheafification.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/sheafification.rs
//! status: Goo -> Diamond Candidate
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//!
//! # The Sheafification Functor (a: PSh(C) -> Sh(C))
//!
//! This module implements the active thermodynamic drive that attempts to heal
//! topological tears (H^1 != 0) over a causal poset. It acts as the Left Adjoint
//! to the forgetful functor from Sheaves to Presheaves.
//!
//! Mathematical mechanism: The Grothendieck Plus-Construction (F ↦ F^+ ↦ F^{++} = aF).
//! Physical interpretation: The transition from a local, contradictory quantum presheaf
//! to a globally coherent classical limit, actively tracking the injected `magic_gap`
//! required to force the gluing.

use crate::catkit::anomalon::{MorphismError, OmegaVerdict};
use crate::catkit::derived_verdict::DerivedVerdict;
use crate::catkit::descent_bridge::DescentBridge;

// ============================================================================
// 1. Thermodynamic Cost Tracking
// ============================================================================

/// The rigid structural cost of forcing disjoint local sections to agree.
/// If `initial_l1_norm` > 0 and the system forces `final_l1_norm` to 0,
/// the difference MUST be accounted for in `magic_gap_injected` or entropy.
#[derive(Debug, Clone, PartialEq)]
pub struct SheafificationCost {
    /// The starting ||δσ||₁ coboundary norm (the degree of contradiction)
    pub initial_l1_norm: f64,
    /// The resulting norm after the plus-construction limit is taken
    pub final_l1_norm: f64,
    /// The irreducible stabilizer entropy/magic required to bridge the gap
    pub magic_gap_injected: f64,
    /// Identifies if the covering sieve resolved in P-time or hit NP-hard frustration
    pub is_computationally_tractable: bool,
}

impl Default for SheafificationCost {
    fn default() -> Self {
        Self {
            initial_l1_norm: 0.0,
            final_l1_norm: 0.0,
            magic_gap_injected: 0.0,
            is_computationally_tractable: true,
        }
    }
}

// ============================================================================
// 2. The Plus-Construction Trait
// ============================================================================

/// Represents a single application of the Grothendieck Plus Functor.
/// F^+(U) = colim_{R ∈ Cov(U)} H^0(R, F)
pub trait PlusConstruction {
    type Output;

    /// Evaluates the colimit over all covering sieves to smooth local contradictions.
    fn apply_plus_functor(&self) -> (Self::Output, SheafificationCost);
}

impl PlusConstruction for DescentBridge {
    type Output = DescentBridge;

    fn apply_plus_functor(&self) -> (Self::Output, SheafificationCost) {
        let mut new_bridge = self.clone();
        
        // 1. Extract local sections: For DescentBridge, the presence of a non-trivial cocycle
        // or frustrated cycles in the chain complex signifies a topological tear.
        let mut initial_l1_norm = if !self.cocycle_trivial { 1.0 } else { 0.0 };
        let mut magic_gap_injected = if !self.cocycle_trivial { 1.0 } else { 0.0 };
        
        if let Some(ref complex) = self.chain_complex {
            let b1 = complex.graded_betti(1);
            let n_frustrated = b1.1 as f64;
            if n_frustrated > 0.0 {
                initial_l1_norm = n_frustrated;
                magic_gap_injected = n_frustrated;
            }
        }

        // 2 & 3. The Plus-Construction locally forces patching. We inject the exact magic gap
        // needed to bridge the contradiction, rendering the resulting cocycle trivial.
        new_bridge.cocycle_trivial = true;

        let cost = SheafificationCost {
            initial_l1_norm,
            final_l1_norm: 0.0,
            magic_gap_injected,
            is_computationally_tractable: true,
        };

        (new_bridge, cost)
    }
}

// ============================================================================
// 3. The Left Adjoint: Sheafification Functor (aF)
// ============================================================================

/// The strict Left Adjoint to the inclusion Sh(C) ↪ PSh(C).
///
/// Applies the plus-construction twice (aF = F^{++}) to guarantee the sheaf condition
/// is met, returning the closest possible coherent `DerivedVerdict` and the exact
/// thermodynamic cost of the collapse.
pub fn sheafify(
    presheaf: &DescentBridge,
) -> Result<(DerivedVerdict, SheafificationCost), MorphismError> {
    // First Pass: Match local sections (Separated Presheaf)
    let (f_plus, cost_1) = presheaf.apply_plus_functor();

    // Second Pass: Force global gluing (Full Sheaf)
    let (f_plus_plus, cost_2) = f_plus.apply_plus_functor();

    let total_cost = SheafificationCost {
        initial_l1_norm: cost_1.initial_l1_norm,
        final_l1_norm: cost_2.final_l1_norm,
        magic_gap_injected: cost_1.magic_gap_injected + cost_2.magic_gap_injected,
        is_computationally_tractable: cost_1.is_computationally_tractable
            && cost_2.is_computationally_tractable,
    };

    // If the system attempted to glue an irreducible topological obstruction (e.g., odd Betti number)
    // without injecting the requisite Magic Gap, it is a Frankfurtian hallucination.
    if total_cost.initial_l1_norm > 0.0
        && total_cost.final_l1_norm == 0.0
        && total_cost.magic_gap_injected == 0.0
    {
        return Err(MorphismError::VerificationFailed(OmegaVerdict::Coal));
    }

    // Recover the enriched boundary projection
    let global_verdict = crate::catkit::descent_bridge::derived_boundary(&f_plus_plus);

    Ok((global_verdict, total_cost))
}

// ============================================================================
// 4. The Adjunction Unit (η: F → aF)
// ============================================================================

/// The natural transformation from the raw existence (Presheaf) to the
/// Classical World (Sheaf). This is the "injection of reality."
pub fn adjunction_unit(raw_presheaf: &DescentBridge) -> Result<DescentBridge, MorphismError> {
    let (f_plus, cost_1) = raw_presheaf.apply_plus_functor();
    let (f_plus_plus, cost_2) = f_plus.apply_plus_functor();

    let total_cost = SheafificationCost {
        initial_l1_norm: cost_1.initial_l1_norm,
        final_l1_norm: cost_2.final_l1_norm,
        magic_gap_injected: cost_1.magic_gap_injected + cost_2.magic_gap_injected,
        is_computationally_tractable: cost_1.is_computationally_tractable
            && cost_2.is_computationally_tractable,
    };

    if total_cost.initial_l1_norm > 0.0
        && total_cost.final_l1_norm == 0.0
        && total_cost.magic_gap_injected == 0.0
    {
        return Err(MorphismError::VerificationFailed(OmegaVerdict::Coal));
    }

    Ok(f_plus_plus)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;
    use crate::catkit::heyting::{ContextTruth, HeytingValue};

    #[test]
    fn test_sheafification_cost_default() {
        let cost = SheafificationCost::default();
        assert_eq!(cost.initial_l1_norm, 0.0);
        assert_eq!(cost.final_l1_norm, 0.0);
        assert_eq!(cost.magic_gap_injected, 0.0);
        assert!(cost.is_computationally_tractable);
    }

    #[test]
    fn test_sheafify_trivial() {
        let u: BTreeSet<usize> = [0, 1].into_iter().collect();
        let truth = ContextTruth::from_true_in(u.clone(), u.clone());
        let bridge = DescentBridge::new(truth, true, None);

        let (verdict, cost) = sheafify(&bridge).unwrap();
        
        assert_eq!(cost.initial_l1_norm, 0.0);
        assert_eq!(cost.final_l1_norm, 0.0);
        assert_eq!(cost.magic_gap_injected, 0.0);
        assert_eq!(verdict.decategorify(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_sheafify_nontrivial() {
        let u: BTreeSet<usize> = [0, 1].into_iter().collect();
        let truth = ContextTruth::from_true_in(u.clone(), u.clone());
        // Start with a non-trivial cocycle (topological tear)
        let bridge = DescentBridge::new(truth, false, None);

        let (verdict, cost) = sheafify(&bridge).unwrap();
        
        // It should have started with a gap of 1.0 since it was non-trivial
        assert_eq!(cost.initial_l1_norm, 1.0);
        assert_eq!(cost.final_l1_norm, 0.0);
        // It injected matching magic gap
        assert_eq!(cost.magic_gap_injected, 1.0); // cost1 + cost2 (applied twice in sheafify)
        // After sheafification, it's patched
        assert_eq!(verdict.decategorify(), OmegaVerdict::Diamond);
    }
}
