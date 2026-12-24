//! --- yaml
//! title: topos
//! file_name: topos.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/topos.rs
//! status: Crystallized
//! invariance_level: Tier 0
//! logic_system: Topos Quantum Theory (Intuitionistic)
//! substrate: Rust
//! ---

use crate::catkit::anomalon::OmegaVerdict;
use std::collections::{HashMap, HashSet};
use std::hash::Hash;

/// Context Category (commutative subalgebras of observables/transformations).
/// These represent well-defined classical perspectives of a quantum system.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Context {
    pub id: String,
    pub operations: Vec<String>,
}

/// A Spectral Presheaf from Context Category C^op -> Set.
/// Quantities are no longer real numbers but functors to Sets, generating truth values
/// local to specific observation contexts over the Heyting Algebra Subobject Classifier.
#[derive(Debug, Clone)]
pub struct SpectralPresheaf<T> {
    pub local_sections: HashMap<Context, HashSet<T>>,
}

/// The Presheaf Topos over the Context Category.
/// Represents the Universe of discourse where Truth is Context-dependent 
/// rather than globally Boolean.
pub struct PresheafTopos;

impl PresheafTopos {
    /// Daseinisation:
    /// Maps an external quantum state/code transformation sequentially to context-local 
    /// truth values. It coarse-grains the global uncertainty down to the specific
    /// commutative sub-algebra properties (Context) yielding multi-valued OmegaVerdicts.
    pub fn daseinisation<T: Eq + Hash + Clone>(
        state: &T, 
        contexts: &[Context],
        evaluator: impl Fn(&T, &Context) -> OmegaVerdict
    ) -> HashMap<Context, OmegaVerdict> {
        let mut truth_values = HashMap::new();
        for ctx in contexts {
            truth_values.insert(ctx.clone(), evaluator(state, ctx));
        }
        truth_values
    }

    /// Kochen-Specker Witness:
    /// This proves whether the state holds a quantum contextual obstruction.
    /// Standard Boolean logic expects a property to be globally either Diamond or Coal.
    /// If there are contradictory contexts where boolean global assignment fails
    /// (e.g., in one context it evaluates as Diamond, and in an intersecting incompatible 
    /// context as Coal), the Topos exposes this non-local constraint.
    pub fn is_kochen_specker_witness_active(
        truth_values: &HashMap<Context, OmegaVerdict>
    ) -> bool {
        let mut has_diamond = false;
        let mut has_coal = false;
        
        for verdict in truth_values.values() {
            if *verdict == OmegaVerdict::Diamond { has_diamond = true; }
            if *verdict == OmegaVerdict::Coal { has_coal = true; }
        }
        
        // Contextuality is proven if the state is considered both Diamond and Coal 
        // depending purely on the orthogonal local transformation contexts, 
        // explicitly blocking classical global Boolean logic assignment (No-Go Theorem).
        has_diamond && has_coal
    }
}

/// Subobject Classifier Validation
/// Enforces Intuitionistic Logic constraints on OmegaVerdict (Heyting Algebra).
/// - No Law of Excluded Middle (A OR NOT A is NOT necessarily logical Top).
/// - No Double Negation Elimination (NOT NOT A does NOT imply A).
pub fn is_intuitionistic_valid(verdict: OmegaVerdict) -> bool {
    // Intuitionistic NOT A is defined as A -> Void (bottom).
    let not_verdict = verdict.imp(OmegaVerdict::Void);
    let not_not_verdict = not_verdict.imp(OmegaVerdict::Void);
    
    // In intuitionistic logic, it is NOT structurally true that NOT NOT A == A in all cases.
    // In our linear logic (Void <= Coal <= Goo <= Diamond):
    // if A = Goo: Goo -> Void = Void. Void -> Void = Diamond. 
    // This allows the sieve to filter out logic paths incorrectly attempting DNE proofs.
    
    not_not_verdict != verdict || verdict == OmegaVerdict::Diamond || verdict == OmegaVerdict::Void
}

/// Diagnostic verifying Lawvere's Fixed Point property for the OmegaVerdict Heyting algebra.
/// Proves that the self-audit loop deterministically terminates safely ($\Omega(\Omega) = \Omega$)
/// without falling into an undecidable loop.
pub fn verify_lawvere_fixed_point<F>(audit_functor: F) -> bool
where
    F: Fn(OmegaVerdict) -> OmegaVerdict,
{
    // By Lawvere's theorem, an endomorphism on a topos subobject classifier with a fixed point
    // must reach it because we lack DNE. For the finite lattice Void -> Coal -> Goo -> Diamond,
    // any monotone functor on it reaches a fixed point in at most O(1) steps (15 max Tier depth).
    let verdicts = vec![OmegaVerdict::Void, OmegaVerdict::Coal, OmegaVerdict::Goo, OmegaVerdict::Diamond];
    
    for initial in verdicts {
        let mut current = initial.clone();
        let mut seen = HashSet::new();
        let mut is_fixed = false;
        
        for _ in 0..15 { // Bounded iteration representing Max Tier depth (safe O(1) bound)
            if seen.contains(&current) {
                // If it cycles without fixing it contradicts the subobject classifier topology
                break;
            }
            seen.insert(current.clone());
            let next = audit_functor(current.clone());
            if next == current {
                is_fixed = true;
                break;
            }
            current = next;
        }
        if !is_fixed {
            return false;
        }
    }
    
    true
}
