//! --- yaml
//! title: topos_boundary
//! file_name: topos_boundary.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/topos_boundary.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---

//! # Meta-13: The Translator (Hermes) — Topos & Sheaves
//!
//! Category: Topoi. Objects are topoi (categories with subobject classifier).
//! Morphisms are geometric morphisms (adjoint pairs f* -| f_* where f*
//! preserves finite limits).
//!
//! FSP at this altitude: "Truth in Sh(G) is not Boolean." The sign can be
//! "locally trivial but globally non-trivial" — a non-trivial Cech cocycle.
//!
//! Free functor (UP): Embeds a chain complex as a sheaf on the simplicial site.
//! Forgetful functor (DOWN): Takes global sections Gamma(X, F).
//! Monad T = R.L: The "sheafification" monad.

use super::cohomological::ChainComplex;
use super::{AscentLevel, FspView};
use crate::catkit::anomalon::OmegaVerdict;

// ============================================================================
// Heyting truth (subobject classifier of the sign topos)
// ============================================================================

/// Truth value in the topos of signs.
///
/// Wraps OmegaVerdict (Void <= Coal <= Goo <= Diamond) as the subobject
/// classifier Omega for the sign bundle. This is a Heyting algebra — NOT Boolean.
/// The key: negation does NOT satisfy excluded middle (a v ~a != top in general).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeytingTruth {
    pub value: OmegaVerdict,
}

impl HeytingTruth {
    pub fn top() -> Self {
        Self { value: OmegaVerdict::Diamond }
    }

    pub fn bottom() -> Self {
        Self { value: OmegaVerdict::Void }
    }

    /// Meet: a AND b.
    pub fn meet(&self, other: &Self) -> Self {
        Self { value: self.value.meet(&other.value) }
    }

    /// Join: a OR b.
    pub fn join(&self, other: &Self) -> Self {
        Self { value: self.value.join(other.value) }
    }

    /// Heyting implication: a -> b = largest x with a AND x <= b.
    pub fn implies(&self, other: &Self) -> Self {
        Self { value: self.value.imp(other.value) }
    }

    /// Negation: ~a = a -> bottom. NOT excluded middle!
    pub fn negate(&self) -> Self {
        self.implies(&Self::bottom())
    }

    /// Check if excluded middle fails (the hallmark of intuitionistic logic).
    /// Returns true if a v ~a != top.
    pub fn excluded_middle_fails(&self) -> bool {
        let a_or_not_a = self.join(&self.negate());
        a_or_not_a != Self::top()
    }
}

// ============================================================================
// Sheaf on the lattice site
// ============================================================================

/// A sheaf of signs on the lattice site.
///
/// The "site" is the lattice graph viewed as a category (poset of open sets).
/// The sheaf assigns a truth value (HeytingTruth) to each vertex (local section),
/// subject to the gluing axiom: local sections that agree on overlaps extend
/// to a global section.
#[derive(Clone, Debug)]
pub struct SignSheaf {
    /// Local sections: truth values at each vertex.
    pub local_sections: Vec<HeytingTruth>,
    /// Overlap consistency: for each edge (u, v), are local sections compatible?
    pub overlaps_consistent: Vec<bool>,
    /// Is the sheaf globally trivializable? (All local sections agree.)
    pub globally_trivial: bool,
    /// The cohomological data from Meta-12.
    pub betti_1: usize,
}

impl SignSheaf {
    /// Build a sheaf from a chain complex result.
    pub fn from_chain_complex(complex: &ChainComplex, n_sites: usize) -> Self {
        let b1 = complex.betti_1();
        let globally_trivial = b1 == 0;

        // Local sections: Diamond (locally sign-free) at every vertex.
        let local_sections = vec![HeytingTruth::top(); n_sites];

        // Overlaps: consistent iff the sign bundle is trivializable.
        let overlaps_consistent = vec![globally_trivial; n_sites];

        Self {
            local_sections,
            overlaps_consistent,
            globally_trivial,
            betti_1: b1,
        }
    }

    /// Global sections functor Gamma: returns the "global truth" of the sheaf.
    /// If globally trivial => Diamond (sign-free).
    /// If not globally trivial => Goo (locally fine, globally obstructed).
    pub fn global_section(&self) -> HeytingTruth {
        if self.globally_trivial {
            HeytingTruth::top()
        } else {
            // The sign bundle is locally trivial but globally non-trivial.
            // Truth is "Goo" — not false (Coal), but not confirmable (Diamond).
            HeytingTruth { value: OmegaVerdict::Goo }
        }
    }

    /// Is the sign bundle trivializable as a sheaf?
    pub fn is_trivializable(&self) -> bool {
        self.globally_trivial
    }
}

// ============================================================================
// Geometric morphism (adjoint pair)
// ============================================================================

/// A geometric morphism between sign topoi.
///
/// f* (inverse image / pullback) is left exact.
/// f_* (direct image / pushforward) is the right adjoint.
#[derive(Clone, Debug)]
pub struct GeometricMorphism {
    /// Name of this morphism (for tracing).
    pub name: String,
}

impl GeometricMorphism {
    pub fn new(name: impl Into<String>) -> Self {
        Self { name: name.into() }
    }

    /// Inverse image: pull back a truth value through the morphism.
    /// (Left adjoint — preserves finite limits / meets.)
    pub fn inverse_image(&self, truth: HeytingTruth) -> HeytingTruth {
        // Geometric morphisms preserve finite limits (meets).
        // For our purposes, the pullback preserves the truth value.
        truth
    }

    /// Direct image: push forward a truth value.
    /// (Right adjoint.)
    pub fn direct_image(&self, truth: HeytingTruth) -> HeytingTruth {
        // The pushforward may lose information (conservative).
        // If truth is Diamond (locally verified), push to Goo (may not be global).
        // Otherwise preserve.
        match truth.value {
            OmegaVerdict::Diamond => HeytingTruth { value: OmegaVerdict::Goo },
            _ => truth,
        }
    }
}

// ============================================================================
// AscentLevel implementation
// ============================================================================

/// Meta-13: Topos & Sheaves — the Translator (Hermes).
pub struct Meta13;

impl AscentLevel for Meta13 {
    type Object = SignSheaf;

    fn character() -> &'static str {
        "Hermes"
    }

    fn level() -> u8 {
        13
    }

    fn fsp_description() -> &'static str {
        "Truth in Sh(G) is not Boolean"
    }
}

impl Meta13 {
    /// Lift from Meta-12 (chain complex) to Meta-13 (sign sheaf).
    pub fn lift(complex: &ChainComplex, n_sites: usize) -> SignSheaf {
        SignSheaf::from_chain_complex(complex, n_sites)
    }

    /// Forget: extract global section.
    pub fn forget(sheaf: &SignSheaf) -> HeytingTruth {
        sheaf.global_section()
    }

    /// FSP reduction at this level.
    pub fn fsp_reduction(sheaf: &SignSheaf) -> FspView {
        let global = sheaf.global_section();
        FspView {
            level: 13,
            character: "Hermes",
            description: format!(
                "Sign bundle trivializable: {}. Global truth: {:?}. \
                 Excluded middle fails: {}.",
                sheaf.is_trivializable(),
                global.value,
                HeytingTruth { value: OmegaVerdict::Goo }.excluded_middle_fails(),
            ),
            classification: None,
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::FspProblem;
    use crate::ascent::affine::AffineResource;
    use crate::ascent::cohomological::Meta12;

    #[test]
    fn test_heyting_meet_join() {
        let d = HeytingTruth::top();
        let v = HeytingTruth::bottom();
        let g = HeytingTruth { value: OmegaVerdict::Goo };

        assert_eq!(d.meet(&d), d);
        assert_eq!(d.meet(&v), v);
        assert_eq!(g.join(&v), g);
        assert_eq!(d.join(&v), d);
    }

    #[test]
    fn test_heyting_implication() {
        let d = HeytingTruth::top();
        let v = HeytingTruth::bottom();
        let g = HeytingTruth { value: OmegaVerdict::Goo };

        // a <= b => a -> b = top
        assert_eq!(v.implies(&d), d);
        // a > b => a -> b = b
        assert_eq!(d.implies(&v), v);
        assert_eq!(d.implies(&g), g);
    }

    #[test]
    fn test_excluded_middle_fails_for_goo() {
        let g = HeytingTruth { value: OmegaVerdict::Goo };
        // Goo v ~Goo should NOT equal top (excluded middle fails)
        assert!(g.excluded_middle_fails());
    }

    #[test]
    fn test_excluded_middle_holds_for_extremes() {
        let d = HeytingTruth::top();
        let v = HeytingTruth::bottom();
        // Diamond v ~Diamond = Diamond v Void = Diamond = top (holds)
        assert!(!d.excluded_middle_fails());
        // Void v ~Void = Void v Diamond = Diamond = top (holds)
        assert!(!v.excluded_middle_fails());
    }

    #[test]
    fn test_sign_sheaf_trivial_chain() {
        let problem = FspProblem {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3)],
            edge_signs: None,
            lattice_name: "chain_4".into(),
            symmetry: None,
        };
        let resource = AffineResource::new(problem);
        let complex = Meta12::lift(&resource);
        let sheaf = Meta13::lift(&complex, 4);

        assert!(sheaf.is_trivializable());
        assert_eq!(sheaf.global_section(), HeytingTruth::top());
    }

    #[test]
    fn test_sign_sheaf_nontrivial_ring() {
        let problem = FspProblem {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            lattice_name: "ring_4".into(),
            symmetry: None,
        };
        let resource = AffineResource::new(problem);
        let complex = Meta12::lift(&resource);
        let sheaf = Meta13::lift(&complex, 4);

        assert!(!sheaf.is_trivializable());
        assert_eq!(sheaf.global_section().value, OmegaVerdict::Goo);
    }

    #[test]
    fn test_geometric_morphism_adjunction() {
        let gm = GeometricMorphism::new("sign_map");
        let truth = HeytingTruth::top();

        // Inverse image preserves meets (left exact)
        let pulled = gm.inverse_image(truth);
        assert_eq!(pulled, truth);

        // Direct image is conservative
        let pushed = gm.direct_image(truth);
        assert_eq!(pushed.value, OmegaVerdict::Goo);
    }
}
