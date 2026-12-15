// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_13__topos_boundary.rs bytes=13672 sha256=99d6145cea39c48db3cee5f70d9662176a4a4f269011e1d4186d9673aa41d8e8
//! --- yaml
//! title: topos_boundary
//! file_name: topos_boundary.rs
//! file_location: omega_core/src/ascent/metas/meta_13/topos_boundary.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 08baf412140e6ed03d7bc1b3c4b2aa75335a4a026d0cd988c94e9e36ea126793
//! version: 2
//! ---
//!
//! # Operadic Descent Bridge — The Meta-Functor (M_gap)
//!
//! The six obstructions (Topos Quantum, CQM/ZX, Constructor Theory, Operads AQFT,
//! Bayesian Mechanics, Rosen) are shadows of one structure: **descent in a topos
//! over an operadic base**. This module crystallizes that structure.
//!
//! ## Mathematical Definition
//!
//! **Category Br (Descent Bridges):**
//!
//! - **Object** (CatObject): A *descent bridge* B = (P, d, ω) where:
//!   - P = context-dependent truth (presheaf of propositions; here: ContextTruth),
//!   - d = descent datum: Čech 1-cocycle triviality (H¹ = 0 ⟺ cocycle trivial),
//!   - ω = optional operadic compatibility (causal/spacelike regions).
//!
//!   The *invariant* is: gluing condition (sections agree on overlaps) + Heyting truth.
//!
//! - **Morphism** f : B → B': A map that preserves the invariant:
//!   - Pullback of context truth (true_in ⊆ universe preserved),
//!   - Cocycle triviality preserved (trivial → trivial),
//!   - No collapse to Boolean or statistical averaging.
//!
//! - **Boundary functor** ∂ : Br → Verdict:
//!   ∂(B) ∈ {Diamond, Coal, Goo, Void} defined by:
//!   - Diamond ⟺ cocycle trivial ∧ global_truth = Top (sign-free in all contexts),
//!   - Coal   ⟺ cocycle non-trivial (topological obstruction),
//!   - Goo    ⟺ global_truth = Many (context-dependent),
//!   - Void   ⟺ global_truth = Bot (no context satisfies).
//!
//! **No f64.** The boundary projects high-dimensional truth to a symbolic verdict
//! without probabilities or Monte Carlo.
//!
//! Resolves:
//! - **FSP**: cocycle_trivial = (H¹ = 0); Topos Quantum: ContextTruth = Ω.
//! - **AQFT**: operadic_regions encode causal disjointness (structure only).
//! - **Constructor**: Verdict can be read as Possible (Diamond/Goo) vs Impossible (Coal/Void).

use std::collections::BTreeSet;

use crate::ascent::lambdas::l028::weighted_complex::WeightedFermionicComplex;
use crate::ascent::lambdas::l096::heyting::{ContextTruth, HeytingValue};
use crate::ascent::lambdas::l097_3::fermionic_complex::FermionicChainComplex;
use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;
use crate::omega_engine::derived_verdict::{DerivedVerdict, SpectralSnapshot};

// ============================================================================
// 1. CatObject — DescentBridge
// ============================================================================

/// A descent bridge: the single categorical object that unifies context-dependent
/// truth (Topos Quantum), Čech cohomology (FSP), and optional operadic structure (AQFT).
///
/// All fields are discrete/topological. No f64.
#[derive(Clone, Debug)]
pub struct DescentBridge {
    /// Context-dependent truth (sieve on V(N)); the subobject classifier Ω.
    pub context_truth: ContextTruth,
    /// True iff the sign cocycle is trivial (H¹ = 0); descent succeeds.
    pub cocycle_trivial: bool,
    /// Optional: spacelike-separated regions (for operadic composition).
    /// Empty = not used. Non-empty = causal structure encoded.
    pub operadic_regions: Option<Vec<BTreeSet<usize>>>,
    /// Optional: Z₂-graded fermionic chain complex (categorified Z).
    pub chain_complex: Option<FermionicChainComplex>,
    /// Optional: H¹ kernel basis — each element is a cycle as list of edge indices.
    pub cycle_basis: Option<Vec<Vec<usize>>>,
}

impl DescentBridge {
    /// Build a bridge from context truth and cohomological obstruction.
    pub fn new(
        context_truth: ContextTruth,
        cocycle_trivial: bool,
        operadic_regions: Option<Vec<BTreeSet<usize>>>,
    ) -> Self {
        Self {
            context_truth,
            cocycle_trivial,
            operadic_regions,
            chain_complex: None,
            cycle_basis: None,
        }
    }

    /// Build with optional chain complex and cycle basis (for derived boundary).
    pub fn with_complex(
        context_truth: ContextTruth,
        cocycle_trivial: bool,
        operadic_regions: Option<Vec<BTreeSet<usize>>>,
        chain_complex: Option<FermionicChainComplex>,
        cycle_basis: Option<Vec<Vec<usize>>>,
    ) -> Self {
        Self {
            context_truth,
            cocycle_trivial,
            operadic_regions,
            chain_complex,
            cycle_basis,
        }
    }

    /// Global Heyting value (Top / Bot / Many).
    pub fn global_truth(&self) -> HeytingValue {
        self.context_truth.global_truth()
    }

    /// Universe of context ids.
    pub fn universe(&self) -> &BTreeSet<usize> {
        &self.context_truth.universe
    }
}

// ============================================================================
// 2. Morphism — DescentBridgeMorphism (preserves the invariant)
// ============================================================================

/// A morphism between descent bridges that preserves:
/// - Context truth structure (true_in ⊆ universe),
/// - Cocycle triviality (does not turn trivial into non-trivial),
/// - No introduction of f64 or statistical collapse.
#[derive(Clone, Debug)]
pub struct DescentBridgeMorphism {
    /// Source bridge.
    pub source: DescentBridge,
    /// Target bridge.
    pub target: DescentBridge,
    /// Name for reflection (e.g. "restrict", "daseinise").
    pub name: String,
}

impl DescentBridgeMorphism {
    pub fn new(source: DescentBridge, target: DescentBridge, name: impl Into<String>) -> Self {
        Self {
            source,
            target,
            name: name.into(),
        }
    }

    /// Check that this morphism preserves the descent invariant:
    /// - target.true_in ⊆ target.universe (structure),
    /// - If source has trivial cocycle, target must not gain obstruction.
    pub fn preserves_invariant(&self) -> bool {
        let t = &self.target.context_truth;
        let ok_subset = t.true_in.is_subset(&t.universe);
        let ok_cocycle = !self.source.cocycle_trivial || self.target.cocycle_trivial;
        ok_subset && ok_cocycle
    }
}

// ============================================================================
// 3. Boundary functor — project to Verdict (no f64)
// ============================================================================

/// The boundary functor ∂ : Br → Verdict.
///
/// Projects the high-dimensional descent bridge to a single symbolic verdict.
/// No probabilities, no Monte Carlo, no f64 — purely topological and Heyting.
#[inline]
pub fn boundary(bridge: &DescentBridge) -> OmegaVerdict {
    let g = bridge.global_truth();
    let trivial = bridge.cocycle_trivial;

    match g {
        HeytingValue::Bot => {
            // Bot means no context is stoquastic. If the cocycle is non-trivial,
            // this is frustrated (Coal). If trivial, presuppositions are invalid (Void).
            if trivial {
                OmegaVerdict::Void
            } else {
                OmegaVerdict::Coal
            }
        }
        HeytingValue::Many => OmegaVerdict::Goo,
        HeytingValue::Top => {
            if trivial {
                OmegaVerdict::Diamond
            } else {
                OmegaVerdict::Coal
            }
        }
    }
}

/// Apply the boundary functor to the target of a morphism (standard projection after a map).
#[inline]
pub fn boundary_after_morphism(m: &DescentBridgeMorphism) -> OmegaVerdict {
    boundary(&m.target)
}

/// Derived boundary: project to DerivedVerdict preserving graded Betti and spectral data.
///
/// When the bridge has an attached chain complex (and optional cycle basis), builds
/// a rich verdict. Otherwise returns a minimal derived verdict from context truth + cocycle.
#[inline]
pub fn derived_boundary(bridge: &DescentBridge) -> DerivedVerdict {
    let global_truth = bridge.global_truth();
    let cocycle_trivial = bridge.cocycle_trivial;

    if let Some(ref complex) = bridge.chain_complex {
        let b0 = complex.graded_betti(0);
        let b1 = complex.graded_betti(1);
        let graded_betti = vec![b0, b1];
        let euler_sign = complex.euler_characteristic();
        let n_total_cycles = b1.0 + b1.1;
        let n_frustrated_cycles = b1.1;

        DerivedVerdict::new(
            graded_betti,
            euler_sign,
            0, // h2_obstruction: 1-complex has no H²
            n_frustrated_cycles,
            n_total_cycles,
            None, // spectral_page: optional from spectral engine
            cocycle_trivial,
            global_truth,
        )
    } else {
        let graded_betti = vec![
            (if cocycle_trivial { 1 } else { 0 }, 0),
            (if cocycle_trivial { 0 } else { 1 }, 0),
        ];
        DerivedVerdict::new(
            graded_betti,
            0,
            0,
            if cocycle_trivial { 0 } else { 1 },
            if cocycle_trivial { 0 } else { 1 },
            None,
            cocycle_trivial,
            global_truth,
        )
    }
}

/// Derived boundary with optional weighted complex and/or E_1 spectral snapshot.
/// When `weighted` is provided, fills z_free, eta_invariant, n_zero_modes (and optionally
/// interaction_ratio when exact Z is known). When `spectral_page` is provided, sets
/// DerivedVerdict.spectral_page.
#[inline]
pub fn derived_boundary_with_weighted(
    bridge: &DescentBridge,
    weighted: Option<&WeightedFermionicComplex>,
    spectral_page: Option<SpectralSnapshot>,
) -> DerivedVerdict {
    let mut verdict = derived_boundary(bridge);
    let z_free = weighted.map(|w| w.z_free());
    let eta_invariant = weighted.map(|w| w.eta_invariant());
    let n_zero_modes = weighted.map(|w| w.n_zero_modes());
    let interaction_ratio: Option<f64> = None; // set by caller when z_exact available
    verdict.z_free = z_free;
    verdict.eta_invariant = eta_invariant;
    verdict.n_zero_modes = n_zero_modes;
    verdict.interaction_ratio = interaction_ratio;
    verdict.spectral_page = spectral_page.or(verdict.spectral_page);
    verdict
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boundary_diamond() {
        let u: BTreeSet<usize> = [0, 1].into_iter().collect();
        let truth = ContextTruth::from_true_in(u.clone(), u.clone());
        let bridge = DescentBridge::new(truth, true, None);
        assert_eq!(boundary(&bridge), OmegaVerdict::Diamond);
    }

    #[test]
    fn boundary_coal() {
        let u: BTreeSet<usize> = [0, 1].into_iter().collect();
        let truth = ContextTruth::from_true_in(u.clone(), u.clone());
        let bridge = DescentBridge::new(truth, false, None);
        assert_eq!(boundary(&bridge), OmegaVerdict::Coal);
    }

    #[test]
    fn boundary_goo() {
        let u: BTreeSet<usize> = [0, 1, 2].into_iter().collect();
        let true_in: BTreeSet<usize> = [0, 2].into_iter().collect();
        let truth = ContextTruth::from_true_in(u, true_in);
        let bridge = DescentBridge::new(truth, true, None);
        assert_eq!(boundary(&bridge), OmegaVerdict::Goo);
    }

    #[test]
    fn boundary_void() {
        let u: BTreeSet<usize> = [0, 1].into_iter().collect();
        let truth = ContextTruth::from_true_in(u, BTreeSet::new());
        let bridge = DescentBridge::new(truth, true, None);
        assert_eq!(boundary(&bridge), OmegaVerdict::Void);
    }

    #[test]
    fn morphism_preserves_invariant_trivial_to_trivial() {
        let u: BTreeSet<usize> = [0, 1].into_iter().collect();
        let t1 = ContextTruth::from_true_in(u.clone(), u.clone());
        let t2 = ContextTruth::from_true_in(u.clone(), [0].into_iter().collect());
        let b1 = DescentBridge::new(t1, true, None);
        let b2 = DescentBridge::new(t2, true, None);
        let m = DescentBridgeMorphism::new(b1, b2, "restrict");
        assert!(m.preserves_invariant());
    }

    #[test]
    fn morphism_violates_if_trivial_to_nontrivial() {
        let u: BTreeSet<usize> = [0, 1].into_iter().collect();
        let t = ContextTruth::from_true_in(u.clone(), u.clone());
        let b1 = DescentBridge::new(t.clone(), true, None);
        let b2 = DescentBridge::new(t, false, None);
        let m = DescentBridgeMorphism::new(b1, b2, "obstruct");
        assert!(!m.preserves_invariant());
    }

    #[test]
    fn derived_boundary_decategorify_matches_boundary() {
        let u: BTreeSet<usize> = [0, 1].into_iter().collect();
        let truth = ContextTruth::from_true_in(u.clone(), u.clone());
        let bridge_diamond = DescentBridge::new(truth.clone(), true, None);
        let bridge_coal = DescentBridge::new(truth, false, None);
        assert_eq!(
            boundary(&bridge_diamond),
            derived_boundary(&bridge_diamond).decategorify()
        );
        assert_eq!(
            boundary(&bridge_coal),
            derived_boundary(&bridge_coal).decategorify()
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_13__topos_boundary.rs
// --- begin source: omega_engine_v0/topos_boundary.rs bytes=11318 sha256=e7556674501e4e993e36b7e7c7ce039f022f5789ed274f2b0334aaad964e0230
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
// --- end source: omega_engine_v0/topos_boundary.rs
