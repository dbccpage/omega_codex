// Presheaf and Sheaf — Layer 5 of the algebra tower.
//
// Finite presentations only. No infinite objects.
// The order is: finite categories → presheaves → Yoneda →
// Grothendieck topology → sheaf condition → geometric morphisms.

use super::super::category_theory::category::Category;

// ============================================================================
// Site (Category + Grothendieck Topology)
// ============================================================================

/// A Grothendieck topology on a category C.
///
/// Specifies which sieves are covering sieves for each object.
/// A sieve on U is a collection S of morphisms with codomain U
/// such that if f ∈ S and g is composable, then f∘g ∈ S.
pub trait GrothendieckTopology {
    type Cat: Category;

    /// Check if a collection of morphisms forms a covering sieve on object U.
    fn is_covering(
        &self,
        object: &<Self::Cat as Category>::Ob,
        sieve: &[<Self::Cat as Category>::Mor],
    ) -> bool;
}

// ============================================================================
// Presheaf
// ============================================================================

/// A presheaf on a category C with values in sets (represented as Vec).
///
/// F: C^op → Set
/// For each object U, F(U) is a set.
/// For each morphism f: V → U, restriction F(f): F(U) → F(V).
pub trait Presheaf {
    type Cat: Category;
    type Section: Clone + PartialEq;

    /// Sections over an object.
    fn sections(&self, object: &<Self::Cat as Category>::Ob) -> Vec<Self::Section>;

    /// Restriction along a morphism f: V → U.
    fn restrict(
        &self,
        section: &Self::Section,
        morphism: &<Self::Cat as Category>::Mor,
    ) -> Self::Section;
}

// ============================================================================
// Sheaf
// ============================================================================

/// A sheaf: a presheaf satisfying the gluing axiom.
///
/// Laws:
///   1. Locality: if s,t ∈ F(U) agree on every element of a covering sieve, then s = t.
///   2. Gluing: compatible sections on a covering sieve glue to a global section.
pub trait Sheaf: Presheaf {
    type Topology: GrothendieckTopology<Cat = Self::Cat>;

    /// Check the locality axiom for a given covering.
    fn check_locality(
        &self,
        object: &<Self::Cat as Category>::Ob,
        covering: &[<Self::Cat as Category>::Mor],
        s: &Self::Section,
        t: &Self::Section,
    ) -> bool;

    /// Attempt to glue compatible sections.
    fn glue(
        &self,
        object: &<Self::Cat as Category>::Ob,
        covering: &[<Self::Cat as Category>::Mor],
        local_sections: &[Self::Section],
    ) -> Option<Self::Section>;
}

#[cfg(test)]
mod tests {
    use super::super::super::category_theory::category::{DiscreteCategory, DiscreteMor};
    use super::*;

    // ── Constant Presheaf: F(U) = {label} for all U ─────────

    struct ConstantPresheaf {
        label: String,
    }

    impl Presheaf for ConstantPresheaf {
        type Cat = DiscreteCategory<i32>;
        type Section = String;

        fn sections(&self, _object: &i32) -> Vec<String> {
            vec![self.label.clone()]
        }

        fn restrict(&self, section: &String, _morphism: &DiscreteMor<i32>) -> String {
            section.clone()
        }
    }

    // ── Discrete Topology: every sieve covers ────────────────

    struct DiscreteTopo;

    impl GrothendieckTopology for DiscreteTopo {
        type Cat = DiscreteCategory<i32>;

        fn is_covering(&self, _object: &i32, _sieve: &[DiscreteMor<i32>]) -> bool {
            true // discrete topology: every sieve is covering
        }
    }

    #[test]
    fn constant_presheaf_returns_single_section() {
        let psh = ConstantPresheaf { label: "s".into() };
        assert_eq!(psh.sections(&0), vec!["s".to_string()]);
    }

    #[test]
    fn constant_presheaf_returns_same_over_all_objects() {
        let psh = ConstantPresheaf { label: "x".into() };
        assert_eq!(psh.sections(&1), psh.sections(&99));
    }

    #[test]
    fn restrict_is_identity_for_constant_presheaf() {
        let psh = ConstantPresheaf { label: "s".into() };
        let section = "s".to_string();
        let mor = DiscreteMor { object: 5 };
        assert_eq!(psh.restrict(&section, &mor), section);
    }

    #[test]
    fn discrete_topology_always_covers() {
        let topo = DiscreteTopo;
        assert!(topo.is_covering(&42, &[]));
        assert!(topo.is_covering(&0, &[DiscreteMor { object: 0 }]));
    }

    #[test]
    fn presheaf_traits_exist() {
        fn _assert_presheaf<P: super::Presheaf>() {}
        fn _assert_sheaf<S: super::Sheaf>() {}
        fn _assert_topology<T: super::GrothendieckTopology>() {}
    }
}
