// Adjunction — Layer 4 of the algebra tower.
//
// A categorical adjunction L ⊣ R between categories C and D,
// consisting of functors L: C → D and R: D → C with
// unit η and counit ε natural transformations.

use super::category::Category;

/// Marker trait: this module is algebraic/diagnostic only.
/// MUST NOT be used in acceptance or search decisions.
pub trait AlgebraicLaw {}

/// Witness struct for boundaries.
pub struct BoundaryWitness {
    pub holds: bool,
}

/// Witness struct for triangle identities.
pub struct TriangleWitness {
    pub holds: bool,
}

/// A categorical adjunction: L ⊣ R where L: C → D and R: D → C.
///
/// Laws (triangle identities):
///   1. ε_{L(A)} ∘ L(η_A) = id_{L(A)}   for all A in C
///   2. R(ε_B) ∘ η_{R(B)} = id_{R(B)}   for all B in D
pub trait Adjunction: AlgebraicLaw {
    type C: Category;
    type D: Category;

    // ── Functor L: C → D ─────────────────────────────────────

    /// Left adjoint on objects: L(x).
    fn left_ob(&self, x: &<Self::C as Category>::Ob) -> <Self::D as Category>::Ob;

    /// Left adjoint on morphisms: L(f).
    fn left_mor(&self, f: &<Self::C as Category>::Mor) -> <Self::D as Category>::Mor;

    // ── Functor R: D → C ─────────────────────────────────────

    /// Right adjoint on objects: R(y).
    fn right_ob(&self, y: &<Self::D as Category>::Ob) -> <Self::C as Category>::Ob;

    /// Right adjoint on morphisms: R(g).
    fn right_mor(&self, g: &<Self::D as Category>::Mor) -> <Self::C as Category>::Mor;

    // ── Natural transformations ──────────────────────────────

    /// Unit: η_A : A → R(L(A)) in C.
    fn unit_at(&self, a: &<Self::C as Category>::Ob) -> <Self::C as Category>::Mor;

    /// Counit: ε_B : L(R(B)) → B in D.
    fn counit_at(&self, b: &<Self::D as Category>::Ob) -> <Self::D as Category>::Mor;

    // ── Law witnesses (default implementations) ──────────────

    /// Check: src(η_A) = A and tgt(η_A) = R(L(A)).
    fn check_unit_boundaries(
        &self,
        cat_c: &Self::C,
        a: &<Self::C as Category>::Ob,
    ) -> BoundaryWitness {
        let eta = self.unit_at(a);
        let rla = self.right_ob(&self.left_ob(a));
        let holds = cat_c.src(&eta) == *a && cat_c.tgt(&eta) == rla;
        BoundaryWitness { holds }
    }

    /// Check: src(ε_B) = L(R(B)) and tgt(ε_B) = B.
    fn check_counit_boundaries(
        &self,
        cat_d: &Self::D,
        b: &<Self::D as Category>::Ob,
    ) -> BoundaryWitness {
        let eps = self.counit_at(b);
        let lrb = self.left_ob(&self.right_ob(b));
        let holds = cat_d.src(&eps) == lrb && cat_d.tgt(&eps) == *b;
        BoundaryWitness { holds }
    }

    /// Triangle identity 1: ε_{L(A)} ∘ L(η_A) = id_{L(A)}.
    fn check_triangle_1(&self, cat_d: &Self::D, a: &<Self::C as Category>::Ob) -> TriangleWitness {
        let la = self.left_ob(a);
        let l_eta = self.left_mor(&self.unit_at(a));
        let eps_la = self.counit_at(&la);
        let id_la = cat_d.id(&la);
        let holds = cat_d
            .compose(&l_eta, &eps_la)
            .map(|composed| composed == id_la)
            .unwrap_or(false);
        TriangleWitness { holds }
    }

    /// Triangle identity 2: R(ε_B) ∘ η_{R(B)} = id_{R(B)}.
    fn check_triangle_2(&self, cat_c: &Self::C, b: &<Self::D as Category>::Ob) -> TriangleWitness {
        let rb = self.right_ob(b);
        let eta_rb = self.unit_at(&rb);
        let r_eps = self.right_mor(&self.counit_at(b));
        let id_rb = cat_c.id(&rb);
        let holds = cat_c
            .compose(&eta_rb, &r_eps)
            .map(|composed| composed == id_rb)
            .unwrap_or(false);
        TriangleWitness { holds }
    }
}

#[cfg(test)]
mod tests {
    use super::super::category::{DiscreteCategory, DiscreteMor};
    use super::*;

    // ── Valid: Identity adjunction L = R = Id ────────────────

    struct IdentityAdjunction;

    impl AlgebraicLaw for IdentityAdjunction {}

    impl Adjunction for IdentityAdjunction {
        type C = DiscreteCategory<i32>;
        type D = DiscreteCategory<i32>;

        fn left_ob(&self, x: &i32) -> i32 {
            *x
        }
        fn left_mor(&self, f: &DiscreteMor<i32>) -> DiscreteMor<i32> {
            f.clone()
        }
        fn right_ob(&self, y: &i32) -> i32 {
            *y
        }
        fn right_mor(&self, g: &DiscreteMor<i32>) -> DiscreteMor<i32> {
            g.clone()
        }
        fn unit_at(&self, a: &i32) -> DiscreteMor<i32> {
            DiscreteMor { object: *a }
        }
        fn counit_at(&self, b: &i32) -> DiscreteMor<i32> {
            DiscreteMor { object: *b }
        }
    }

    #[test]
    fn identity_adjunction_unit_boundary() {
        let adj = IdentityAdjunction;
        let cat = DiscreteCategory::<i32>::new();
        assert!(adj.check_unit_boundaries(&cat, &5).holds);
        assert!(adj.check_unit_boundaries(&cat, &-3).holds);
    }

    #[test]
    fn identity_adjunction_counit_boundary() {
        let adj = IdentityAdjunction;
        let cat = DiscreteCategory::<i32>::new();
        assert!(adj.check_counit_boundaries(&cat, &7).holds);
        assert!(adj.check_counit_boundaries(&cat, &0).holds);
    }

    #[test]
    fn identity_adjunction_triangle_1_holds() {
        let adj = IdentityAdjunction;
        let cat = DiscreteCategory::<i32>::new();
        assert!(adj.check_triangle_1(&cat, &42).holds);
        assert!(adj.check_triangle_1(&cat, &-1).holds);
    }

    #[test]
    fn identity_adjunction_triangle_2_holds() {
        let adj = IdentityAdjunction;
        let cat = DiscreteCategory::<i32>::new();
        assert!(adj.check_triangle_2(&cat, &42).holds);
        assert!(adj.check_triangle_2(&cat, &0).holds);
    }

    #[test]
    fn identity_adjunction_left_right_roundtrip() {
        let adj = IdentityAdjunction;
        assert_eq!(adj.right_ob(&adj.left_ob(&42)), 42);
        assert_eq!(adj.left_ob(&adj.right_ob(&13)), 13);
    }

    // ── Broken: adjunction where L(η_A) maps to wrong object ─

    struct BrokenAdjunction;

    impl AlgebraicLaw for BrokenAdjunction {}

    impl Adjunction for BrokenAdjunction {
        type C = DiscreteCategory<i32>;
        type D = DiscreteCategory<i32>;

        fn left_ob(&self, x: &i32) -> i32 {
            *x
        }
        fn left_mor(&self, _f: &DiscreteMor<i32>) -> DiscreteMor<i32> {
            // Broken: always maps to object 999 regardless of input
            DiscreteMor { object: 999 }
        }
        fn right_ob(&self, y: &i32) -> i32 {
            *y
        }
        fn right_mor(&self, g: &DiscreteMor<i32>) -> DiscreteMor<i32> {
            g.clone()
        }
        fn unit_at(&self, a: &i32) -> DiscreteMor<i32> {
            DiscreteMor { object: *a }
        }
        fn counit_at(&self, b: &i32) -> DiscreteMor<i32> {
            DiscreteMor { object: *b }
        }
    }

    #[test]
    fn broken_adjunction_fails_triangle_1() {
        let adj = BrokenAdjunction;
        let cat = DiscreteCategory::<i32>::new();
        // L(η_A) maps to 999, so ε_{L(A)} ∘ L(η_A) can't compose → fails
        assert!(!adj.check_triangle_1(&cat, &5).holds);
    }

    #[test]
    fn broken_adjunction_unit_boundary_still_passes() {
        // Unit/counit boundaries are correct — only functor action is broken
        let adj = BrokenAdjunction;
        let cat = DiscreteCategory::<i32>::new();
        assert!(adj.check_unit_boundaries(&cat, &5).holds);
    }
}
