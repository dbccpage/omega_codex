// MonoidalCategory — Layer 4 of the algebra tower.
//
// A monoidal category (C, ⊗, I) with associator and unitors.
// Then BraidedMonoidal and SymmetricMonoidal as refinements.

use super::category::Category;

// ============================================================================
// Monoidal Category
// ============================================================================

/// A monoidal category: a category with a tensor product ⊗ and unit object I.
///
/// Laws (up to coherent natural isomorphism):
///   1. Associativity: (A ⊗ B) ⊗ C ≅ A ⊗ (B ⊗ C)
///   2. Left unit:  I ⊗ A ≅ A
///   3. Right unit: A ⊗ I ≅ A
///   4. Pentagon coherence for the associator
///   5. Triangle coherence for the unitors
pub trait MonoidalCategory: Category {
    /// Tensor product on objects: A ⊗ B.
    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob;

    /// Tensor product on morphisms: f ⊗ g.
    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor;

    /// The unit object I.
    fn unit_ob(&self) -> Self::Ob;

    /// Associator: α_{A,B,C} : (A ⊗ B) ⊗ C → A ⊗ (B ⊗ C).
    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor;

    /// Left unitor: λ_A : I ⊗ A → A.
    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor;

    /// Right unitor: ρ_A : A ⊗ I → A.
    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor;
}

// ============================================================================
// Braided Monoidal Category
// ============================================================================

/// A braided monoidal category: monoidal + braiding σ_{A,B}: A⊗B → B⊗A.
///
/// Law: hexagon coherence axioms.
pub trait BraidedMonoidal: MonoidalCategory {
    /// The braiding: σ_{A,B} : A ⊗ B → B ⊗ A.
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor;
}

// ============================================================================
// Symmetric Monoidal Category
// ============================================================================

/// A symmetric monoidal category: braided + σ_{B,A} ∘ σ_{A,B} = id.
///
/// Law: σ_{B,A} ∘ σ_{A,B} = id_{A⊗B}.
pub trait SymmetricMonoidal: BraidedMonoidal {
    /// Law witness: braiding is self-inverse.
    fn check_symmetry(&self, a: &Self::Ob, b: &Self::Ob) -> bool {
        let sigma_ab = self.braiding(a, b);
        let sigma_ba = self.braiding(b, a);
        let id_ab = self.id(&self.tensor_ob(a, b));
        self.compose(&sigma_ab, &sigma_ba)
            .map(|composed| composed == id_ab)
            .unwrap_or(false)
    }
}

// ============================================================================
// Closed Monoidal Category
// ============================================================================

/// A closed monoidal category: monoidal + internal hom [A, B].
///
/// Law: tensor-hom adjunction: Hom(A ⊗ B, C) ≅ Hom(A, [B, C]).
pub trait ClosedMonoidal: MonoidalCategory {
    /// Internal hom object [A, B].
    fn internal_hom(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob;

    /// Evaluation morphism: ev : [A, B] ⊗ A → B.
    fn eval(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor;
}

#[cfg(test)]
mod tests {
    use super::*;

    // ── Toy instance: SetMonoidal ─────────────────────────────
    // Objects = usize (representing set cardinality).
    // Morphisms = named arrows with src/tgt cardinality.
    // Tensor = product (multiplication of cardinalities).
    // Unit = 1 (singleton set).

    #[derive(Clone, Debug, PartialEq, Eq)]
    struct SetOb(usize);

    #[derive(Clone, Debug)]
    struct SetMor {
        name: String,
        src: usize,
        tgt: usize,
    }

    impl PartialEq for SetMor {
        fn eq(&self, other: &Self) -> bool {
            self.src == other.src && self.tgt == other.tgt
        }
    }

    impl Eq for SetMor {}

    #[derive(Clone)]
    struct SetMonoidal;

    impl Category for SetMonoidal {
        type Ob = SetOb;
        type Mor = SetMor;

        fn id(&self, x: &SetOb) -> SetMor {
            SetMor {
                name: format!("id_{}", x.0),
                src: x.0,
                tgt: x.0,
            }
        }
        fn src(&self, f: &SetMor) -> SetOb {
            SetOb(f.src)
        }
        fn tgt(&self, f: &SetMor) -> SetOb {
            SetOb(f.tgt)
        }
        fn compose(&self, f: &SetMor, g: &SetMor) -> Option<SetMor> {
            (f.tgt == g.src).then(|| SetMor {
                name: format!("{};{}", f.name, g.name),
                src: f.src,
                tgt: g.tgt,
            })
        }
    }

    impl MonoidalCategory for SetMonoidal {
        fn tensor_ob(&self, a: &SetOb, b: &SetOb) -> SetOb {
            SetOb(a.0 * b.0)
        }
        fn tensor_mor(&self, f: &SetMor, g: &SetMor) -> SetMor {
            SetMor {
                name: format!("{}⊗{}", f.name, g.name),
                src: f.src * g.src,
                tgt: f.tgt * g.tgt,
            }
        }
        fn unit_ob(&self) -> SetOb {
            SetOb(1)
        }
        fn associator(&self, a: &SetOb, b: &SetOb, c: &SetOb) -> SetMor {
            let s = (a.0 * b.0) * c.0;
            let t = a.0 * (b.0 * c.0);
            SetMor {
                name: format!("α_{}_{}_{}", a.0, b.0, c.0),
                src: s,
                tgt: t,
            }
        }
        fn left_unitor(&self, a: &SetOb) -> SetMor {
            SetMor {
                name: format!("λ_{}", a.0),
                src: 1 * a.0,
                tgt: a.0,
            }
        }
        fn right_unitor(&self, a: &SetOb) -> SetMor {
            SetMor {
                name: format!("ρ_{}", a.0),
                src: a.0 * 1,
                tgt: a.0,
            }
        }
    }

    impl BraidedMonoidal for SetMonoidal {
        fn braiding(&self, a: &SetOb, b: &SetOb) -> SetMor {
            SetMor {
                name: format!("σ_{}_{}", a.0, b.0),
                src: a.0 * b.0,
                tgt: b.0 * a.0,
            }
        }
    }

    impl SymmetricMonoidal for SetMonoidal {}

    // ── Law tests ────────────────────────────────────────────

    #[test]
    fn monoidal_left_unitor_law() {
        let cat = SetMonoidal;
        let a = SetOb(5);
        let lu = cat.left_unitor(&a);
        // Source is I ⊗ A
        assert_eq!(cat.src(&lu), cat.tensor_ob(&cat.unit_ob(), &a));
        // Target is A
        assert_eq!(cat.tgt(&lu), a);
    }

    #[test]
    fn monoidal_right_unitor_law() {
        let cat = SetMonoidal;
        let a = SetOb(3);
        let ru = cat.right_unitor(&a);
        assert_eq!(cat.src(&ru), cat.tensor_ob(&a, &cat.unit_ob()));
        assert_eq!(cat.tgt(&ru), a);
    }

    #[test]
    fn monoidal_associator_source_target() {
        let cat = SetMonoidal;
        let a = SetOb(2);
        let b = SetOb(3);
        let c = SetOb(5);
        let alpha = cat.associator(&a, &b, &c);
        assert_eq!(cat.src(&alpha), cat.tensor_ob(&cat.tensor_ob(&a, &b), &c));
        assert_eq!(cat.tgt(&alpha), cat.tensor_ob(&a, &cat.tensor_ob(&b, &c)));
    }

    #[test]
    fn symmetric_check_true() {
        let cat = SetMonoidal;
        let a = SetOb(2);
        let b = SetOb(3);
        // σ_{a,b} ; σ_{b,a} should have matching src/tgt = id_{a⊗b}
        // In our numeric model: 2*3 = 3*2 = 6, so symmetry holds structurally
        assert!(cat.check_symmetry(&a, &b));
    }

    #[test]
    fn tensor_product_is_multiplicative() {
        let cat = SetMonoidal;
        assert_eq!(cat.tensor_ob(&SetOb(2), &SetOb(3)), SetOb(6));
        assert_eq!(cat.tensor_ob(&SetOb(1), &SetOb(7)), SetOb(7));
        assert_eq!(cat.tensor_ob(&SetOb(0), &SetOb(5)), SetOb(0));
    }
}
