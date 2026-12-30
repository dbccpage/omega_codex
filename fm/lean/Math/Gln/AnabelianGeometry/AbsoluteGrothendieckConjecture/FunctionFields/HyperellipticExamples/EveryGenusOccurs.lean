import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.HyperellipticGenus

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

theorem in_irred {g : ℕ} {q : Polynomial k} (hd : q.natDegree = 2 * g + 1) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (algebraMap (Polynomial k) (RatFunc k) q)) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Polynomial.natDegree_X_pow_sub_C]; simp
  · intro r hr
    apply in_no_sqrt hd r
    simpa [sub_eq_zero] using hr

theorem in_root_sq (Q : RatFunc k) : (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C Q)) ^ 2 =
    algebraMap (RatFunc k) (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C Q)) Q := by
  have h := AdjoinRoot.aeval_eq (f := Polynomial.X ^ 2 - Polynomial.C Q) (Polynomial.X ^ 2 - Polynomial.C Q)
  rw [AdjoinRoot.mk_self, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h
  exact h

theorem in_root_top (Q : RatFunc k) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C Q))] :
    (RatFunc k)⟮AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C Q)⟯ = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have : z ∈ Algebra.adjoin (RatFunc k)
      ({AdjoinRoot.root _} : Set (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C Q))) := by
    rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
  exact IntermediateField.algebra_adjoin_le_adjoin (RatFunc k) _ this

theorem in_instEx (g : ℕ) : ∃ (F : Type) (_ : Field F) (_ : Algebra (RatFunc k) F)
    (_ : FiniteDimensional (RatFunc k) F) (_ : Algebra k F) (_ : IsScalarTower k (RatFunc k) F),
      gen k F = g := by
  have hd : (Polynomial.X ^ (2 * g + 1) - Polynomial.C 1 : Polynomial k).natDegree = 2 * g + 1 :=
    Polynomial.natDegree_X_pow_sub_C
  have hsep : (Polynomial.X ^ (2 * g + 1) - Polynomial.C 1 : Polynomial k).Separable :=
    Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.2 (by omega)) one_ne_zero
  have hirr := in_irred hd
  haveI := Fact.mk hirr
  haveI : FiniteDimensional (RatFunc k) (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C
      (algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ (2 * g + 1) - Polynomial.C 1)))) :=
    (AdjoinRoot.powerBasis hirr.ne_zero).finite
  refine ⟨AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C
      (algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ (2 * g + 1) - Polynomial.C 1))),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact in_main hsep hd (in_root_sq _) (in_root_top _)

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
