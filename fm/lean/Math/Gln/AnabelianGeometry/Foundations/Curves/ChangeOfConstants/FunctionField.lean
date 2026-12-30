import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.InvariantsReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k₀ k₁ F : Type} [Field k₀] [Field k₁] [Field F] [Algebra k₀ F] [Algebra k₁ F]

theorem constantsEquivFunField_alg (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x)
    {a : F} (ha : IsAlgebraic k₁ a) : IsAlgebraic k₀ a := by
  obtain ⟨p, hp, hpa⟩ := ha
  refine ⟨p.map e.symm.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).2 hp, ?_⟩
  have hc : (algebraMap k₀ F).comp e.symm.toRingHom = algebraMap k₁ F :=
    RingHom.ext (algebraMap_symm_of_constantsEquiv e he)
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.aeval_def]
  exact hpa

theorem constantsEquivFunField_range (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x) :
    Set.range (algebraMap k₀ F) = Set.range (algebraMap k₁ F) := by
  ext a
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨e c, he c⟩
  · rintro ⟨c, rfl⟩; exact ⟨e.symm c, algebraMap_symm_of_constantsEquiv e he c⟩

theorem constantsEquivFunField_adj (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x)
    (S : Set F) :
    (IntermediateField.adjoin k₀ S).toSubfield = (IntermediateField.adjoin k₁ S).toSubfield := by
  rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield,
    constantsEquivFunField_range e he]

end

theorem constantsEquivFunField_holds : ConstantsEquivFunField := by
  intro k₀ k₁ F _ _ _ _ _ e he h1
  obtain ⟨⟨S, hS⟩, ⟨x, hxt, hxa⟩, hcl⟩ := h1
  have hS0 := constantsEquivFunField_adj e he (S : Set F)
  have hx0 := constantsEquivFunField_adj e he ({x} : Set F)
  refine ⟨⟨S, ?_⟩, ⟨x, ?_, ?_⟩, ?_⟩
  · rw [eq_top_iff]
    intro a _
    have ha : a ∈ IntermediateField.adjoin k₁ (S : Set F) := by
      rw [hS]; trivial
    have hb : a ∈ (IntermediateField.adjoin k₁ (S : Set F)).toSubfield := ha
    rw [← hS0] at hb
    exact hb
  · intro ha
    exact hxt (constantsEquivFunField_alg e.symm (algebraMap_symm_of_constantsEquiv e he) ha)
  · let E : IntermediateField.adjoin k₀ ({x} : Set F) ≃+* IntermediateField.adjoin k₁ ({x} : Set F) :=
      { toFun := fun a => ⟨a.1, by
          have h2 : a.1 ∈ (IntermediateField.adjoin k₀ ({x} : Set F)).toSubfield := a.2
          rw [hx0] at h2; exact h2⟩
        invFun := fun a => ⟨a.1, by
          have h2 : a.1 ∈ (IntermediateField.adjoin k₁ ({x} : Set F)).toSubfield := a.2
          rw [← hx0] at h2; exact h2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    exact ⟨fun a => constantsEquivFunField_alg E (fun _ => rfl) (hxa.isAlgebraic a)⟩
  · intro a ha
    rw [constantsEquivFunField_range e he]
    exact hcl a (constantsEquivFunField_alg e.symm (algebraMap_symm_of_constantsEquiv e he) ha)

end G
end PadicSections

end
