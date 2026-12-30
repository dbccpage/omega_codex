import Mathlib

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.TrdegAlgebraicBound

theorem trdeg_le_of_alg (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (Φ : IntermediateField F Ω)
    (S : Set Ω) (hS : ∀ a ∈ S, IsAlgebraic Φ a) :
    Algebra.trdeg F (IntermediateField.adjoin F S) ≤ Algebra.trdeg F Φ := by
  have halg : Algebra.IsAlgebraic Φ (IntermediateField.adjoin Φ S) :=
    IntermediateField.isAlgebraic_adjoin fun x hx => (hS x hx).isIntegral
  have : FaithfulSMul F Φ := (faithfulSMul_iff_algebraMap_injective F _).mpr (algebraMap F Φ).injective
  have : FaithfulSMul Φ (IntermediateField.adjoin Φ S) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap Φ (IntermediateField.adjoin Φ S)).injective
  have e := trdeg_add_eq F Φ (A := IntermediateField.adjoin Φ S)
  rw [trdeg_eq_zero (R := Φ) (A := IntermediateField.adjoin Φ S), add_zero] at e
  rw [e]
  have hle : ∀ a ∈ IntermediateField.adjoin F S, a ∈ IntermediateField.adjoin Φ S := by
    intro a ha
    have h2 : IntermediateField.adjoin F S ≤ (IntermediateField.adjoin Φ S).restrictScalars F :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin Φ S)
    exact h2 ha
  let ι : IntermediateField.adjoin F S →ₐ[F] IntermediateField.adjoin Φ S :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine trdeg_le_of_injective ι ?_
  intro a b hab
  apply Subtype.ext
  have e := congrArg Subtype.val hab
  exact e

end PadicSections.G.TrdegAlgebraicBound
