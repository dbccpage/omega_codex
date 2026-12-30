import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.FieldDegreeBound

noncomputable section

namespace PadicSections
namespace H

open B V

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem adjoin_singleton_inv_eq₂ (x : FE) :
    IntermediateField.adjoin E ({x⁻¹} : Set FE) = IntermediateField.adjoin E ({x} : Set FE) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self E x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := inv_mem (IntermediateField.mem_adjoin_simple_self E x⁻¹)
    rwa [inv_inv] at this

theorem finrank_congr_intermediateField {K1 K2 : IntermediateField E FE} (h : K1 = K2) :
    Module.finrank K1 FE = Module.finrank K2 FE := by
  subst h; rfl

theorem isDivOf_inv₁₄ {f : FE} {Df : HDiv E FE} (h : IsDivOf E FE f Df) :
    IsDivOf E FE f⁻¹ (-Df) := fun V t ht => by
  rw [map_inv₀, h V t ht, Finsupp.neg_apply, zpow_neg]

theorem deg_poleDivisor_eq_finrank (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) (hZ : HasZeroDegreeBound E FE)
    {x : FE} (hx : Transcendental E x) {Dx : HDiv E FE} (hDx : IsDivOf E FE x Dx) :
    HDiv.deg (DivisorPosPart₃ (-Dx)) =
      (Module.finrank (IntermediateField.adjoin E ({x} : Set FE)) FE : ℤ) := by
  have h1 := (finrank_adjoin_le_deg_poleDivisor hF hP hZ hx hDx).2
  have h2 := hZ x⁻¹ (transcendental_inv_of_transcendental₂ hx) (DivisorPosPart₃ (-Dx)) (divisorPosPart₃_nonneg _) (by
    intro V t ht hV
    rw [divisorPosPart₃_apply] at hV ⊢
    rw [isDivOf_inv₁₄ hDx V t ht]
    have e : max ((-Dx) V) 0 = (-Dx) V := by
      rcases le_total ((-Dx) V) 0 with h | h
      · rw [max_eq_right h] at hV; exact absurd hV (lt_irrefl 0)
      · exact max_eq_left h
    rw [e])
  rw [finrank_congr_intermediateField (adjoin_singleton_inv_eq₂ x)] at h2
  omega

theorem deg_principal_eq_zero_of_zeroDegreeBound (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) (hZ : HasZeroDegreeBound E FE)
    {f : FE} (hf : f ≠ 0) {Df : HDiv E FE} (h : IsDivOf E FE f Df) : HDiv.deg Df = 0 := by
  by_cases ha : IsAlgebraic E f
  · obtain ⟨c, rfl⟩ := hF.2.2 f ha
    have hc : c ≠ 0 := by rintro rfl; exact hf (map_zero _)
    rw [divisor_eq_zero_of_isDivOf_const (fun V => (hP V).1.imp fun _ h => h.1) hc h, CPMove_deg_zero]
  · have h1 := deg_poleDivisor_eq_finrank hF hP hZ ha h
    have h2 := deg_poleDivisor_eq_finrank hF hP hZ (transcendental_inv_of_transcendental₂ ha) (isDivOf_inv₁₄ h)
    rw [neg_neg, finrank_congr_intermediateField (adjoin_singleton_inv_eq₂ f)] at h2
    have e := divisorPosPart₃_sub Df
    have h3 := CPMove_deg_sub (DivisorPosPart₃ Df) (DivisorPosPart₃ (-Df))
    rw [e] at h3
    omega

end H
end PadicSections
