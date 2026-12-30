import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.SpecializationOfPoints
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def TrivialSpecialization (Ω : Type) [Field Ω] : Sp Ω where
  w := ⊤
  ρ := (⊤ : ValuationSubring Ω).subtype
  loc := ⟨fun a ha => by
    have h0 : (a : Ω) ≠ 0 := ha.ne_zero
    exact (Units.mk a ⟨(a : Ω)⁻¹, ValuationSubring.mem_top _⟩
      (Subtype.ext (mul_inv_cancel₀ h0)) (Subtype.ext (inv_mul_cancel₀ h0))).isUnit⟩

theorem trivialSpecialization_to {Ω : Type} [Field Ω] (a : Ω) : (TrivialSpecialization Ω).SpecializesTo₂ a a :=
  ⟨ValuationSubring.mem_top _, rfl⟩

theorem trivialSpecialization_ov {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) :
    (TrivialSpecialization Ω).IsSpecializationOver L := fun c _ => trivialSpecialization_to c

theorem ct_of_reduction_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L0 : IntermediateField K Ω) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (hR : C.IsCurveReductionAlong L0 s u rd rp) (P V : C.CurvePlace₂) (hP : rp P = V) : PlaceSpecializesTo C L0 s P V := by
  intro f hf hfV
  obtain ⟨hu, hrd⟩ := hR.2.2.2.1 f hf
  have hall : ∀ x, rp x = V → f ∈ x.1 := fun x hx => (hR.2.2.2.2.2.1 x f hf (hx ▸ hfV)).1
  have h8 := (hR.2.2.2.2.2.2.2.1 ⟨f, hu⟩ V hall).2 P hP
  simpa [hrd] using h8

theorem centre_self_of_over_pointField {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L0 : IntermediateField K Ω) (s : Sp Ω) (P : C.CurvePlace₂) (hs : s.IsSpecializationOver (C.ptF L0 P)) : PlaceSpecializesTo C L0 s P P := by
  intro f hf hfP
  exact hs _ (IntermediateField.subset_adjoin K _ (Or.inr ⟨f, hf, hfP, rfl⟩))

theorem specializationBetweenGenericPoints_holds : SpecializationBetweenGenericPoints := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF
  have hC0 : C.IsCurveModel := hC'.1
  have hG : C.IsGenericPointOver (C.ptF (k0 K k Ω) S.P₂) S.P₁ := hS'.2.2.2.2.2.1.2
  have hkL : (k0 K k Ω) ≤ C.ptF (k0 K k Ω) S.P₂ := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  obtain ⟨s, hext, hrp⟩ := (placeDivisorEleventhStatement_of jR_holds p K k Ω hp hU C hC0 (C.ptF (k0 K k Ω) S.P₂) S.P₁ hkL hG).1
    (TrivialSpecialization Ω) S.P₂ (trivialSpecialization_ov _)
  have hsL : s.IsSpecializationOver (C.ptF (k0 K k Ω) S.P₂) := fun c hc => hext c hc c (trivialSpecialization_to c)
  have hs0 : s.IsSpecializationOver (k0 K k Ω) := ov_of_ov_ptF C _ _ s hsL
  obtain ⟨u, rd, rp, hR⟩ := jR_holds p K k Ω hp hU C hC0 s hs0
  exact ⟨s, hsL, ct_of_reduction_eq C _ s u rd rp hR _ _ (hrp u rd rp hR), centre_self_of_over_pointField C _ s _ hsL⟩

end PadicSections.G
