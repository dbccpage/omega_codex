import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InfiniteFibre.QuotientRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.InfiniteFibre.UnitAlmostEverywhere
import Gln.AnabelianGeometry.Foundations.Curves.InfiniteFibre.SeparatingSections
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section FiF

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem PairSpecialisationReduction.sp2 (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω} (hC₁ : C₁.IsCurveModel)
    (hC₂ : C₂.IsCurveModel) {L L' : IntermediateField K Ω} (hk : k0 K k Ω ≤ L) (hLL' : L ≤ L')
    {P₁ : C₁.CurvePlace₂} {P₂ : C₂.CurvePlace₂} (hP₁ : C₁.IsGenericPointOver L P₁) (hP₁L' : C₁.ptF (k0 K k Ω) P₁ ≤ L')
    (hP₂ : C₂.IsGenericPointOver L' P₂) (V₁ : C₁.CurvePlace₂) (V₂ : C₂.CurvePlace₂) :
    ∃ s : Sp Ω, s.IsSpecializationOver L ∧
      (∀ (u : ValuationSubring C₁.F) (rd : u →+* C₁.F) (rp : C₁.CurvePlace₂ → C₁.CurvePlace₂),
        C₁.IsCurveReductionAlong (k0 K k Ω) s u rd rp → rp P₁ = V₁) ∧
      (∀ (u : ValuationSubring C₂.F) (rd : u →+* C₂.F) (rp : C₂.CurvePlace₂ → C₂.CurvePlace₂),
        C₂.IsCurveReductionAlong (k0 K k Ω) s u rd rp → rp P₂ = V₂) := by
  have hXt : PlaceDivisorEleventhStatement := placeDivisorEleventhStatement_of jR_holds
  obtain ⟨s₁, hag₁, hrp₁⟩ := (hXt p K k Ω hp hU C₁ hC₁ L P₁ hk hP₁).1 (BaseSpecialization.sp0 Ω) V₁
    (fun c _ => BaseSpecialization.identitySpecialization_to_self c)
  have hs₁L : s₁.IsSpecializationOver L := fun c hc => hag₁ c hc c (BaseSpecialization.identitySpecialization_to_self c)
  have hs₁k : s₁.IsSpecializationOver (k0 K k Ω) := fun c hc => hs₁L c (hk hc)
  obtain ⟨s, hag, hrp⟩ := (hXt p K k Ω hp hU C₂ hC₂ L' P₂ (hk.trans hLL') hP₂).1 s₁ V₂ hs₁k
  have hsL : s.IsSpecializationOver L := fun c hc => hag c (hLL' hc) c (hs₁L c hc)
  have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  refine ⟨s, hsL, fun u rd rp hRj => ?_, hrp⟩
  obtain ⟨u₁, rd₁, rp₁, hRj₁⟩ := jR_holds p K k Ω hp hU C₁ hC₁ s₁ hs₁k
  have e₁ : rp₁ P₁ = V₁ := hrp₁ u₁ rd₁ rp₁ hRj₁
  have hJ₁ := ((PadicSections.G.JacobianConstruction.j8 p K k Ω hp hU C₁ hC₁ s₁ u₁ rd₁ rp₁ hs₁k hRj₁).1 P₁ V₁).mp e₁
  refine ((PadicSections.G.JacobianConstruction.j8 p K k Ω hp hU C₁ hC₁ s u rd rp hsk hRj).1 P₁ V₁).mpr fun f hf hfV => ?_
  obtain ⟨hfP, hTo⟩ := hJ₁ f hf hfV
  refine ⟨hfP, hag _ (hP₁L' ?_) _ hTo⟩
  exact IntermediateField.subset_adjoin K _ (Or.inr ⟨f, hf, hfP, rfl⟩)

theorem PairSpecialisationReduction.red {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C₁ C₂ : Cv K Ω}
    {π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM₁ : Mor k C₁ T π₁) (hM₂ : Mor k C₂ T π₂)
    {s : Sp Ω} (hsk : s.IsSpecializationOver (k0 K k Ω)) {u₁ : ValuationSubring C₁.F} {rd₁ : u₁ →+* C₁.F}
    {rp₁ : C₁.CurvePlace₂ → C₁.CurvePlace₂} (hR₁ : C₁.IsCurveReductionAlong (k0 K k Ω) s u₁ rd₁ rp₁) {u₂ : ValuationSubring C₂.F}
    {rd₂ : u₂ →+* C₂.F} {rp₂ : C₂.CurvePlace₂ → C₂.CurvePlace₂} (hR₂ : C₂.IsCurveReductionAlong (k0 K k Ω) s u₂ rd₂ rp₂)
    {P₁ : C₁.CurvePlace₂} {P₂ : C₂.CurvePlace₂} {y₁ y₂ x : T.M} (hy₁ : π₁ P₁ = ZarhinThetaJacobians.cl T y₁) (hy₂ : π₂ P₂ = ZarhinThetaJacobians.cl T y₂)
    (hx : π₁ (rp₁ P₁) + π₂ (rp₂ P₂) = ZarhinThetaJacobians.cl T x) : T.red s (y₁ + y₂) - x ∈ T.Λ := by
  have e1 := (hM₁ P₁ y₁ hy₁).2.2 s u₁ rd₁ rp₁ hsk hR₁
  have e2 := (hM₂ P₂ y₂ hy₂).2.2 s u₂ rd₂ rp₂ hsk hR₂
  rw [e1, e2] at hx
  have : ZarhinThetaJacobians.cl T (T.red s (y₁ + y₂)) = ZarhinThetaJacobians.cl T x := by
    rw [map_add]; exact hx
  have h2 := (QuotientAddGroup.eq (s := T.Λ)).mp this.symm
  have e : T.red s (y₁ + y₂) - x = -x + T.red s (y₁ + y₂) := by abel
  rw [e]; exact h2

end FiF

end PadicSections.G.Mv
