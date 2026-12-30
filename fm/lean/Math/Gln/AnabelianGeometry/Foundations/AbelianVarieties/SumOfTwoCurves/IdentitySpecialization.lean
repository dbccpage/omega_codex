import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.Reduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def BaseSpecialization.sp0 (Ω : Type) [Field Ω] : Sp Ω where
  w := ⊤
  ρ := (⊤ : ValuationSubring Ω).subtype
  loc := ⟨fun a ha => by
    have h0 : (a : Ω) ≠ 0 := ha.ne_zero
    exact IsUnit.of_mul_eq_one (b := (⟨(a : Ω)⁻¹, trivial⟩ : (⊤ : ValuationSubring Ω))) (Subtype.ext (mul_inv_cancel₀ h0))⟩

theorem BaseSpecialization.identitySpecialization_to_self {Ω : Type} [Field Ω] (c : Ω) : (BaseSpecialization.sp0 Ω).SpecializesTo₂ c c :=
  ⟨trivial, rfl⟩

theorem exists_add_eq_class (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C₁ C₂ : Cv K Ω} (hC₁ : C₁.IsCurveModel)
    (hC₂ : C₂.IsCurveModel) {π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM₁ : Mor k C₁ T π₁)
    (hM₂ : Mor k C₂ T π₂) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (hk : k0 K k Ω ≤ L) {y : T.M}
    (hy : T.IsFixedOverSubfield L y) {W₁ : C₁.CurvePlace₂} {W₂ : C₂.CurvePlace₂} (hW : C₁.IsGenericPointOver L W₁)
    (hs : π₁ W₁ + π₂ W₂ = ZarhinThetaJacobians.cl T y) : ∀ V₁ : C₁.CurvePlace₂, ∃ V₂ : C₂.CurvePlace₂, π₁ V₁ + π₂ V₂ = ZarhinThetaJacobians.cl T y := by
  intro V₁
  obtain ⟨s, hag, hrp⟩ := (hXt p K k Ω hp hU C₁ hC₁ L W₁ hk hW).1 (BaseSpecialization.sp0 Ω) V₁
    (fun c _ => BaseSpecialization.identitySpecialization_to_self c)
  have hsL : s.IsSpecializationOver L := fun c hc => hag c hc c (BaseSpecialization.identitySpecialization_to_self c)
  have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  obtain ⟨u, rd, rp, hRj⟩ := hJR p K k Ω hp hU C₁ hC₁ s hsk
  obtain ⟨u₂, rd₂, rp₂, hRj₂⟩ := hJR p K k Ω hp hU C₂ hC₂ s hsk
  obtain ⟨y₁, hy₁⟩ := QuotientAddGroup.mk_surjective (π₁ W₁)
  obtain ⟨y₂, hy₂⟩ := QuotientAddGroup.mk_surjective (π₂ W₂)
  refine ⟨rp₂ W₂, ?_⟩
  have e1 : π₁ (rp W₁) = ZarhinThetaJacobians.cl T (T.red s y₁) := (hM₁ W₁ y₁ hy₁.symm).2.2 s u rd rp hsk hRj
  have e2 : π₂ (rp₂ W₂) = ZarhinThetaJacobians.cl T (T.red s y₂) := (hM₂ W₂ y₂ hy₂.symm).2.2 s u₂ rd₂ rp₂ hsk hRj₂
  rw [← hrp u rd rp hRj, e1, e2]
  have hΛ : y₁ + y₂ - y ∈ T.Λ := by
    have : ZarhinThetaJacobians.cl T (y₁ + y₂) = ZarhinThetaJacobians.cl T y := by
      rw [← hs, ← hy₁, ← hy₂]; rfl
    have := (QuotientAddGroup.eq (s := T.Λ)).mp this
    have h2 : y₁ + y₂ - y = -(-(y₁ + y₂) + y) := by abel
    rw [h2]; exact T.Λ.neg_mem this
  have hr := (hT.o8 s hsk).1 _ hΛ
  have hry : T.red s y = y := (hT.o6a L hL y hy).2 s hsL
  rw [map_sub, map_add, hry] at hr
  show ZarhinThetaJacobians.cl T (T.red s y₁) + ZarhinThetaJacobians.cl T (T.red s y₂) = ZarhinThetaJacobians.cl T y
  rw [← QuotientAddGroup.mk_add]
  refine (QuotientAddGroup.eq (s := T.Λ)).mpr ?_
  have h3 : -(T.red s y₁ + T.red s y₂) + y = -(T.red s y₁ + T.red s y₂ - y) := by abel
  rw [h3]; exact T.Λ.neg_mem hr

end PadicSections.G.Mv
