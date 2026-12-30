import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrbitReduction.ReductionCriterion
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction

noncomputable section

open Classical

namespace PadicSections.G.GaloisLiftValuation

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ValuationReductionCriterion

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem lift_fix (hM : C.IsCurveModel) (L0 : IntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ c ∈ L0, σ c = c) : ∀ f ∈ C.FunctionSubfieldOver L0, (C.lift σ).σ f = f := by
  obtain ⟨hl1, hl2⟩ := hM.2.2.2.2.2.2.1 σ
  intro f hf
  have hle : C.FunctionSubfieldOver L0 ≤ RingHom.eqLocusField (C.lift σ).σ.toRingHom (RingHom.id C.F) := by
    apply Subfield.closure_le.mpr
    rintro x (hx | ⟨c, hc, rfl⟩)
    · exact hl2 x hx
    · show (C.lift σ).σ (algebraMap Ω C.F c) = algebraMap Ω C.F c
      rw [hl1, hσ c hc]
  exact hle hf

theorem val_push_iff (σ : Ω ≃ₐ[K] Ω)
    (hl1 : ∀ a : Ω, (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F (σ a))
    (V : C.CurvePlace₂) {f : C.F} (hf : (C.lift σ).σ f = f) (c : Ω) :
    (C.gp σ V).1.valuation (f - algebraMap Ω C.F c) < 1 ↔
      V.1.valuation (f - algebraMap Ω C.F (σ.symm c)) < 1 := by
  have key : (C.lift σ).σ.symm (f - algebraMap Ω C.F c) = f - algebraMap Ω C.F (σ.symm c) := by
    rw [RingEquiv.symm_apply_eq, map_sub, hf, hl1, AlgEquiv.apply_symm_apply]
  rw [val_lt_one_iff, val_lt_one_iff]
  have hmem : ∀ x : C.F, x ∈ (C.gp σ V).1 ↔ (C.lift σ).σ.symm x ∈ V.1 := fun x => Iff.rfl
  rw [hmem, map_inv₀, key]
  constructor
  · rintro (h | h)
    · left
      have := congrArg (C.lift σ).σ.symm h
      rwa [key, map_zero] at this
    · exact Or.inr h
  · rintro (h | h)
    · left
      have h2 : (C.lift σ).σ.symm (f - algebraMap Ω C.F c) = 0 := by rw [key, h]
      exact (RingEquiv.map_eq_zero_iff _).mp h2
    · exact Or.inr h

theorem vl_gp_eq_of_lift_fixed (σ : Ω ≃ₐ[K] Ω)
    (hl1 : ∀ a : Ω, (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F (σ a))
    (V : C.CurvePlace₂) {f : C.F} (hf : (C.lift σ).σ f = f) : C.vl (C.gp σ V) f = σ (C.vl V f) := by
  by_cases hex : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1
  · obtain ⟨a, ha⟩ := hex
    rw [value_eq_of_valuation_sub_lt_one₄ C ha]
    apply value_eq_of_valuation_sub_lt_one₄
    rw [val_push_iff C σ hl1 V hf, AlgEquiv.symm_apply_apply]
    exact ha
  · have h0 : C.vl V f = 0 := by unfold Cv.vl; rw [dif_neg hex]
    rw [h0, map_zero]
    unfold Cv.vl
    rw [dif_neg]
    rintro ⟨c, hc⟩
    exact hex ⟨σ.symm c, (val_push_iff C σ hl1 V hf c).mp hc⟩

theorem mem_galoisPlaceAction_iff_of_fixed (σ : Ω ≃ₐ[K] Ω) (V : C.CurvePlace₂) {f : C.F} (hf : (C.lift σ).σ f = f) :
    f ∈ (C.gp σ V).1 ↔ f ∈ V.1 := by
  have : (C.lift σ).σ.symm f = f := by rw [RingEquiv.symm_apply_eq, hf]
  show (C.lift σ).σ.symm f ∈ V.1 ↔ _
  rw [this]

end PadicSections.G.GaloisLiftValuation
