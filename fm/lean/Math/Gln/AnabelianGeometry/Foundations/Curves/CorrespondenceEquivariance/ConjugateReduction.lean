import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.ConjugateSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.ActionOnPlaces

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem lift_symm_fixes_rational_function {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ c ∈ k0 K k Ω, σ c = c) {f : C.F} (hf : f ∈ C.FunctionSubfieldOver (k0 K k Ω)) :
    (C.lift σ).σ.symm f = f := by
  conv_lhs => rw [← lift_fixes_base_functions hC σ hσ f hf]
  exact RingEquiv.symm_apply_apply _ _

theorem value_galoisConj_place {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ c ∈ k0 K k Ω, σ c = c) (V : C.CurvePlace₂) {f : C.F} (hf : f ∈ C.FunctionSubfieldOver (k0 K k Ω)) :
    C.vl (C.gp σ V) f = σ (C.vl V f) :=
  PadicSections.G.GaloisLiftValuation.vl_gp_eq_of_lift_fixed C σ (GaloisActionLift.lift_alg C hC σ) V (lift_fixes_base_functions hC σ hσ f hf)

theorem mem_galoisConj_place_iff_of_rational {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ c ∈ k0 K k Ω, σ c = c) (V : C.CurvePlace₂) {f : C.F} (hf : f ∈ C.FunctionSubfieldOver (k0 K k Ω)) :
    f ∈ (C.gp σ V).1 ↔ f ∈ V.1 := by
  show (C.lift σ).σ.symm f ∈ V.1 ↔ f ∈ V.1
  rw [lift_symm_fixes_rational_function hC σ hσ hf]

theorem conjReduction_galoisConj_place (hJ8 : J8) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c) {s : Sp Ω}
    {u : ValuationSubring C.F} {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hs : s.IsSpecializationOver (k0 K k Ω))
    (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) {u₁ : ValuationSubring C.F} {rd₁ : u₁ →+* C.F}
    {rp₁ : C.CurvePlace₂ → C.CurvePlace₂} (hR₁ : C.IsCurveReductionAlong (k0 K k Ω) (ConjSpecialization s σ) u₁ rd₁ rp₁) (x : C.CurvePlace₂) :
    rp₁ (C.gp σ x) = rp x := by
  have H := (hJ8 p K k Ω hp hU C hC s u rd rp hs hR).1 x (rp x)
  have H₁ := (hJ8 p K k Ω hp hU C hC _ u₁ rd₁ rp₁ (conjSpecialization_ov s σ hσ hs) hR₁).1 (C.gp σ x) (rp x)
  refine H₁.2 fun f hf hfW => ?_
  obtain ⟨h1, h2⟩ := H.1 rfl f hf hfW
  refine ⟨(mem_galoisConj_place_iff_of_rational hC σ hσ x hf).2 h1, ?_⟩
  rw [value_galoisConj_place hC σ hσ x hf, conjSpecialization_specializesTo_iff]
  exact h2

end PadicSections.G.Mv
