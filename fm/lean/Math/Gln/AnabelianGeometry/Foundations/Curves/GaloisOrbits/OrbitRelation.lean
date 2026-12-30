import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.ActionOnDivisors

noncomputable section

open Classical

namespace PadicSections.G.GaloisOrbitRelation

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.GaloisLiftDivisorAction PadicSections.G.OrbitCorrespondence

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

def R (C : Cv K Ω) (L : Set Ω) (V W : C.CurvePlace₂) : Prop :=
  ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ C.gp σ V = W

theorem inv_fix {L : Set Ω} {σ : Ω ≃ₐ[K] Ω} (hσ : ∀ c ∈ L, σ c = c) : ∀ c ∈ L, σ⁻¹ c = c := by
  intro c hc
  have h : σ⁻¹ (σ c) = c := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  rw [hσ c hc] at h
  exact h

theorem R_refl (hC : C.IsCurveModel) (L : Set Ω) (V : C.CurvePlace₂) : R C L V V :=
  ⟨1, fun _ _ => rfl, galoisPlaceAction_one hC V⟩

theorem R_symm (hC : C.IsCurveModel) {L : Set Ω} {V W : C.CurvePlace₂} (h : R C L V W) : R C L W V := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact ⟨σ⁻¹, inv_fix hσ, galoisPlaceAction_inv_apply hC σ V⟩

theorem R_trans (hC : C.IsCurveModel) {L : Set Ω} {U V W : C.CurvePlace₂} (h1 : R C L U V) (h2 : R C L V W) :
    R C L U W := by
  obtain ⟨σ, hσ, rfl⟩ := h1
  obtain ⟨τ, hτ, rfl⟩ := h2
  refine ⟨τ * σ, fun c hc => ?_, galoisPlaceAction_mul hC τ σ U⟩
  rw [AlgEquiv.mul_apply, hσ c hc, hτ c hc]

theorem D_eq {L : Set Ω} {D : C.Dv} (hD : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → C.gs σ D = D)
    {V W : C.CurvePlace₂} (h : R C L V W) : D W = D V := by
  obtain ⟨σ, hσ, rfl⟩ := h
  rw [← galoisDivisorAction_apply σ D V, hD σ hσ]

end PadicSections.G.GaloisOrbitRelation
