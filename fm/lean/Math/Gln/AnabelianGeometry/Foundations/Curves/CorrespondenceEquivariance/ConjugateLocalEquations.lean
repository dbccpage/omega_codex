import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.ConjugatePointField

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem isDerivationOnValuesAt_of_galoisConj (hDe2 : DerivationStatementTwo) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C' : Cv K Ω}
    (hC' : C'.IsCurveModel) (Δ' : CoordinateDerivation₂ C') (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c) {P : C'.CurvePlace₂}
    {D : Ω → Ω} (hF : IsDerivationOnValuesAt C' (k0 K k Ω) (C'.gp σ P) Δ'.dr D) :
    IsDerivationOnValuesAt C' (k0 K k Ω) P Δ'.dr (fun a => σ.symm (D (σ a))) := by
  intro f hf
  have hdr := ((hDe2 p K k Ω hp hU C' hC' Δ').2.2.2 (k0 K k Ω)).2 f hf
  have h1 := hF f hf
  rw [value_galoisConj_place hC' σ hσ P hf, value_galoisConj_place hC' σ hσ P hdr] at h1
  show σ.symm (D (σ _)) = _
  rw [h1, AlgEquiv.symm_apply_apply]

theorem lf_galois_conj {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) {E E' : IntermediateField K Ω}
    (hE : ∀ a ∈ E, σ a ∈ E') (hE' : ∀ a ∈ E', σ.symm a ∈ E) {D : Ω → Ω} {δ : C.F → C.F}
    (hL : IsDerivationLiftToFunctions C E' D δ) :
    IsDerivationLiftToFunctions C E (fun a => σ.symm (D (σ a))) (fun f => (C.lift σ).σ.symm (δ ((C.lift σ).σ f))) := by
  refine ⟨fun a ha b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hL.1 _ (lift_mem_functionsOver hC σ hE ha) _ (lift_mem_functionsOver hC σ hE hb)
    refine ⟨lift_symm_mem_functionsOver hC σ hE' h1, ?_, ?_⟩
    · simp only [map_add, h2]
    · simp only [map_mul, h3, map_add, RingEquiv.symm_apply_apply]
  · simp only [GaloisActionLift.lift_alg C hC, hL.2 _ (hE a ha), GaloisActionLift.lift_symm_alg C hC]

theorem localEquations_of_galoisConj {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) {E E' : IntermediateField K Ω}
    (hE' : ∀ a ∈ E', σ.symm a ∈ E) {X : C.Dv} {g : C.CurvePlace₂ → C.F}
    (hg : IsLocalEquationFamilyOver C E' (C.gs σ X) g) : IsLocalEquationFamilyOver C E X (fun V => (C.lift σ).σ.symm (g (C.gp σ V))) := by
  intro V
  refine ⟨lift_symm_mem_functionsOver hC σ hE' (hg _).1, fun τ hτ => ?_⟩
  have h1 := (hg (C.gp σ V)).2 _ (DivisorPushAutomorphism.unif_push (C.lift σ) hτ)
  have e : C.gs σ X (C.gp σ V) = X V := B.HDiv.push_apply _ X V
  rw [e, ← map_zpow₀] at h1
  have h2 := (B.HPlace.push_eq_iff (C.lift σ) V _ _).1 h1
  rw [← map_zpow₀, RingEquiv.symm_apply_apply] at h2
  rw [← map_zpow₀]
  exact h2

end PadicSections.G.Mv
