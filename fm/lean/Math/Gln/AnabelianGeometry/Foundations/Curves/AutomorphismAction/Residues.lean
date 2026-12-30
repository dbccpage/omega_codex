import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.ConjugateDerivation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.InducedJacobianMap.Part04

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

section Sh
variable (hDe2 : DerivationStatementTwo) (p : ℕ) (k : Type) [Field k] [Algebra K k] [Algebra k Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
include hDe2 hp hU hC

theorem deriv_aut_coordinate_ne_zero (γ : C.F ≃ₐ[Ω] C.F) : Δ.dr (γ Δ.t₀) ≠ 0 := by
  intro h0
  have h := dr_algEquiv_chain_rule hDe2 p k hp hU hC Δ γ (γ.symm Δ.t₀)
  rw [AlgEquiv.apply_symm_apply, Δ.h₁, h0, mul_zero] at h
  exact one_ne_zero h

theorem sh_mem_om_zero (γ : C.F ≃ₐ[Ω] C.F) (h : C.F) (hh : h ∈ Δ.FormsWithBoundedPoles 0) : Δ.sh γ h ∈ Δ.FormsWithBoundedPoles 0 := by
  rw [CoordinateDerivation₂.FormsWithBoundedPoles, add_zero, RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅] at hh ⊢
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push (ka γ) V = W := ⟨_, place_push_push_inv γ W⟩
  obtain ⟨τ, rfl⟩ : ∃ τ, γ τ = t := ⟨γ⁻¹ t, by simp [AlgEquiv.aut_inv]⟩
  have hτ : B.IsUnif V τ := by
    have := isUnif_push_aut γ⁻¹ ht
    rw [place_push_inv_push] at this
    simpa [AlgEquiv.aut_inv] using this
  have hKW := Δ.hK _ _ ht
  have hKV := Δ.hK V _ hτ
  have hhV := hh V _ hτ
  have hch := dr_algEquiv_chain_rule hDe2 p k hp hU hC Δ γ τ
  set n := -(Δ.K₀ V)
  have ez : γ (τ ^ n) = γ τ ^ n := map_zpow₀ γ τ n
  have e1 : (B.HPlace.push (ka γ) V).1.valuation (γ (Δ.dr τ)) =
      (B.HPlace.push (ka γ) V).1.valuation (γ τ) ^ n := by
    rw [← map_zpow₀, ← ez]
    rw [← map_zpow₀] at hKV
    exact le_antisymm ((valuation_push_le_iff γ V _ _).2 hKV.le) ((valuation_push_le_iff γ V _ _).2 hKV.ge)
  have e2 : (B.HPlace.push (ka γ) V).1.valuation (γ h) ≤
      (B.HPlace.push (ka γ) V).1.valuation (γ τ) ^ n := by
    rw [← map_zpow₀, ← ez]
    rw [← map_zpow₀] at hhV
    exact (valuation_push_le_iff γ V _ _).2 hhV
  rw [hch, map_mul, e1] at hKW
  rw [CoordinateDerivation₂.sh, map_mul, ← hKW]
  exact mul_le_mul_of_nonneg_right e2 zero_le'

theorem rs_push_sh (hCa0 : CartierOperatorStatement) (γ : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) (h : C.F) :
    Δ.rs (B.HPlace.push (ka γ) V) (Δ.sh γ h) = Δ.rs V h := by
  have hc := fun W x => ((hCa0 p K k Ω hp hU C hC Δ).2.2.2.2.2.2 W x).2
  by_cases hex : ∃ τ : C.F, B.IsUnif V τ
  · obtain ⟨τ, hτ⟩ := hex
    rw [hc V h τ hτ, hc _ _ (γ τ) (isUnif_push_aut γ hτ)]
    have hd := deriv_aut_coordinate_ne_zero hDe2 p k hp hU hC Δ γ
    have e : Δ.sh γ h / Δ.dr (γ τ) = γ (h / Δ.dr τ) := by
      rw [CoordinateDerivation₂.sh, dr_algEquiv_chain_rule hDe2 p k hp hU hC Δ γ τ, map_div₀, mul_div_mul_right _ _ hd]
    rw [e, cf_push_apply]
  · have hex' : ¬ ∃ τ : C.F, B.IsUnif (B.HPlace.push (ka γ) V) τ := by
      rintro ⟨τ, hτ⟩
      apply hex
      refine ⟨γ⁻¹ τ, ?_⟩
      have := isUnif_push_aut γ⁻¹ hτ
      rwa [place_push_inv_push] at this
    simp only [CoordinateDerivation₂.rs, un, dif_neg hex, dif_neg hex', map_zero, div_zero]
    have := cf_push_apply γ V 0 1 0
    simpa using this

end Sh

end PadicSections.G.Mv
