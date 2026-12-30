import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.InertiaOrder

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B IsDedekindDomain

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₂₁ {M : Type} [Field M] (W : ValuationSubring M) {x : M} (hx : x ∈ W) :
    W.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ W) := by
  by_cases h0 : x = 0
  · simp [h0]
  simp only [h0, false_or]
  rw [← W.valuation_le_one_iff, map_inv₀]
  have h1 : W.valuation x ≤ 1 := (W.valuation_le_one_iff x).2 hx
  have hne : W.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  constructor
  · intro h h'
    have := mul_le_mul_right h' (W.valuation x)
    rw [mul_inv_cancel₀ hne, mul_one] at this
    exact not_lt.2 this h
  · intro h
    refine lt_of_le_of_ne h1 fun he => h ?_
    rw [he, inv_one]

section

variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
  [Algebra L M] [IsScalarTower k L M] [FiniteDimensional L M] [IsGalois L M]
  (V : HPlace k L) [Algebra V.1 M] [IsScalarTower V.1 L M] [IsDiscreteValuationRing V.1]

set_option linter.unusedSectionVars false

attribute [local instance] isDedekindDomain_integralClosure_place₂ isFractionRing_integralClosure_place₂ galoisActionIntegralClosure finite_integralClosure_place₃ isTorsionFree_integralClosure_place smulDistribClass_galois_integralClosure isGaloisGroup_integralClosure_place

def placeTranslateByAlgEquiv (Q : HPlace k M) (σ : M ≃ₐ[L] M) : HPlace k M :=
  ⟨Q.1.comap (σ.symm : M →+* M), fun c => by
      rw [ValuationSubring.mem_comap, IsScalarTower.algebraMap_apply k L M]
      change σ.symm (algebraMap L M _) ∈ Q.1
      rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
      exact Q.2.1 c,
    fun h => Q.2.2 (eq_top_iff.2 fun a _ => by
      have : σ a ∈ Q.1.comap (σ.symm : M →+* M) := by rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this
      simpa using this)⟩

theorem mem_placeMapAlgEquiv_iff (Q : HPlace k M) (σ : M ≃ₐ[L] M) (a : M) :
    a ∈ (placeTranslateByAlgEquiv Q σ).1 ↔ σ.symm a ∈ Q.1 := Iff.rfl

theorem restrict_placeMapAlgEquiv (Q : HPlace k M) (σ : M ≃ₐ[L] M) (hQ : LNormA_res (F' := L) Q = V) :
    LNormA_res (F' := L) (placeTranslateByAlgEquiv Q σ) = V := by
  refine LNormA_res_eq _ _ fun a => ?_
  rw [mem_placeMapAlgEquiv_iff, AlgEquiv.commutes, ← LNormA_mem_res, hQ]

theorem galois_transitive_on_places_above_discrete (Q Q' : HPlace k M) (hQ : LNormA_res (F' := L) Q = V)
    (hQ' : LNormA_res (F' := L) Q' = V) :
    ∃ σ : M ≃ₐ[L] M, ∀ a, a ∈ Q'.1 ↔ σ.symm a ∈ Q.1 := by
  have := LNormC_liesOver (O := V.1) (HeightOnePrimeOfPlaceAbove₂ V Q hQ)
  have := LNormC_liesOver (O := V.1) (HeightOnePrimeOfPlaceAbove₂ V Q' hQ')
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (IsLocalRing.maximalIdeal V.1)
    (HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal (HeightOnePrimeOfPlaceAbove₂ V Q' hQ').asIdeal (M ≃ₐ[L] M)
  refine ⟨σ, fun a => ?_⟩
  have hR := restrict_placeMapAlgEquiv V Q σ hQ
  suffices h : placeTranslateByAlgEquiv Q σ = Q' by rw [← h]; rfl
  have hv : HeightOnePrimeOfPlaceAbove₂ V (placeTranslateByAlgEquiv Q σ) hR = HeightOnePrimeOfPlaceAbove₂ V Q' hQ' := by
    apply HeightOneSpectrum.ext
    ext x
    rw [← hσ, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    change x ∈ LNormD_m V _ hR ↔ σ⁻¹ • x ∈ LNormD_m V Q hQ
    rw [LNormD_mem_m, LNormD_mem_m, valuation_lt_one_iff_eq_zero_or_inv_notMem₂₁ _ (LNormD_le V _ hR x),
      valuation_lt_one_iff_eq_zero_or_inv_notMem₂₁ _ (LNormD_le V Q hQ _), coe_smul_integralClosure, mem_placeMapAlgEquiv_iff, AlgEquiv.aut_inv, map_inv₀,
      map_eq_zero_iff _ σ.symm.injective]
  rw [← placeAboveOfHeightOnePrime₂_v V (placeTranslateByAlgEquiv Q σ) hR, hv, placeAboveOfHeightOnePrime₂_v]

end

end G
end PadicSections
