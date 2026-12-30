import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.FundamentalEquality
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.ValuationSubrings
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.FibrePlaceMultiplicity

open PadicSections.B PadicSections.V

variable {K F L N : Type} [Field K] [Field F] [Field L] [Field N] [Algebra K F] [Algebra K L]
  [Algebra K N] [Algebra F L] [Algebra F N] [Algebra L N] [IsScalarTower K F L] [IsScalarTower K F N]
  [IsScalarTower K L N] [IsScalarTower F L N]

theorem zpow_inj (W : HPlace K L) {u : L} (hu : IsUnif W u) {m n : ℤ}
    (h : W.1.valuation u ^ m = W.1.valuation u ^ n) : m = n := by
  have h0 : (0 : _) < W.1.valuation u := by
    have := Voc_unif_ne_zero W hu
    exact zero_lt_iff.2 this
  exact (zpow_right_strictAnti₀ h0 hu.1).injective h

theorem multiplicity_eq_finInsepDegree_mul_card [IsAlgClosed K] (hF : IsFunField K F) [FiniteDimensional F L] [FiniteDimensional F N]
    [Normal F N] (U : HPlace K N) (V : HPlace K F) (hUV : U.1.comap (algebraMap F N) = V.1)
    (D : HDiv K L) (hD : ZarhinThetaJacobians.IsDivisorPullback₂ (IsScalarTower.toAlgHom K F L) (Finsupp.single V 1) D) (W : HPlace K L) :
    D W = ((Field.finInsepDegree F L * Nat.card {τ : L →ₐ[F] N // U.1.comap τ.toRingHom = W.1} : ℕ) : ℤ) := by
  obtain ⟨hL, hfund⟩ := PadicSections.G.sum_ramificationIdx_places_eq_finrank K F L hF inferInstance
  obtain ⟨S, ee, hS, hee, -⟩ := hfund V
  have hunifF := (PadicSections.V.CBaseT_base K F hF).2.1
  have hunifL := (PadicSections.V.CBaseT_base K L hL).2.1
  obtain ⟨u, hu⟩ := hunifL W
  by_cases hW : W.1.comap (algebraMap F L) = V.1
  · have hWS : W ∈ S := (hS W).2 hW
    have hR := (hee W hWS).2
    rw [PadicSections.G.PlacesOverTower.core hF V U.1 hUV W (ee W) hR]
    obtain ⟨t, ht⟩ := hunifF V
    have h1 := hD W V t u hW ht hu
    rw [Finsupp.single_eq_same, zpow_one] at h1
    have h2 := hR.2 t u ht hu
    apply zpow_inj W hu
    rw [← h1, zpow_natCast, ← h2]
    rfl
  · have hE : IsEmpty {τ : L →ₐ[F] N // U.1.comap τ.toRingHom = W.1} := by
      refine ⟨fun τ => hW ?_⟩
      rw [← τ.2, ← hUV]
      ext x
      simp
    rw [Nat.card_of_isEmpty, mul_zero, Nat.cast_zero]
    let V' : HPlace K F := ⟨W.1.comap (algebraMap F L), fun c => by
        show algebraMap F L (algebraMap K F c) ∈ W.1
        rw [← IsScalarTower.algebraMap_apply]
        exact W.2.1 c, PadicSections.G.UltralimitFunctionField.valuationSubring_comap_ne_top_of_isAlgebraic₅ W.1 W.2.2⟩
    have hne : V ≠ V' := fun h => hW (by rw [h])
    obtain ⟨t, ht⟩ := hunifF V'
    have h1 := hD W V' t u rfl ht hu
    rw [Finsupp.single_apply, if_neg hne, zpow_zero] at h1
    apply zpow_inj W hu
    rw [← h1, zpow_zero]

end PadicSections.G.FibrePlaceMultiplicity
