import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlacesInCover.DistinctPlaces
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.FundamentalEquality
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.PowerLemmas

noncomputable section
open Classical

namespace PadicSections.G.PlaceComapCount
open PadicSections.B

variable {Ω F F' : Type} [Field Ω] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F']
  [Algebra F F'] [IsScalarTower Ω F F']

theorem count [IsAlgClosed Ω] (hF : IsFunField Ω F) (hF' : IsFunField Ω F') [FiniteDimensional F F']
    (a : F →ₐ[Ω] F') (ha : ∀ x, a x = algebraMap F F' x) {d : ℕ} (hdeq : d = Module.finrank F F')
    (Q : HPlace Ω F) (W : Fin d → HPlace Ω F') (hWinj : Function.Injective W)
    (hWQ : ∀ k, (W k).1.comap (algebraMap F F') = Q.1) (E : HDiv Ω F')
    (hE : PadicSections.G.ZarhinThetaJacobians.IsDivisorPullback₂ a (Finsupp.single Q 1) E) (Q' : HPlace Ω F') :
    E Q' = ((Finset.univ.filter fun k => W k = Q').card : ℤ) := by
  have hfun : a.toRingHom = algebraMap F F' := RingHom.ext ha
  obtain ⟨-, hunifF, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  obtain ⟨-, hunifF', -⟩ := PadicSections.V.CBaseT_base Ω F' hF'
  obtain ⟨S, ee, hS, hpos, hsum⟩ := (PadicSections.G.sum_ramificationIdx_places_eq_finrank Ω F F' hF inferInstance).2 Q
  let T := Finset.univ.image W
  have hTS : T ⊆ S := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact (hS _).2 (hWQ k)
  have hTc : T.card = d := by rw [Finset.card_image_of_injective _ hWinj, Finset.card_fin]
  have hle : S.card ≤ ∑ W ∈ S, ee W := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun W hW => (hpos W hW).1
  have hST : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
  have hone : ∀ W ∈ S, 1 = ee W := by
    have hs1 : ∑ W ∈ S, 1 = ∑ W ∈ S, ee W := by rw [← Finset.card_eq_sum_ones, hsum, ← hdeq, ← hTc, hST]
    exact (Finset.sum_eq_sum_iff_of_le fun W hW => (hpos W hW).1).1 hs1
  obtain ⟨u, hu⟩ := hunifF' Q'
  have hu0 : 0 < Q'.1.valuation u := zero_lt_iff.2 (PadicSections.G.FrobeniusSlopes.qPw_unif_val_ne_zero Q' hu)
  have hu1 : Q'.1.valuation u ≠ 1 := ne_of_lt hu.1
  by_cases hQ' : Q' ∈ S
  · obtain ⟨k0, -, hk0⟩ := Finset.mem_image.1 (hST ▸ hQ' : Q' ∈ T)
    obtain ⟨t, ht⟩ := hunifF Q
    have hram := ((hpos Q' hQ').2).2 t u ht hu
    rw [← hone Q' hQ', pow_one] at hram
    have hp := hE Q' Q t u (by rw [hfun]; exact (hS Q').1 hQ') ht hu
    rw [Finsupp.single_eq_same, ha, hram, zpow_one] at hp
    have h1 : (1 : ℤ) = E Q' := zpow_right_injective₀ hu0 hu1 (by simp only; rw [zpow_one]; exact hp)
    have hc : (Finset.univ.filter fun k => W k = Q').card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨k0, ?_⟩
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hWinj (h.trans hk0.symm), fun h => h ▸ hk0⟩
    rw [hc, ← h1]; rfl
  · have hc : (Finset.univ.filter fun k => W k = Q').card = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ h =>
        hQ' (h ▸ hTS (Finset.mem_image_of_mem W (Finset.mem_univ k))))
    have : Algebra.IsAlgebraic F F' := Algebra.IsAlgebraic.of_finite F F'
    let V : HPlace Ω F := PadicSections.G.PlaceRestriction₂.res (F := F) Q'
    have hV : Q'.1.comap (algebraMap F F') = V.1 := rfl
    have hVQ : Q ≠ V := fun h => hQ' ((hS Q').2 (by rw [h]; exact hV))
    obtain ⟨t, ht⟩ := hunifF V
    have hp := hE Q' V t u (by rw [hfun]; exact hV) ht hu
    rw [Finsupp.single_apply, if_neg hVQ, zpow_zero] at hp
    have h0 : (0 : ℤ) = E Q' := zpow_right_injective₀ hu0 hu1 (by simp only; rw [zpow_zero]; exact hp)
    rw [hc, ← h0]; rfl

end PadicSections.G.PlaceComapCount
