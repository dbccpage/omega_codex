import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Exhaustion
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Lemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B GrdNineDGlue

namespace ComapValuationLtOne

theorem lt_of_comap {F T : Type} [Field F] [Field T] (f : F →+* T) (W : ValuationSubring T)
    (x : F) (h : (W.comap f).valuation x < 1) : W.valuation (f x) < 1 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]; exact zero_lt_one
  refine lt_of_inv_not_mem ?_
  intro hi
  have hi' : x⁻¹ ∈ W.comap f := by
    show f x⁻¹ ∈ W
    rw [map_inv₀]; exact hi
  exact inv_not_mem_of_lt hx h hi'

end ComapValuationLtOne

open ComapValuationLtOne in
theorem decomposition_eq_inertia_of_no_reduction : DecompositionEqInertiaOffReductions := by
  intro _ p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ _ S hC _ O _ _ W hWO hnr σ hσD
  refine ⟨hσD, fun y hy => ?_⟩
  obtain ⟨N, ⟨hNfd, -⟩, hyN⟩ := towerExhaustedByFiniteLayers_holds k₁ L A l (Set.range S) y
  have hov : valuationLiesOverAlong (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) := fun c => hWO c
  have hsurj : Function.Surjective (grdOneResHom _ O _ hov) := by
    by_contra hns
    exact hnr N hNfd ⟨hov, hns⟩
  let yN : W.comap N.val.toRingHom := ⟨⟨y, hyN⟩, hy⟩
  obtain ⟨r, hr⟩ := hsurj (IsLocalRing.residue _ yN)
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
  haveI := grdOneLoc_isLocalHom (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) hov
  have hr' : IsLocalRing.residue _ (grdOneLoc _ O _ hov c) = IsLocalRing.residue _ yN := by
    rw [← IsLocalRing.ResidueField.map_residue]; exact hr
  have hm : yN - grdOneLoc _ O _ hov c ∈ IsLocalRing.maximalIdeal (W.comap N.val.toRingHom) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hr', sub_self]
  rw [ValuationSubring.valuation_lt_one_iff] at hm
  have hd := lt_of_comap N.val.toRingHom W _ hm
  set d : twT k₁ L A l (Set.range S) := y - algebraMap L _ (algebraMap k₁ L c) with hdd
  have hd' : W.valuation d < 1 := hd
  have hdW : d ∈ W := (W.valuation_le_one_iff d).1 hd'.le
  have hσd : W.valuation (σ d) < 1 := by
    by_cases h0 : d = 0
    · rw [h0, map_zero, map_zero]; exact zero_lt_one
    refine lt_of_inv_not_mem ?_
    intro hi
    have : d⁻¹ ∈ W := by
      have := (hσD d⁻¹).1
      rw [map_inv₀] at this
      exact this hi
    exact inv_not_mem_of_lt h0 hd' this
  have e : σ y - y = σ d - d := by
    rw [hdd, map_sub, σ.commutes]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hσd hd')

end G
end PadicSections
