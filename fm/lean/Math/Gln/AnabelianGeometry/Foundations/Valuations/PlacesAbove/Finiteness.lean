import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.PrincipalUnits
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.SeparatingElement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem finiteValuationsAbove_proof : FiniteValuationsAbove := by
  intro L M _ _ _ hfin v
  have _hf := hfin
  classical
  by_contra hinf
  obtain ⟨T, hTS, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank L M + 1)
  have hT : ∀ w ∈ T, w.comap (algebraMap L M) = v := fun w hw => hTS hw
  have hsep : ∀ i k : T, ∃ b : M,
      (∀ w'' : ValuationSubring M, w''.comap (algebraMap L M) = v → b ∈ w'') ∧
      (i : ValuationSubring M).valuation (b - 1) < 1 ∧
      (i ≠ k → (k : ValuationSubring M).valuation b < 1) := by
    intro i k
    obtain ⟨b, h1, h2, h3⟩ := exists_separating_element_of_places_above (M := M) v (i : ValuationSubring M) (k : ValuationSubring M) (hT i i.2) (hT k k.2)
    exact ⟨b, h1, h2, fun h => h3 (fun h' => h (Subtype.ext h'))⟩
  choose bb hbb using hsep
  set e : T → M := fun i => ∏ k ∈ Finset.univ.erase i, bb i k with he
  have he1 : ∀ (i : T) (w'' : ValuationSubring M), w''.comap (algebraMap L M) = v → e i ∈ w'' :=
    fun i w'' h => prod_mem (fun k _ => (hbb i k).1 w'' h)
  have he2 : ∀ i : T, (i : ValuationSubring M).valuation (e i - 1) < 1 :=
    fun i => valuation_prod_sub_one_lt_one₄ _ _ _ (fun k _ => (hbb i k).2.1)
  have he3 : ∀ i k : T, i ≠ k → (k : ValuationSubring M).valuation (e i) < 1 := by
    intro i k hik
    have hk : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨fun h => hik h.symm, Finset.mem_univ _⟩
    show (k : ValuationSubring M).valuation (∏ k ∈ Finset.univ.erase i, bb i k) < 1
    rw [← Finset.mul_prod_erase _ _ hk, mul_comm]
    exact valuation_mul_lt_one_of_mem_of_lt _
      (prod_mem (fun l _ => (hbb i l).1 _ (hT k k.2))) ((hbb i k).2.2 hik)
  have hcard : Fintype.card T = Module.finrank L M + 1 := by simp [hTc]
  have hnli : ¬ LinearIndependent L e := fun h => by
    have := h.fintype_card_le_finrank; omega
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => v.valuation (g i))
    ⟨i0, Finset.mem_univ _⟩
  have hgj : g j ≠ 0 := by
    intro h
    have h' := hj i0 (Finset.mem_univ _)
    rw [h, map_zero] at h'
    exact hi0 ((Valuation.zero_iff _).1 (le_antisymm h' zero_le))
  have hgjv : 0 < v.valuation (g j) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hgj)
  have hWv := hT j j.2
  have hrel : ∑ i, algebraMap L M (g i / g j) * e i = 0 := by
    have e1 : ∑ i, algebraMap L M (g i / g j) * e i =
        (algebraMap L M (g j))⁻¹ * ∑ i, g i • e i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Algebra.smul_def, map_div₀]
      ring
    rw [e1, hg, mul_zero]
  have key : (j : ValuationSubring M).valuation
      ((∑ i, algebraMap L M (g i / g j) * e i) - 1) < 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), div_self hgj, map_one, one_mul,
      add_sub_right_comm]
    refine valuation_add_lt_one_of_lt_one _ (he2 j) (valuation_finset_sum_lt_one _ _ _ ?_)
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have hc : algebraMap L M (g i / g j) ∈ (j : ValuationSubring M) :=
      algebraMap_mem_of_comap_eq hWv ((v.valuation_le_one_iff _).1
        (by rw [map_div₀, div_le_one₀ hgjv]; exact hj i (Finset.mem_univ _)))
    exact valuation_mul_lt_one_of_mem_of_lt _ hc (he3 i j hij)
  rw [hrel, zero_sub, Valuation.map_neg, map_one] at key
  exact lt_irrefl _ key

end KummerReductionSourceData
end G
end PadicSections
