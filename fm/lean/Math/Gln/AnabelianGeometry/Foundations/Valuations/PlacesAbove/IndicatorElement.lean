import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.PrincipalUnits
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.NormalizedRelation

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem key_exists_indicator_element {L M : Type} [Field L] [Field M] [Algebra L M]
    (v : ValuationSubring L) (x : M) (hx0 : x ≠ 0) (hx : IsAlgebraic L x) :
    ∃ u : M, (∀ w : ValuationSubring M, w.comap (algebraMap L M) = v → u ∈ w) ∧
      (∀ w : ValuationSubring M, w.comap (algebraMap L M) = v → x ∈ w →
        w.valuation (u - 1) < 1) ∧
      (∀ w : ValuationSubring M, w.comap (algebraMap L M) = v → x ∉ w →
        w.valuation u < 1) := by
  obtain ⟨n, j, a, hjn, hrel, haj, hle, hlt⟩ := exists_normalized_algebraic_relation v x hx
  set A : ℕ → M := fun i => algebraMap L M (a i) with hA
  have hAj : A j = 1 := by rw [hA]; simp [haj]
  have hAw : ∀ w : ValuationSubring M, w.comap (algebraMap L M) = v → ∀ i, A i ∈ w :=
    fun w hw i => algebraMap_mem_of_comap_eq hw ((v.valuation_le_one_iff _).1 (hle i))
  set u := ∑ i ∈ Finset.Ico j (n + 1), A i * x ^ (i - j) with hu
  set t := ∑ i ∈ Finset.range j, A i * x⁻¹ ^ (j - i) with ht
  have h1 : x ^ j * u + x ^ j * t = ∑ i ∈ Finset.range (n + 1), A i * x ^ i := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : j ≤ n + 1), add_comm (x ^ j * u)]
    congr 1
    · rw [ht, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' : i < j := Finset.mem_range.1 hi
      have e : x ^ j * x⁻¹ ^ (j - i) = x ^ i := by
        rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hx0), ← pow_add]
        congr 1; omega
      rw [← e]; ring
    · rw [hu, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' : j ≤ i := (Finset.mem_Ico.1 hi).1
      have e : x ^ j * x ^ (i - j) = x ^ i := by rw [← pow_add]; congr 1; omega
      rw [← e]; ring
  have hut : u = -t := by
    have h2 : x ^ j * (u + t) = 0 := by rw [mul_add, h1]; exact hrel
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hx0))
  refine ⟨u, ?_, ?_, ?_⟩
  · intro w hw
    rcases w.mem_or_inv_mem x with h | h
    · rw [hu]
      exact sum_mem (fun i _ => mul_mem (hAw w hw i) (pow_mem h _))
    · rw [hut]
      exact neg_mem (sum_mem (fun i _ => mul_mem (hAw w hw i) (pow_mem h _)))
  · intro w hw hx'
    rw [hu, Finset.sum_eq_sum_Ico_succ_bot (by omega : j < n + 1), Nat.sub_self, pow_zero,
      mul_one, hAj, add_sub_cancel_left]
    refine valuation_finset_sum_lt_one w _ _ ?_
    intro i hi
    have hji : j < i := by have := (Finset.mem_Ico.1 hi).1; omega
    rw [mul_comm]
    exact valuation_mul_lt_one_of_mem_of_lt w (pow_mem hx' _) (valuation_algebraMap_lt_one_of_comap_eq₆ hw (hlt i hji))
  · intro w hw hx'
    have hxi : w.valuation x⁻¹ < 1 := by
      rw [← ValuationSubring.mem_nonunits_iff, w.inv_mem_nonunits_iff]
      exact Or.inr hx'
    have hxw : x⁻¹ ∈ w := w.mem_of_valuation_le_one _ (le_of_lt hxi)
    rw [hut, Valuation.map_neg]
    refine valuation_finset_sum_lt_one w _ _ ?_
    intro i hi
    have hi' : i < j := Finset.mem_range.1 hi
    have e : A i * x⁻¹ ^ (j - i) = (A i * x⁻¹ ^ (j - i - 1)) * x⁻¹ := by
      rw [mul_assoc, ← pow_succ]; congr 2; omega
    rw [e]
    exact valuation_mul_lt_one_of_mem_of_lt w (mul_mem (hAw w hw i) (pow_mem hxw _)) hxi

end KummerReductionSourceData
end G
end PadicSections
