import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem algebraMap_mem_of_comap_eq {L M : Type} [Field L] [Field M] [Algebra L M]
    {v : ValuationSubring L} {w : ValuationSubring M} (hw : w.comap (algebraMap L M) = v)
    {a : L} (ha : a ∈ v) : algebraMap L M a ∈ w := by
  rw [← hw] at ha
  exact ValuationSubring.mem_comap.1 ha

theorem valuation_algebraMap_lt_one_of_comap_eq₆ {L M : Type} [Field L] [Field M] [Algebra L M]
    {v : ValuationSubring L} {w : ValuationSubring M} (hw : w.comap (algebraMap L M) = v)
    {a : L} (ha : v.valuation a < 1) : w.valuation (algebraMap L M a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff] at ha ⊢
  rcases (v.mem_nonunits_iff_or).1 ha with h | h
  · rw [h, map_zero]; exact w.nonunits.zero_mem
  · refine (w.mem_nonunits_iff_or).2 (Or.inr ?_)
    intro h'
    apply h
    rw [← hw, ValuationSubring.mem_comap, map_inv₀]
    exact h'

theorem valuation_mul_lt_one_of_mem_of_lt {M : Type} [Field M] (w : ValuationSubring M) {a b : M}
    (ha : a ∈ w) (hb : w.valuation b < 1) : w.valuation (a * b) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((w.valuation_le_one_iff a).2 ha)) hb

theorem valuation_add_lt_one_of_lt_one {M : Type} [Field M] (w : ValuationSubring M) {a b : M}
    (ha : w.valuation a < 1) (hb : w.valuation b < 1) : w.valuation (a + b) < 1 :=
  lt_of_le_of_lt (w.valuation.map_add a b) (max_lt ha hb)

theorem valuation_finset_sum_lt_one {M : Type} [Field M] (w : ValuationSubring M) {ι : Type}
    (s : Finset ι) (f : ι → M) (hf : ∀ i ∈ s, w.valuation (f i) < 1) :
    w.valuation (∑ i ∈ s, f i) < 1 :=
  Finset.sum_induction f (fun z => w.valuation z < 1)
    (fun _ _ ha hb => valuation_add_lt_one_of_lt_one w ha hb) (by simp) hf

theorem valuation_prod_sub_one_lt_one₄ {M : Type} [Field M] (w : ValuationSubring M) {ι : Type}
    (s : Finset ι) (f : ι → M) (hf : ∀ i ∈ s, w.valuation (f i - 1) < 1) :
    w.valuation ((∏ i ∈ s, f i) - 1) < 1 := by
  refine Finset.prod_induction f (fun z => w.valuation (z - 1) < 1) ?_ ?_ hf
  · intro a b ha hb
    have ha' : a ∈ w := by
      have e : a = (a - 1) + 1 := by ring
      rw [e]
      exact add_mem (w.mem_of_valuation_le_one _ (le_of_lt ha)) w.one_mem
    have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
    rw [e]
    exact valuation_add_lt_one_of_lt_one w (valuation_mul_lt_one_of_mem_of_lt w ha' hb) ha
  · simp

end KummerReductionSourceData
end G
end PadicSections
