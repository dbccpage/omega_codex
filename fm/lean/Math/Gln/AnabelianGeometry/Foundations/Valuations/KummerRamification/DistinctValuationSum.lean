import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

theorem valuation_le_valuation_sum_of_pairwise_ne {F Γ ι : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    (s : Finset ι) (f : ι → F)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → f j ≠ 0 → v (f i) ≠ v (f j)) :
    ∀ i ∈ s, v (f i) ≤ v (∑ j ∈ s, f j) := by
  classical
  by_cases hz : ∀ i ∈ s, f i = 0
  · intro i hi; rw [hz i hi, map_zero]; exact zero_le
  push Not at hz
  obtain ⟨i1, hi1s, hi1⟩ := hz
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image s (fun i => v (f i)) ⟨i1, hi1s⟩
  have hpos : 0 < v (f i0) :=
    lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hi1)) (hmax i1 hi1s)
  have hf0 : f i0 ≠ 0 := (Valuation.ne_zero_iff v).1 (ne_of_gt hpos)
  have hlt : ∀ j ∈ s.erase i0, v (f j) < v (f i0) := by
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    by_cases hj0 : f j = 0
    · rw [hj0, map_zero]; exact hpos
    · exact lt_of_le_of_ne (hmax j hjs) (hd j hjs i0 hi0 hji hj0 hf0)
  have hsum : v (∑ j ∈ s.erase i0, f j) < v (f i0) :=
    Valuation.map_sum_lt v (ne_of_gt hpos) hlt
  have heq : v (∑ j ∈ s, f j) = v (f i0) := by
    rw [← Finset.add_sum_erase s f hi0, Valuation.map_add_eq_of_lt_left v hsum]
  intro i hi
  rw [heq]; exact hmax i hi

end GenusZeroPrimeToP
end G
end PadicSections
