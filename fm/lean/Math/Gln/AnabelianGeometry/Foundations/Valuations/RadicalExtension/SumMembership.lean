import Mathlib

namespace PadicSections
namespace G

variable {A : Type} [Field A]

theorem valuationSubring_pow_mem_iff₂ (V : ValuationSubring A) {u : A} {N : ℕ} (hN : N ≠ 0) :
    u ^ N ∈ V ↔ u ∈ V := by
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff_of_nonneg zero_le hN

theorem div_mem_and_div_mem_iff_valuation_eq (V : ValuationSubring A) {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a / b ∈ V ∧ b / a ∈ V) ↔ V.valuation a = V.valuation b := by
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff,
    map_div₀, map_div₀]
  have ha' : 0 < V.valuation a := by simpa [pos_iff_ne_zero] using ha
  have hb' : 0 < V.valuation b := by simpa [pos_iff_ne_zero] using hb
  rw [div_le_one₀ hb', div_le_one₀ ha']
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem sum_mem_iff_of_distinct_valuations (V : ValuationSubring A) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f : ι → A)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → f j ≠ 0 → ¬ (f i / f j ∈ V ∧ f j / f i ∈ V)) :
    (∑ i ∈ s, f i) ∈ V ↔ ∀ i ∈ s, f i ∈ V := by
  refine ⟨fun hs => ?_, fun hf => V.sum_mem hf⟩
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0, hi0V⟩ := hne
  obtain ⟨i, his, hmax⟩ := Finset.exists_max_image s (fun j => V.valuation (f j)) ⟨i0, hi0⟩
  have hgt0 : 1 < V.valuation (f i0) := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hi0V
  have hgt : 1 < V.valuation (f i) := lt_of_lt_of_le hgt0 (hmax i0 hi0)
  have hfi : f i ≠ 0 := by
    intro h0; rw [h0, map_zero] at hgt; exact absurd hgt (not_lt.mpr zero_le)
  have hlt : ∀ j ∈ s.erase i, V.valuation (f j) < V.valuation (f i) := by
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
    rcases eq_or_ne (f j) 0 with h0 | h0
    · rw [h0, map_zero]; exact lt_trans zero_lt_one hgt
    · refine lt_of_le_of_ne (hmax j hjs) fun heq => ?_
      exact h i his j hjs (Ne.symm hji) hfi h0 ((div_mem_and_div_mem_iff_valuation_eq V hfi h0).mpr heq.symm)
  have hrest : V.valuation (∑ j ∈ s.erase i, f j) < V.valuation (f i) :=
    Valuation.map_sum_lt _ (by simpa using hfi) hlt
  have hsum : (∑ j ∈ s, f j) = f i + ∑ j ∈ s.erase i, f j := (Finset.add_sum_erase s f his).symm
  have : V.valuation (∑ j ∈ s, f j) = V.valuation (f i) := by
    rw [hsum]; exact Valuation.map_add_eq_of_lt_left _ hrest
  rw [← ValuationSubring.valuation_le_one_iff, this] at hs
  exact absurd hs (not_le.mpr hgt)

end G
end PadicSections
