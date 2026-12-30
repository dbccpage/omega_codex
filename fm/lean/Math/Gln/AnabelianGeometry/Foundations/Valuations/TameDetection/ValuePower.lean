import Mathlib

namespace PadicSections
namespace G

theorem exists_valuation_pow_eq_zpow_of_isIntegral {E A : Type} [Field E] [Field A] [Algebra E A] (W : ValuationSubring A)
    (t : E) (hT : ∀ e : E, e ≠ 0 → ∃ k : ℤ,
      W.valuation (algebraMap E A e) = W.valuation (algebraMap E A t) ^ k)
    {y : A} (hy : y ≠ 0) (hi : IsIntegral E y) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ (minpoly E y).natDegree ∧ ∃ k : ℤ,
      W.valuation y ^ N = W.valuation (algebraMap E A t) ^ k := by
  classical
  set P := minpoly E y with hP
  set d := P.natDegree with hd
  have hmon : P.Monic := minpoly.monic hi
  have h0 : (∑ i ∈ Finset.range (d + 1), algebraMap E A (P.coeff i) * y ^ i) = 0 := by
    have := minpoly.aeval E y
    rw [Polynomial.aeval_eq_sum_range] at this
    simpa [Algebra.smul_def] using this
  set f : ℕ → A := fun i => algebraMap E A (P.coeff i) * y ^ i with hf
  have hvy : W.valuation y ≠ 0 := by simpa using hy
  have hfd : W.valuation (f d) = W.valuation y ^ d := by
    have hc1 : P.coeff d = 1 := hmon.coeff_natDegree
    simp [hf, hc1, map_pow]
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range (d + 1))
    (fun i => W.valuation (f i)) ⟨d, by simp⟩
  have hpos : W.valuation (f i0) ≠ 0 := by
    intro h
    have := hmax d (by simp)
    rw [h, hfd, le_zero_iff] at this
    exact pow_ne_zero _ hvy this
  have htwo : ∃ j ∈ Finset.range (d + 1), j ≠ i0 ∧ W.valuation (f j) = W.valuation (f i0) := by
    by_contra hno
    push Not at hno
    have hlt : ∀ j ∈ (Finset.range (d + 1)).erase i0, W.valuation (f j) < W.valuation (f i0) := by
      intro j hj
      obtain ⟨hji, hjr⟩ := Finset.mem_erase.mp hj
      exact lt_of_le_of_ne (hmax j hjr) (hno j hjr hji)
    have hs := W.valuation.map_sum_lt hpos hlt
    have hsum : f i0 + ∑ j ∈ (Finset.range (d + 1)).erase i0, f j = 0 := by
      rw [Finset.add_sum_erase _ _ hi0]; exact h0
    have := W.valuation.map_add_eq_of_lt_left hs
    rw [hsum, map_zero] at this
    exact hpos this.symm
  obtain ⟨j, hjm, hji, hfj⟩ := htwo
  have hc : ∀ i, W.valuation (f i) ≠ 0 → P.coeff i ≠ 0 := by
    intro i hi hc0; apply hi; simp [hf, hc0]
  have hci := hc i0 hpos
  have hcj := hc j (hfj ▸ hpos)
  have hfi : ∀ i, W.valuation (f i) = W.valuation (algebraMap E A (P.coeff i)) * W.valuation y ^ i := by
    intro i; simp [hf, map_pow]
  have hjr : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjm)
  have hir : i0 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi0)
  have key : ∀ i j : ℕ, i < j → j ≤ d → P.coeff i ≠ 0 → P.coeff j ≠ 0 →
      W.valuation (f i) = W.valuation (f j) → ∃ N : ℕ, 1 ≤ N ∧ N ≤ d ∧ ∃ k : ℤ,
        W.valuation y ^ N = W.valuation (algebraMap E A t) ^ k := by
    intro i j hij hjd hi hj he
    obtain ⟨k, hk⟩ := hT (P.coeff i / P.coeff j) (div_ne_zero hi hj)
    refine ⟨j - i, by omega, by omega, k, ?_⟩
    rw [← hk, map_div₀, map_div₀]
    rw [hfi, hfi] at he
    have hbj : W.valuation (algebraMap E A (P.coeff j)) ≠ 0 := by simpa using hj
    have hyi : W.valuation y ^ i ≠ 0 := pow_ne_zero _ hvy
    rw [eq_div_iff hbj]
    apply mul_right_cancel₀ hyi
    rw [he, mul_comm _ (W.valuation (algebraMap E A (P.coeff j))), mul_assoc, ← pow_add,
      Nat.sub_add_cancel hij.le]
  rcases lt_or_gt_of_ne hji with h | h
  · exact key j i0 h hir hcj hci hfj
  · exact key i0 j h hjr hci hcj hfj.symm

end G
end PadicSections
