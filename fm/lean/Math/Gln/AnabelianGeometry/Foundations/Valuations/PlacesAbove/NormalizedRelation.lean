import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem exists_normalized_algebraic_relation {L M : Type} [Field L] [Field M] [Algebra L M]
    (v : ValuationSubring L) (x : M) (hx : IsAlgebraic L x) :
    ∃ (n j : ℕ) (a : ℕ → L), j ≤ n ∧
      (∑ i ∈ Finset.range (n + 1), algebraMap L M (a i) * x ^ i) = 0 ∧ a j = 1 ∧
      (∀ i, v.valuation (a i) ≤ 1) ∧ (∀ i, j < i → v.valuation (a i) < 1) := by
  obtain ⟨p, hp0, hpx⟩ := hx
  set n := p.natDegree with hn
  have hrel : (∑ i ∈ Finset.range (n + 1), algebraMap L M (p.coeff i) * x ^ i) = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hpx
    simpa [Algebra.smul_def] using hpx
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨i0, hi0, hmax⟩ := (Finset.range (n + 1)).exists_max_image
    (fun i => v.valuation (p.coeff i)) hne
  have hmu : v.valuation (p.coeff i0) ≠ 0 := by
    intro h0
    have h1 := hmax n (by simp)
    rw [h0] at h1
    have h2 : v.valuation (p.coeff n) = 0 := le_antisymm h1 zero_le
    rw [map_eq_zero] at h2
    exact hp0 (Polynomial.leadingCoeff_eq_zero.1 h2)
  set T := (Finset.range (n + 1)).filter
    (fun i => v.valuation (p.coeff i) = v.valuation (p.coeff i0)) with hT
  have hTne : T.Nonempty := ⟨i0, by simp [hT, Finset.mem_range.1 hi0]⟩
  set j := T.max' hTne with hj
  have hjT : j ∈ T := T.max'_mem hTne
  have hjS : j ∈ Finset.range (n + 1) := (Finset.mem_filter.1 hjT).1
  have hjv : v.valuation (p.coeff j) = v.valuation (p.coeff i0) := (Finset.mem_filter.1 hjT).2
  have hc : p.coeff j ≠ 0 := by
    intro h0; rw [h0, map_zero] at hjv; exact hmu hjv.symm
  have hcv : 0 < v.valuation (p.coeff j) := by
    rw [hjv]; exact zero_lt_iff.2 hmu
  refine ⟨n, j, fun i => p.coeff i / p.coeff j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hjS), ?_,
    div_self hc, ?_, ?_⟩
  · have e : (∑ i ∈ Finset.range (n + 1), algebraMap L M (p.coeff i / p.coeff j) * x ^ i) =
        (algebraMap L M (p.coeff j))⁻¹ *
          ∑ i ∈ Finset.range (n + 1), algebraMap L M (p.coeff i) * x ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_div₀]
      ring
    rw [e, hrel, mul_zero]
  · intro i
    rw [map_div₀, div_le_one₀ hcv, hjv]
    by_cases hi : i ∈ Finset.range (n + 1)
    · exact hmax i hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hi; omega), map_zero]
      exact zero_le
  · intro i hi
    rw [map_div₀, div_lt_one₀ hcv, hjv]
    by_cases hiS : i ∈ Finset.range (n + 1)
    · refine lt_of_le_of_ne (hmax i hiS) ?_
      intro heq
      have : i ∈ T := Finset.mem_filter.2 ⟨hiS, heq⟩
      have := T.le_max' i this
      omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hiS; omega), map_zero]
      exact zero_lt_iff.2 hmu

end KummerReductionSourceData
end G
end PadicSections
