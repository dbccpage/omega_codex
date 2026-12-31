import Mathlib


noncomputable section

namespace PadicSections
namespace K
namespace LeadingCoeffIntegrality

open Finset

variable {L : Type*} [Field L]

def eS (d : ℕ → L) (n k : ℕ) (x : L) : L := ∑ i ∈ range (n + 1 - k), d (k + i) * x ^ i

theorem relationTail_eq_add_mul_succ (d : ℕ → L) (n k : ℕ) (x : L) (hk : k ≤ n) :
    eS d n k x = d k + x * eS d n (k + 1) x := by
  have h : n + 1 - k = (n - k) + 1 := by omega
  have h2 : n + 1 - (k + 1) = n - k := by omega
  unfold eS
  rw [h, h2, sum_range_succ', mul_sum]
  simp only [add_zero, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show k + (i + 1) = k + 1 + i by omega, pow_succ]
  ring

theorem relationTail_eq_zero_of_lt (d : ℕ → L) (n k : ℕ) (x : L) (hk : n < k) : eS d n k x = 0 := by
  unfold eS
  rw [show n + 1 - k = 0 by omega]
  simp

theorem pow_mul_relationTail_add_sum (d : ℕ → L) (n : ℕ) (x : L) : ∀ k, k ≤ n + 1 →
    x ^ k * eS d n k x + ∑ i ∈ range k, d i * x ^ i = ∑ i ∈ range (n + 1), d i * x ^ i := by
  intro k
  induction k with
  | zero => intro _; simp [eS]
  | succ k ih =>
    intro hk
    rw [← ih (by omega), relationTail_eq_add_mul_succ d n k x (by omega), sum_range_succ]
    ring

def HasLeadingCoeffProperty (B : Subring L) : Prop :=
  ∀ (c : ℕ → L) (m : ℕ) (x : L), (∀ i ≤ m, c i ∈ B) →
    (∑ i ∈ range (m + 1), c i * x ^ i) = 0 → c m * x ∈ B

theorem relation_tail_mem (B : Subring L) (hB : HasLeadingCoeffProperty B) (d : ℕ → L) (n : ℕ) (x : L)
    (hd : ∀ i ≤ n, d i ∈ B) (hrel : ∑ i ∈ range (n + 1), d i * x ^ i = 0) :
    ∀ k, eS d n k x ∈ B := by
  have main : ∀ t k, n + 1 ≤ k + t → eS d n k x ∈ B := by
    intro t
    induction t with
    | zero => intro k hk; rw [relationTail_eq_zero_of_lt d n k x (by omega)]; exact B.zero_mem
    | succ t ih =>
      intro k hk
      by_cases hkn : n < k
      · rw [relationTail_eq_zero_of_lt d n k x hkn]; exact B.zero_mem
      have h1 : eS d n (k + 1) x ∈ B := ih (k + 1) (by omega)
      rw [relationTail_eq_add_mul_succ d n k x (by omega)]
      refine B.add_mem (hd k (by omega)) ?_
      let c : ℕ → L := fun i => if i ≤ k then d i else eS d n (k + 1) x
      have hc : ∀ i ≤ k + 1, c i ∈ B := by
        intro i hi
        by_cases h : i ≤ k
        · simp only [c, if_pos h]; exact hd i (by omega)
        · simp only [c, if_neg h]; exact h1
      have hrel' : ∑ i ∈ range (k + 1 + 1), c i * x ^ i = 0 := by
        rw [sum_range_succ]
        have hs : ∑ i ∈ range (k + 1), c i * x ^ i = ∑ i ∈ range (k + 1), d i * x ^ i :=
          sum_congr rfl fun i hi => by
            have : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
            simp only [c, if_pos this]
        have hk1 : c (k + 1) = eS d n (k + 1) x := by simp [c]
        rw [hs, hk1, ← hrel, ← pow_mul_relationTail_add_sum d n x (k + 1) (by omega)]
        ring
      have := hB c (k + 1) x hc hrel'
      have hk1 : c (k + 1) = eS d n (k + 1) x := by simp [c]
      rw [hk1, mul_comm] at this
      exact this
  intro k
  exact main (n + 1) k (by omega)

end LeadingCoeffIntegrality
end K
end PadicSections


namespace PadicSections
namespace K
namespace LeadingCoeffIntegrality

open Finset

variable {L : Type*} [Field L]

theorem key (B : Subring L) (hB : HasLeadingCoeffProperty B) (W W' : ValuationSubring L)
    (hc : ∀ b ∈ B, W.valuation b < 1 ↔ W'.valuation b < 1)
    (d : ℕ → L) (n : ℕ) (hd : ∀ i ≤ n, d i ∈ B) (hle : ∀ i ≤ n, W'.valuation (d i) ≤ 1)
    (hone : ∃ i ≤ n, ¬ W'.valuation (d i) < 1) (x : L)
    (hrel : ∑ i ∈ range (n + 1), d i * x ^ i = 0) (hx : x ∈ W) : x ∈ W' := by
  by_contra hx'
  have hv' : 1 < W'.valuation x := by
    rw [← W'.valuation_le_one_iff] at hx'; exact lt_of_not_ge hx'
  have hvx : W.valuation x ≤ 1 := (W.valuation_le_one_iff x).mpr hx
  set S := (range (n + 1)).filter (fun i => ¬ W'.valuation (d i) < 1) with hS
  have hne : S.Nonempty := by
    obtain ⟨i, hi, h⟩ := hone
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩⟩
  set j := S.max' hne with hjdef
  have hjS : j ∈ S := S.max'_mem hne
  have hjn : j ≤ n := by
    have := (mem_filter.mp hjS).1; simpa [Nat.lt_succ_iff] using this
  have hj1 : ¬ W'.valuation (d j) < 1 := (mem_filter.mp hjS).2
  have hmax : ∀ i, j < i → i ≤ n → W'.valuation (d i) < 1 := by
    intro i hji hin
    by_contra h
    have : i ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
    have := S.le_max' i this
    omega
  have heB : eS d n j x ∈ B := relation_tail_mem B hB d n x hd hrel j
  have he1 : W.valuation (eS d n (j + 1) x) < 1 := by
    unfold eS
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    have hi' : i < n + 1 - (j + 1) := mem_range.mp hi
    have hdi : W.valuation (d (j + 1 + i)) < 1 :=
      (hc _ (hd _ (by omega))).mpr (hmax _ (by omega) (by omega))
    rw [map_mul, map_pow]
    calc W.valuation (d (j + 1 + i)) * W.valuation x ^ i ≤ W.valuation (d (j + 1 + i)) :=
          mul_le_of_le_one_right' (pow_le_one' hvx i)
      _ < 1 := hdi
  have hxe1 : W.valuation (x * eS d n (j + 1) x) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hvx) he1
  have hnot : ¬ W.valuation (eS d n j x) < 1 := by
    intro h
    have hdj : d j = eS d n j x - x * eS d n (j + 1) x := by
      rw [relationTail_eq_add_mul_succ d n j x hjn]; ring
    have : W.valuation (d j) < 1 := by
      rw [hdj]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h hxe1)
    exact hj1 ((hc _ (hd j hjn)).mp this)
  have hspl := pow_mul_relationTail_add_sum d n x j (by omega)
  rw [hrel] at hspl
  have hxj : W'.valuation x ^ j ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hv'))
  have hsum : W'.valuation (∑ i ∈ range j, d i * x ^ i) < W'.valuation x ^ j := by
    refine Valuation.map_sum_lt _ hxj fun i hi => ?_
    have hij : i < j := mem_range.mp hi
    rw [map_mul, map_pow]
    calc W'.valuation (d i) * W'.valuation x ^ i ≤ W'.valuation x ^ i :=
          mul_le_of_le_one_left' (hle i (by omega))
      _ < W'.valuation x ^ j := pow_lt_pow_right₀ hv' hij
  have heq : x ^ j * eS d n j x = -(∑ i ∈ range j, d i * x ^ i) := by
    rw [eq_neg_iff_add_eq_zero]; exact hspl
  have hlt : W'.valuation x ^ j * W'.valuation (eS d n j x) < W'.valuation x ^ j := by
    rw [← map_pow, ← map_mul, heq, Valuation.map_neg, map_pow]; simpa using hsum
  have he' : W'.valuation (eS d n j x) < 1 := by
    by_contra h
    have h1 : (1 : W'.ValueGroup) ≤ W'.valuation (eS d n j x) := le_of_not_gt h
    have := mul_le_mul' (le_refl (W'.valuation x ^ j)) h1
    rw [mul_one] at this
    exact absurd hlt (not_lt.mpr this)
  exact hnot ((hc _ heB).mpr he')

end LeadingCoeffIntegrality
end K
end PadicSections

end
