import Mathlib

noncomputable section

namespace PadicSections
namespace K
namespace ValuationIncomparability

open Polynomial

variable {K Z : Type} [Field K] [Field Z] [Algebra K Z]

theorem lt_of_le {O O' : ValuationSubring Z} (hle : O ≤ O') {z : Z}
    (hz : O'.valuation z < 1) : O.valuation z < 1 := by
  by_contra hc
  push Not at hc
  have hz0 : z ≠ 0 := by rintro rfl; simp at hc
  have h1 : O.valuation z⁻¹ ≤ 1 := by
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ hc
  have h2 : z⁻¹ ∈ O' := hle ((O.valuation_le_one_iff _).1 h1)
  have h3 := (O'.valuation_le_one_iff _).2 h2
  have h4 : O'.valuation z * O'.valuation z⁻¹ < 1 := mul_lt_one_of_lt_of_le hz h3
  rw [← map_mul, mul_inv_cancel₀ hz0, map_one] at h4
  exact lt_irrefl _ h4

theorem lt_iff_base {O O' : ValuationSubring Z}
    (h : ∀ a : K, algebraMap K Z a ∈ O ↔ algebraMap K Z a ∈ O') (c : K) :
    O.valuation (algebraMap K Z c) < 1 ↔ O'.valuation (algebraMap K Z c) < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have key : ∀ P : ValuationSubring Z, P.valuation (algebraMap K Z c) < 1 ↔
      algebraMap K Z c⁻¹ ∉ P := by
    intro P
    have hc' : algebraMap K Z c ≠ 0 := (_root_.map_ne_zero _).2 hc
    rw [← P.valuation_le_one_iff, map_inv₀, map_inv₀, not_le]
    constructor
    · intro hl
      by_contra hn
      push Not at hn
      have h4 : P.valuation (algebraMap K Z c) * (P.valuation (algebraMap K Z c))⁻¹ < 1 :=
        mul_lt_one_of_lt_of_le hl hn
      rw [mul_inv_cancel₀ ((_root_.map_ne_zero _).2 hc')] at h4
      exact lt_irrefl _ h4
    · intro hl
      by_contra hn
      push Not at hn
      have := inv_le_one_of_one_le₀ hn
      exact absurd hl (not_lt.2 this)
  rw [key O, key O', h]

theorem pow_mul_pow_add_right_of_mul_eq_one {t x : Z} (h : t * x = 1) (i d : ℕ) : t ^ i * x ^ (i + d) = x ^ d := by
  rw [pow_add, ← mul_assoc, ← mul_pow, h, one_pow, one_mul]

theorem pow_add_mul_pow_left_of_mul_eq_one {t x : Z} (h : t * x = 1) (k d : ℕ) : t ^ (k + d) * x ^ k = t ^ d := by
  rw [pow_add, mul_comm (t ^ k) (t ^ d), mul_assoc, ← mul_pow, h, one_pow, mul_one]

theorem incomp [Algebra.IsAlgebraic K Z] {O O' : ValuationSubring Z}
    (h : ∀ a : K, algebraMap K Z a ∈ O ↔ algebraMap K Z a ∈ O') (hle : O ≤ O') : O = O' := by
  refine le_antisymm hle fun x hx' => ?_
  by_contra hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx O.zero_mem
  set t := x⁻¹ with ht_def
  have htx : t * x = 1 := inv_mul_cancel₀ hx0
  have htO : t ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have hvt1 : O.valuation t ≤ 1 := (O.valuation_le_one_iff _).2 htO
  have hvt : O.valuation t < 1 := by
    refine lt_of_le_of_ne hvt1 fun he => hx ?_
    rw [← O.valuation_le_one_iff]
    have : O.valuation t * O.valuation x = 1 := by rw [← map_mul, htx, map_one]
    rw [he, one_mul] at this
    exact this.le
  have hvx' : O'.valuation x ≤ 1 := (O'.valuation_le_one_iff _).2 hx'
  have halg : IsIntegral K t := (Algebra.IsAlgebraic.isAlgebraic t).isIntegral
  set p := minpoly K t with hp_def
  have hp0 : p ≠ 0 := minpoly.ne_zero halg
  have hpt : aeval t p = 0 := minpoly.aeval K t
  set n := p.natDegree
  set w : K → _ := fun c => O.valuation (algebraMap K Z c) with hw
  obtain ⟨k₀, hk₀, hmax⟩ := (Finset.range (n + 1)).exists_max_image (fun i => w (p.coeff i))
    ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n)⟩
  have hm0 : p.coeff k₀ ≠ 0 := by
    intro h0
    have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
    have := hmax n (Finset.mem_range.2 (Nat.lt_succ_self n))
    simp only [hw, h0, map_zero] at this
    have hc : p.coeff n = 0 := by simpa using le_zero_iff.1 this
    exact hl hc
  set m := p.coeff k₀
  set b : ℕ → K := fun i => p.coeff i / m with hb
  have hble : ∀ i ∈ Finset.range (n + 1), O.valuation (algebraMap K Z (b i)) ≤ 1 := by
    intro i hi
    have hmv : O.valuation (algebraMap K Z m) ≠ 0 := by simpa using hm0
    simp only [hb, map_div₀]
    exact div_le_one_of_le₀ (hmax i hi) zero_le
  have hbk : O.valuation (algebraMap K Z (b k₀)) = 1 := by
    simp only [hb, map_div₀]
    exact div_self (by simpa using hm0)
  set S := (Finset.range (n + 1)).filter (fun i => O.valuation (algebraMap K Z (b i)) = 1)
  have hS : S.Nonempty := ⟨k₀, Finset.mem_filter.2 ⟨hk₀, hbk⟩⟩
  set k := S.min' hS
  have hkS : k ∈ S := S.min'_mem hS
  have hkr : k ∈ Finset.range (n + 1) := (Finset.mem_filter.1 hkS).1
  have hbk1 : O.valuation (algebraMap K Z (b k)) = 1 := (Finset.mem_filter.1 hkS).2
  have hlt : ∀ i ∈ Finset.range (n + 1), i < k → O.valuation (algebraMap K Z (b i)) < 1 := by
    intro i hi hik
    refine lt_of_le_of_ne (hble i hi) fun he => ?_
    have := S.min'_le i (Finset.mem_filter.2 ⟨hi, he⟩)
    omega
  have hsum0 : ∑ i ∈ Finset.range (n + 1), algebraMap K Z (b i) * t ^ i * x ^ k = 0 := by
    have h1 := hpt
    rw [aeval_eq_sum_range] at h1
    have hmz : algebraMap K Z m ≠ 0 := (_root_.map_ne_zero _).2 hm0
    have : ∑ i ∈ Finset.range (n + 1), algebraMap K Z (b i) * t ^ i * x ^ k =
        (algebraMap K Z m)⁻¹ * x ^ k * ∑ i ∈ Finset.range (n + 1), p.coeff i • t ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hb, map_div₀, Algebra.smul_def]
      ring
    rw [this, h1, mul_zero]
  have hterm : ∀ i ∈ (Finset.range (n + 1)).erase k,
      O.valuation (algebraMap K Z (b i) * t ^ i * x ^ k) < 1 := by
    intro i hi
    obtain ⟨hik, hir⟩ := Finset.mem_erase.1 hi
    rcases lt_or_gt_of_ne hik with hl | hl
    · have he : t ^ i * x ^ k = x ^ (k - i) := by
        have := pow_mul_pow_add_right_of_mul_eq_one htx i (k - i)
        rwa [Nat.add_sub_cancel' hl.le] at this
      rw [mul_assoc, he]
      apply lt_of_le hle
      rw [map_mul, map_pow]
      have h1 : O'.valuation (algebraMap K Z (b i)) < 1 :=
        (lt_iff_base h (b i)).1 (hlt i hir hl)
      exact mul_lt_one_of_lt_of_le h1 (pow_le_one' hvx' _)
    · have he : t ^ i * x ^ k = t ^ (i - k) := by
        have := pow_add_mul_pow_left_of_mul_eq_one htx k (i - k)
        rwa [Nat.add_sub_cancel' hl.le] at this
      rw [mul_assoc, he, map_mul, map_pow]
      have h2 : O.valuation t ^ (i - k) < 1 := pow_lt_one₀ zero_le hvt (by omega)
      calc O.valuation (algebraMap K Z (b i)) * O.valuation t ^ (i - k)
          ≤ 1 * O.valuation t ^ (i - k) := by gcongr; exact hble i hir
        _ < 1 := by rw [one_mul]; exact h2
  have hk1 : O.valuation (algebraMap K Z (b k) * t ^ k * x ^ k) = 1 := by
    rw [mul_assoc, ← mul_pow, htx, one_pow, mul_one, hbk1]
  have hrest := Valuation.map_sum_lt O.valuation one_ne_zero hterm
  rw [← Finset.add_sum_erase _ _ hkr] at hsum0
  have := Valuation.map_add_eq_of_lt_left O.valuation (hk1 ▸ hrest)
  rw [hsum0, map_zero, hk1] at this
  exact zero_ne_one this

end ValuationIncomparability
end K
end PadicSections

end
