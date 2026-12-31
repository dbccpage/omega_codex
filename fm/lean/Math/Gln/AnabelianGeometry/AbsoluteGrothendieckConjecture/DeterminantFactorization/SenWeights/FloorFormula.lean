import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.RamanujanSums

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights

open Polynomial

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime]

def floorMultiplePow (p a k : ℕ) : ℕ := p ^ k * (a / p ^ k)

theorem summand_eq_floorMultiplePow_sub [CharZero K] (i r a : ℕ) :
    ((p : K) ^ i)⁻¹ * (((p ^ (i + 1 + r) : ℕ) : K) * ((p ^ i * a / p ^ (i + 1 + r) : ℕ) : K) -
      ((p ^ (i + r) : ℕ) : K) * ((p ^ i * a / p ^ (i + r) : ℕ) : K)) =
    ((floorMultiplePow p a (r + 1) : ℕ) : K) - ((floorMultiplePow p a r : ℕ) : K) := by
  have hp0 : 0 < p := hp.out.pos
  have e1 : p ^ i * a / p ^ (i + 1 + r) = a / p ^ (r + 1) := by
    rw [show i + 1 + r = i + (r + 1) by omega, pow_add]
    exact Nat.mul_div_mul_left a _ (pow_pos hp0 i)
  have e2 : p ^ i * a / p ^ (i + r) = a / p ^ r := by
    rw [pow_add]
    exact Nat.mul_div_mul_left a _ (pow_pos hp0 i)
  have hpK : (p : K) ≠ 0 := by exact_mod_cast hp0.ne'
  rw [e1, e2, floorMultiplePow, floorMultiplePow]
  push_cast
  field_simp
  ring

theorem sum_primitiveRoots_eq_floorMultiplePow_sub [CharZero K] {n : ℕ} (hn : 0 < n) {ζ0 : K} (hζ0 : IsPrimitiveRoot ζ0 (p ^ n))
    (a : ℕ) :
    ∑ ζ ∈ primitiveRoots (p ^ n) K, ζ * (ζ - 1)⁻¹ *
      ∑ i ∈ Finset.range n, ((p : K) ^ i)⁻¹ * ((ζ ^ p ^ i) ^ a - 1) =
    ((floorMultiplePow p a n : ℕ) : K) - (a : K) := by
  have hpn : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
  have step1 : ∀ ζ ∈ primitiveRoots (p ^ n) K, ζ * (ζ - 1)⁻¹ *
      ∑ i ∈ Finset.range n, ((p : K) ^ i)⁻¹ * ((ζ ^ p ^ i) ^ a - 1) =
      ∑ i ∈ Finset.range n, ((p : K) ^ i)⁻¹ * ∑ j ∈ Finset.range (p ^ i * a), ζ ^ (j + 1) := by
    intro ζ hζ
    have hne : ζ ≠ 1 := (isPrimitiveRoot_of_mem_primitiveRoots hζ).ne_one hpn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_inv_sub_one_mul_pow_sub_one hne, ← pow_mul]
    ring
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  have step2 : ∀ i ∈ Finset.range n, ∑ ζ ∈ primitiveRoots (p ^ n) K,
      ((p : K) ^ i)⁻¹ * ∑ j ∈ Finset.range (p ^ i * a), ζ ^ (j + 1) =
      ((p : K) ^ i)⁻¹ * (((p ^ n : ℕ) : K) * ((p ^ i * a / p ^ n : ℕ) : K) -
        ((p ^ (n - 1) : ℕ) : K) * ((p ^ i * a / p ^ (n - 1) : ℕ) : K)) := by
    intro i _
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    simp only [ramanujan_sum_prime_pow hn hζ0, Finset.sum_sub_distrib, count_K]
  rw [Finset.sum_congr rfl step2]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have step3 : ∀ i ∈ Finset.range (m + 1), ((p : K) ^ i)⁻¹ *
      (((p ^ (m + 1) : ℕ) : K) * ((p ^ i * a / p ^ (m + 1) : ℕ) : K) -
        ((p ^ (m + 1 - 1) : ℕ) : K) * ((p ^ i * a / p ^ (m + 1 - 1) : ℕ) : K)) =
      ((floorMultiplePow p a (m - i + 1) : ℕ) : K) - ((floorMultiplePow p a (m - i) : ℕ) : K) := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show m + 1 - 1 = i + (m - i) by omega, show m + 1 = i + 1 + (m - i) by omega]
    exact summand_eq_floorMultiplePow_sub i (m - i) a
  rw [Finset.sum_congr rfl step3]
  have step4 : ∑ i ∈ Finset.range (m + 1),
      (((floorMultiplePow p a (m - i + 1) : ℕ) : K) - ((floorMultiplePow p a (m - i) : ℕ) : K)) =
      ∑ i ∈ Finset.range (m + 1), (((floorMultiplePow p a (i + 1) : ℕ) : K) - ((floorMultiplePow p a i : ℕ) : K)) := by
    rw [← Finset.sum_range_reflect (fun k => ((floorMultiplePow p a (k + 1) : ℕ) : K) - ((floorMultiplePow p a k : ℕ) : K))
      (m + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e : m + 1 - 1 - i = m - i := by omega
    simp only [e]
  rw [step4, Finset.sum_range_sub (fun k => ((floorMultiplePow p a k : ℕ) : K))]
  simp [floorMultiplePow]

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
