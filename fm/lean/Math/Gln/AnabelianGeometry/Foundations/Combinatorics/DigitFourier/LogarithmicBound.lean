import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitSums.Defs
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitSums.Telescoping
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitSums.SquareBound

noncomputable section

namespace PadicSections
namespace G
namespace DigitBackgroundSet

open Finset

theorem exists_sum_mul_pow_eq_sum_fin_of_card_le (q T : ℕ) (F : Finset ℕ) (hT : F.card ≤ T) (c : ℕ → ℤ) (E : ℕ → ℕ)
    (hc : ∀ i ∈ F, |c i| ≤ q) :
    ∃ (cc : Fin T → ℤ) (e : Fin T → ℕ), (∀ j, |cc j| ≤ q) ∧
      ∑ i ∈ F, c i * (q : ℤ) ^ E i = ∑ j, cc j * (q : ℤ) ^ e j := by
  classical
  let σ := F.equivFin
  refine ⟨fun j => if h : (j : ℕ) < F.card then c (σ.symm ⟨j, h⟩) else 0,
    fun j => if h : (j : ℕ) < F.card then E (σ.symm ⟨j, h⟩) else 0, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs with h
    · exact hc _ (σ.symm ⟨j, h⟩).2
    · simp
  · let H : ℕ → ℤ := fun j => if h : j < F.card then c (σ.symm ⟨j, h⟩) * (q : ℤ) ^ E (σ.symm ⟨j, h⟩)
      else 0
    have h1 : ∑ i ∈ F, c i * (q : ℤ) ^ E i = ∑ j ∈ range F.card, H j := by
      rw [← Finset.sum_coe_sort F (fun i => c i * (q : ℤ) ^ E i),
        ← Equiv.sum_comp σ.symm, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [H, j.2]
    have h2 : ∑ j ∈ range F.card, H j = ∑ j ∈ range T, H j := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr hT) fun j _ hj => ?_
      simp only [Finset.mem_range] at hj
      simp [H, hj]
    rw [h1, h2, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [H]
    split_ifs <;> simp

theorem exists_pow_sub_one_dvd_sub_sum_bounded_mul_pow (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (x : ℤ) (C : ℝ)
    (hS : ∑ y ∈ range n, DigitNearestInteger.nd ((q : ℝ) ^ y * x / ((q : ℝ) ^ n - 1)) ^ 2 ≤ C) :
    ∃ (cc : Fin ⌊4 * (q : ℝ) ^ 2 * C⌋₊ → ℤ) (e : Fin ⌊4 * (q : ℝ) ^ 2 * C⌋₊ → ℕ),
      (∀ j, |cc j| ≤ q) ∧ ((q : ℤ) ^ n - 1) ∣ x - ∑ j, cc j * (q : ℤ) ^ e j := by
  classical
  have hQ : (1 : ℝ) < (q : ℝ) ^ n := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < q)) (by omega)
  have hQ0 : (q : ℝ) ^ n - 1 ≠ 0 := by linarith
  set t : ℕ → ℝ := fun i => (q : ℝ) ^ i * x / ((q : ℝ) ^ n - 1) with ht
  set θ : ℕ → ℝ := fun i => t i - round (t i) with hθ
  set c : ℕ → ℤ := fun i => round (t (i + 1)) - q * round (t i) with hcdef
  have ht1 : ∀ i, t (i + 1) = q * t i := by
    intro i; simp only [ht, pow_succ]; ring
  have htn : ∀ i, t (i + n) = t i + (((q : ℤ) ^ i * x : ℤ) : ℝ) := by
    intro i; simp only [ht]; push_cast; field_simp; ring
  have hθn : ∀ i, θ (i + n) = θ i := by
    intro i; simp only [hθ]; rw [htn, round_add_intCast]; push_cast; ring
  have hc : ∀ i, (c i : ℝ) = q * θ i - θ (i + 1) := by
    intro i; simp only [hcdef, hθ]; rw [ht1]; push_cast; ring
  have h2 := DigitNearestInteger.d2_holds q n hq hn x θ c hθn
    (fun i => ⟨-round (t i), by simp only [hθ, ht]; push_cast; ring⟩) hc
  have hint : ∀ i, -1/2 ≤ θ i ∧ θ i < 1/2 := by
    intro i
    simp only [hθ]
    rw [round_eq]
    have h1 := Int.floor_le (t i + 1/2)
    have h2 := Int.lt_floor_add_one (t i + 1/2)
    constructor <;> linarith
  have hsum : ∑ i ∈ range n, θ i ^ 2 ≤ C := by
    refine le_trans (le_of_eq ?_) hS
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [DigitNearestInteger.nd, hθ, ht, sq_abs]
  obtain ⟨hcb, hcnt⟩ := DigitNearestInteger.d3_holds q n C (by omega) θ c hint hc hsum
  set F := (range n).filter fun i => c i ≠ 0
  have hF : F.card ≤ ⌊4 * (q : ℝ) ^ 2 * C⌋₊ := Nat.le_floor hcnt
  obtain ⟨cc, e, hcc, hse⟩ := exists_sum_mul_pow_eq_sum_fin_of_card_le q _ F hF c (fun i => n - 1 - i)
    (fun i _ => hcb i)
  refine ⟨cc, e, hcc, ?_⟩
  rw [← hse]
  have : ∑ i ∈ F, c i * (q : ℤ) ^ (n - 1 - i) = ∑ i ∈ range n, c i * (q : ℤ) ^ (n - 1 - i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · simp only [not_not] at h; simp [h]
  rw [this]; exact h2

theorem mul_sum_le_neg_two_mul_log_of_le_prod (T : Finset ℕ) (a S : ℕ → ℝ) (κ ε : ℝ) (hε : 0 < ε)
    (hb : ∀ y ∈ T, a y ^ 2 ≤ 1 - κ * S y) (hp : ε ≤ ∏ y ∈ T, a y) :
    κ * ∑ y ∈ T, S y ≤ -2 * Real.log ε := by
  have h1 : ε ^ 2 ≤ (∏ y ∈ T, a y) ^ 2 := pow_le_pow_left₀ hε.le hp 2
  rw [← Finset.prod_pow] at h1
  have h2 : ∏ y ∈ T, a y ^ 2 ≤ ∏ y ∈ T, Real.exp (-(κ * S y)) :=
    Finset.prod_le_prod₀ (fun y _ => sq_nonneg _)
      (fun y hy => (hb y hy).trans (by linarith [Real.add_one_le_exp (-(κ * S y))]))
  rw [← Real.exp_sum] at h2
  have h3 := h1.trans h2
  have h4 : Real.log (ε ^ 2) ≤ ∑ y ∈ T, -(κ * S y) :=
    (Real.log_le_iff_le_exp (pow_pos hε 2)).mpr h3
  rw [Real.log_pow, Finset.sum_neg_distrib, ← Finset.mul_sum] at h4
  push_cast at h4
  linarith

end DigitBackgroundSet
end G
end PadicSections
