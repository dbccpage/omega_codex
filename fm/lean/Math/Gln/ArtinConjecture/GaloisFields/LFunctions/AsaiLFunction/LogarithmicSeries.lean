import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.AsaiEulerFactor

def NegLogOneSub₂ (z : ℂ) : ℂ := -Complex.log (1 - z)

theorem exp_logSeries_eq_inv_one_sub₂ {z : ℂ} (hz : ‖z‖ < 1) : Complex.exp (NegLogOneSub₂ z) = (1 - z)⁻¹ := by
  unfold NegLogOneSub₂
  have h : 1 - z ≠ 0 := by
    intro h
    have : z = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hz
    exact lt_irrefl _ hz
  rw [Complex.exp_neg, Complex.exp_log h]

theorem hasSum_even {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => if Even n then z ^ n / n else 0) (NegLogOneSub₂ (z * z) / 2) := by
  have hzz : ‖z * z‖ < 1 := by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz hz.le
  have he : HasSum (fun k : ℕ => (if Even (2 * k) then z ^ (2 * k) / ((2 * k : ℕ) : ℂ) else 0))
      (NegLogOneSub₂ (z * z) / 2) := by
    have := (Complex.hasSum_taylorSeries_neg_log hzz).div_const 2
    have hf : (fun k : ℕ => (if Even (2 * k) then z ^ (2 * k) / ((2 * k : ℕ) : ℂ) else 0)) =
        fun k : ℕ => (z * z) ^ k / (k : ℂ) / 2 := by
      funext k
      rw [if_pos (even_two_mul k), pow_mul, sq]
      push_cast
      ring
    rw [hf]; exact this
  have ho : HasSum (fun k : ℕ => (if Even (2 * k + 1) then z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ) else 0)) 0 := by
    have : (fun k : ℕ => (if Even (2 * k + 1) then z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ) else 0)) = fun _ => 0 := by
      funext k
      rw [if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k))]
    rw [this]; exact hasSum_zero
  have := HasSum.even_add_odd (f := fun n : ℕ => if Even n then z ^ n / (n : ℂ) else 0) he ho
  rw [add_zero] at this
  exact this

theorem hasSum_odd {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => if Odd n then z ^ n / n else 0) (NegLogOneSub₂ z - NegLogOneSub₂ (z * z) / 2) := by
  have := (Complex.hasSum_taylorSeries_neg_log hz).sub (hasSum_even hz)
  have hf : (fun n : ℕ => if Odd n then z ^ n / n else 0) =
      fun n : ℕ => z ^ n / n - (if Even n then z ^ n / n else 0) := by
    funext n
    rcases Nat.even_or_odd n with h | h
    · rw [if_neg (Nat.not_odd_iff_even.mpr h), if_pos h, sub_self]
    · rw [if_pos h, if_neg (Nat.not_even_iff_odd.mpr h), sub_zero]
  rw [hf]; exact this

theorem symm_sum {N : ℕ} (f : Fin N → Fin N → ℂ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + 2 * ∑ p : {p : Fin N × Fin N // p.1 < p.2}, f p.1.1 p.1.2 := by
  have hsplit : ∀ i j, f i j = (if i < j then f i j else 0) + (if i = j then f i j else 0) +
      (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le]
  have h1 : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, (if i < j then f i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hf]
  have h2 : ∑ i, ∑ j, (if i = j then f i j else 0) = ∑ i, f i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h3 : ∑ i, ∑ j, (if i < j then f i j else 0) =
      ∑ p : {p : Fin N × Fin N // p.1 < p.2}, f p.1.1 p.1.2 := by
    rw [← Finset.sum_product' (f := fun i j => if i < j then f i j else 0)]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun p : Fin N × Fin N => by simp) (fun p : Fin N × Fin N => f p.1 p.2)
  calc ∑ i, ∑ j, f i j
      = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if i = j then f i j else 0) +
      (if j < i then f i j else 0)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [h1, h2, h3]; ring

theorem key {N : ℕ} (y : Fin N → ℂ) (hy : ∀ i, ‖y i‖ < 1) :
    ∃ A1 A2 : ℂ, HasSum (fun n : ℕ => if Odd n then (∑ i, y i ^ n) / n else 0) A1 ∧
      HasSum (fun n : ℕ => (∑ i, y i ^ n) ^ 2 / n) A2 ∧
      Complex.exp (A1 + A2 / 2) = (∏ i, (1 - y i)⁻¹) *
        ∏ p : {p : Fin N × Fin N // p.1 < p.2}, (1 - y p.1.1 * y p.1.2)⁻¹ := by
  have hyy : ∀ i j, ‖y i * y j‖ < 1 := fun i j => by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hy i) (hy j).le
  refine ⟨∑ i, (NegLogOneSub₂ (y i) - NegLogOneSub₂ (y i * y i) / 2), ∑ i, ∑ j, NegLogOneSub₂ (y i * y j), ?_, ?_, ?_⟩
  · have := hasSum_sum (s := Finset.univ) (fun i _ => hasSum_odd (hy i))
    convert this using 1
    funext n
    split_ifs with h
    · rw [Finset.sum_div]
    · simp
  · have := hasSum_sum (s := Finset.univ) (fun i _ =>
      hasSum_sum (s := Finset.univ) (fun j _ => Complex.hasSum_taylorSeries_neg_log (hyy i j)))
    have hf : (fun n : ℕ => (∑ i, y i ^ n) ^ 2 / n) =
        fun n : ℕ => ∑ i, ∑ j, (y i * y j) ^ n / n := by
      funext n
      rw [sq, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]
    rw [hf]; exact this
  · have hs := symm_sum (fun i j => NegLogOneSub₂ (y i * y j)) (fun i j => by rw [mul_comm])
    have : (∑ i, (NegLogOneSub₂ (y i) - NegLogOneSub₂ (y i * y i) / 2)) + (∑ i, ∑ j, NegLogOneSub₂ (y i * y j)) / 2 =
        ∑ i, NegLogOneSub₂ (y i) + ∑ p : {p : Fin N × Fin N // p.1 < p.2}, NegLogOneSub₂ (y p.1.1 * y p.1.2) := by
      rw [hs, Finset.sum_sub_distrib, ← Finset.sum_div]; ring
    rw [this, Complex.exp_add, Complex.exp_sum, Complex.exp_sum]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => exp_logSeries_eq_inv_one_sub₂ (hy i)
    · exact Finset.prod_congr rfl fun p _ => exp_logSeries_eq_inv_one_sub₂ (hyy _ _)

end ArtinGaloisProofs.AsaiEulerFactor
