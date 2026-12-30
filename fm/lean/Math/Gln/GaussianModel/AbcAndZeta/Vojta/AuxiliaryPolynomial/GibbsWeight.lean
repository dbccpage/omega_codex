import Gln.ForMathlib.Analysis.Integral.Tonelli
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Real Function
open ENNReal (ofReal)
open scoped ENNReal

noncomputable section

namespace JetCount

variable (p : ℕ) {m : ℕ} (β : ℝ)

def higherWeight (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ (j + 1 : ℕ) * α j

def levelRate (j : Fin m) : ℝ := (j + 1) * (β * p ^ (j + 1 : ℕ))

abbrev gibbsProb (α : Fin m → ℕ) : ℝ≥0∞ := ∏ j, geometricProb (levelRate p β j) (α j)

variable (m) in
def gibbsMean (f : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' α : Fin m → ℕ, gibbsProb p β α * f (higherWeight p α)

variable {p β} {f g : ℕ → ℝ≥0∞}

@[gcongr]
theorem gibbsMean_mono (le : ∀ n, f n ≤ g n) : gibbsMean p m β f ≤ gibbsMean p m β g :=
  ENNReal.tsum_le_tsum fun _ ↦ mul_le_mul_right (le _) _

theorem gibbsMean_add :
    gibbsMean p m β (fun n ↦ f n + g n) = gibbsMean p m β f + gibbsMean p m β g := by
  simp only [gibbsMean, mul_add, ENNReal.tsum_add]

theorem gibbsMean_const_mul (c : ℝ≥0∞) :
    gibbsMean p m β (fun n ↦ c * f n) = c * gibbsMean p m β f := by
  simp only [gibbsMean, mul_left_comm _ c, ENNReal.tsum_mul_left]

variable (hp : 2 ≤ p) (hβ : 0 < β)
include hp hβ

theorem levelRate_pos (j : Fin m) : 0 < levelRate p β j := by
  unfold levelRate
  positivity

theorem gibbsMean_const (c : ℝ≥0∞) : gibbsMean p m β (fun _ ↦ c) = c := by
  rw [gibbsMean, ENNReal.tsum_mul_right, tsum_prod_geometricProb (levelRate_pos hp hβ), one_mul]

theorem gibbsMean_tail_le_mul_exp_neg (hm : 0 < m) (c : ℤ) :
    gibbsMean p m β (fun n ↦ if c ≤ n then 1 else 0) ≤ ofReal (m * exp (-β * c)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hm
  let t (j : Fin m) : ℝ := β * p ^ (j + 2 : ℕ)
  have t_pos (j) : 0 < t j := by positivity
  let w (j : Fin m) := levelRate p β j.succ
  have w_eq (j) : w j = (j + 1 + 1) * t j := by simp [w, t, levelRate]
  have lowered (j) : w j + -t j = (j + 1) * t j := by linear_combination w_eq j
  have lowered_pos (j) : 0 < w j + -t j := (lowered j).ge.trans_lt' (by positivity [t_pos j])
  let tail (α : Fin m → ℕ) := ∑' a, if c ≤ higherWeight p (Fin.cons a α) then
    geometricProb (levelRate (m := m + 1) p β 0) a else 0
  have tail_le (α) : tail α ≤ ofReal (exp (-β * c) * exp (-∑ j, -t j * α j)) := by
    have le_iff (a : ℕ) :
        c ≤ higherWeight p (Fin.cons a α) ↔ β * c - ∑ j, t j * α j ≤ β * p * a := by
      simp [higherWeight, Fin.sum_univ_succ, t, mul_assoc, ← Finset.mul_sum, ← mul_add, hβ]
      norm_cast
    calc tail α ≤ ofReal (exp (-(β * c - ∑ j, t j * α j))) := by
          simpa only [tail, levelRate, le_iff, Fin.val_zero, Nat.cast_zero, zero_add, one_mul,
            pow_one] using tsum_ite_geometricProb_le (by positivity) _
      _ = _ := by simp [← exp_add, neg_add_eq_sub]
  have factor_le (j) : w j / (w j + -t j) * exp (max (-t j) 0) ≤ (j + 1 + 1) / (j + 1) := by
    rw [lowered, w_eq, mul_div_mul_right _ _ (t_pos j).ne', max_eq_right (by linarith [t_pos j])]
    simp
  have telescope : ∏ j ∈ .range m, ((j + 1 + 1) / (j + 1) : ℝ) = m + 1 :=
    Finset.prod_range_induction _ (fun j ↦ (j + 1 : ℝ)) (by simp) m fun j _ ↦ by
      push_cast
      field
  calc _ = ∑' α : Fin m → ℕ, (∏ j, geometricProb (w j) (α j)) * tail α := by
        simp only [gibbsMean, tail, ← ENNReal.tsum_mul_left, mul_ite, mul_one]
        rw [← (Fin.consEquiv _).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
        simp [gibbsProb, Fin.prod_univ_succ, Fin.consEquiv, w, mul_comm]
    _ ≤ ofReal (exp (-β * c) * ∏ j : Fin m, ((j + 1 + 1) / (j + 1) : ℝ)) :=
        tsum_prod_geometricProb_mul_le (fun _ ↦ levelRate_pos hp hβ _) lowered_pos factor_le
          (exp_nonneg _) injective_id tail_le
    _ = _ := by rw [Nat.cast_succ, ← telescope, Finset.prod_range, mul_comm]

theorem gibbsMean_exp_neg_le {k : ℕ} (hk : 0 < k) :
    gibbsMean p m β (fun n ↦ ofReal (exp (-k * β * n))) ≤
      ofReal ((k / (m + k)) ^ k * exp (k * β * (2 * p ^ m))) := by
  let t (j : ℕ) := β * p ^ (j + 1)
  have t_pos (j) : 0 < t j := by positivity
  have factor_le (j : Fin m) :
      levelRate p β j / (levelRate p β j + k * t j) * exp (max (k * t j) 0) ≤
        ((j + k) / (j + 1 + k)) ^ k * exp (k * t j) := by
    have bernoulli : ((j + 1) / (j + 1 + k) : ℝ) ≤ ((j + k) / (j + 1 + k)) ^ k := by
      grw [← one_add_mul_sub_le_pow (neg_one_lt_zero.le.trans (by positivity))]
      exact le_of_eq (by field)
    grw [max_eq_left (by positivity [t_pos j]), levelRate, ← add_mul,
      mul_div_mul_right _ _ (t_pos j).ne', bernoulli]
  have telescope : ∏ j ∈ .range m, ((j + k) / (j + 1 + k) : ℝ) = k / (m + k) :=
    Finset.prod_range_induction _ (fun j ↦ (k / (j + k) : ℝ)) (by simp [hk.ne']) m fun j _ ↦ by
      push_cast
      field
  let s := ∑ j ∈ .range m, p ^ (j + 1 : ℕ)
  have s_le : s ≤ 2 * p ^ m := by
    have lower : ∑ j ∈ .range m, p ^ (j : ℕ) < p ^ m := Nat.geomSum_lt hp (by simp)
    unfold s
    linarith [Finset.sum_range_succ' (p ^ ·) m, Finset.sum_range_succ (p ^ ·) m]
  calc _ ≤ ofReal (1 * ∏ j : Fin m, ((j + k) / (j + 1 + k)) ^ k * exp (k * t j)) :=
        tsum_prod_geometricProb_mul_le (levelRate_pos hp hβ)
          (fun j ↦ by positivity [levelRate_pos hp hβ j, t_pos j]) factor_le zero_le_one
          injective_id (by simp [higherWeight, t, Finset.mul_sum, mul_assoc])
    _ = ofReal ((k / (m + k)) ^ k * exp (k * β * s)) := by
        simp [Finset.prod_mul_distrib, Finset.prod_pow, ← telescope, ← exp_sum, t, s,
          Finset.mul_sum, mul_assoc, Finset.prod_range, Finset.sum_range]
    _ ≤ _ := by
        grw [s_le]
        simp

theorem gibbsMean_deficit_le {k : ℕ} (hk : 0 < k) (c : ℕ) :
    gibbsMean p m β (fun n ↦ (c - n : ℕ)) ≤
      ofReal ((k / (m + k) * exp (β * (c + 2 * p ^ m))) ^ k / (exp 1 * k * β)) := by
  let A := exp (k * β * c) / (exp 1 * k * β)
  have le_exp (n : ℕ) : (c - n : ℝ) ≤ A * exp (-k * β * n) := by
    rw [div_mul_eq_mul_div, ← exp_add, le_div_iff₀ (by positivity)]
    exact exp_one_mul_le_exp.trans' (le_of_eq (by ring))
  calc _ ≤ gibbsMean p m β fun n ↦ ofReal (A * exp (-k * β * n)) :=
        gibbsMean_mono fun n ↦ by
          simpa [ENNReal.ofReal_sub] using ENNReal.ofReal_le_ofReal (le_exp n)
    _ ≤ ofReal (A * ((k / (m + k)) ^ k * exp (k * β * (2 * p ^ m)))) := by
        simp only [ENNReal.ofReal_mul (p := A) (by positivity), gibbsMean_const_mul]
        grw [gibbsMean_exp_neg_le hp hβ hk]
    _ = _ := by
        rw [mul_pow, ← exp_nat_mul, ← mul_assoc (k : ℝ), mul_add, exp_add]
        exact congrArg _ (by ring)

end JetCount
