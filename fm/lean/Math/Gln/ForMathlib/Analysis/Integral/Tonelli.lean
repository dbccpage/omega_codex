import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open scoped ENNReal

theorem ENNReal.tsum_pi_prod {ι α : Type*} [Fintype ι] (g : ι → α → ℝ≥0∞) :
    ∑' b : ι → α, ∏ l, g l (b l) = ∏ l, ∑' a, g l a := by
  revert g
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ g : ι → α → ℝ≥0∞,
    ∑' b : ι → α, ∏ l, g l (b l) = ∏ l, ∑' a, g l a) ?_ ?_ ?_ ι
  ·
    intro ι κ _ e ih g
    let _ : Fintype ι := Fintype.ofEquiv κ e.symm
    rw [← e.prod_comp, ← ih, ← (e.arrowCongr (Equiv.refl α)).tsum_eq]
    simp [← e.prod_comp]
  ·
    simp
  ·
    intro ι _ ih g
    rw [← Equiv.piOptionEquivProd.symm.tsum_eq, ENNReal.tsum_prod']
    simp [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih]

open Real
open ENNReal (ofReal)

theorem HasSum.tsum_ofReal_eq {σ : Type*} {f : σ → ℝ} {S : ℝ} (series : HasSum f S)
    (nonneg : ∀ n, 0 ≤ f n) : ∑' n, ofReal (f n) = ofReal S := by
  rw [← ENNReal.ofReal_tsum_of_nonneg nonneg series.summable, series.tsum_eq]

theorem ENNReal.tsum_ite_le_one_sub_mul_pow {y : ℝ≥0∞} (hy : y < 1) (n : ℕ) :
    ∑' s, (if n ≤ s then (1 - y) * y ^ s else 0) = y ^ n := by
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := n), Finset.sum_eq_zero (by grind)]
  simp [pow_add, ← mul_assoc, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
    ENNReal.mul_inv_cancel (tsub_pos_of_lt hy).ne']

theorem Real.one_sub_exp_neg_div_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 - exp (-a)) / (1 - exp (-b)) ≤ a / b * exp (max (b - a) 0) := by
  have slope {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (le : x ≤ y) :
      (exp x - 1) / x ≤ (exp y - 1) / y := by
    simpa using convexOn_exp.secant_mono (a := 0) trivial trivial trivial hx hy le
  rw [div_le_iff₀ (by simpa)]
  obtain le | le := le_total a b
  · simpa [le, exp_neg, exp_sub, field, sub_mul, mul_comm b] using slope ha.ne' hb.ne' le
  · have reflected := slope (x := -a) (y := -b) (by grind) (by grind) (neg_le_neg le)
    simp [le, field] at reflected ⊢
    linarith

noncomputable def geometricProb (t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (1 - ofReal (exp (-t))) * ofReal (exp (-t)) ^ n

section One

variable {t k : ℝ} (ht : 0 < t)
include ht

theorem tsum_ite_geometricProb_le (x : ℝ) :
    ∑' n : ℕ, (if x ≤ t * n then geometricProb t n else 0) ≤ ofReal (exp (-x)) := by
  let N := ⌈x / t⌉₊
  have le_iff (n : ℕ) : x ≤ t * n ↔ N ≤ n := by rw [Nat.ceil_le, div_le_iff₀' ht]
  calc _ = ofReal (exp (-t)) ^ N := by
        simp only [le_iff]
        exact ENNReal.tsum_ite_le_one_sub_mul_pow (by simpa) N
    _ = ofReal (exp (-(t * N))) := by
        rw [← ENNReal.ofReal_pow (exp_nonneg _), ← exp_nat_mul, mul_neg, mul_comm]
    _ ≤ _ := by grw [← (le_iff N).2 le_rfl]

theorem tsum_geometricProb_mul_exp_le (hk : 0 < t + k) :
    ∑' n, geometricProb t n * ofReal (exp (-(k * n))) ≤ ofReal (t / (t + k) * exp (max k 0)) := by
  let z := exp (-(t + k))
  have term_eq (n : ℕ) :
      geometricProb t n * ofReal (exp (-(k * n))) = (1 - ofReal (exp (-t))) * ofReal z ^ n := by
    simp [geometricProb, z, ← ENNReal.ofReal_pow, exp_nonneg, ← exp_nat_mul, mul_assoc,
      ← ENNReal.ofReal_mul, ← exp_add, mul_add, mul_comm k, add_comm]
  calc _ = ofReal ((1 - exp (-t)) / (1 - z)) := by
        rw [ENNReal.ofReal_div_of_pos (by simpa [z] using by linarith)]
        simp [term_eq, ENNReal.tsum_mul_left, ENNReal.ofReal_sub, z, exp_nonneg, div_eq_mul_inv]
    _ ≤ _ := by grw [one_sub_exp_neg_div_le ht hk, add_sub_cancel_left]

end One

variable {σ : Type*} [Fintype σ] {w k : σ → ℝ} (hw : ∀ v, 0 < w v)
include hw

theorem tsum_prod_geometricProb : ∑' a : σ → ℕ, ∏ v, geometricProb (w v) (a v) = 1 := by
  have total (v) : ∑' n, geometricProb (w v) n = 1 := by
    have lt : ofReal (exp (-w v)) < 1 := by simpa using hw v
    simpa using! ENNReal.tsum_ite_le_one_sub_mul_pow lt 0
  simp [ENNReal.tsum_pi_prod fun v ↦ geometricProb (w v), total]

theorem tsum_prod_geometricProb_mul_le (hk : ∀ v, 0 < w v + k v) {g : σ → ℝ}
    (hg : ∀ v, w v / (w v + k v) * exp (max (k v) 0) ≤ g v) {C : ℝ} (hC : 0 ≤ C) {A : Type*}
    {e : A → σ → ℕ} (he : e.Injective) {f : A → ℝ≥0∞}
    (le : ∀ a, f a ≤ ofReal (C * exp (-∑ v, k v * e a v))) :
    ∑' a, (∏ v, geometricProb (w v) (e a v)) * f a ≤ ofReal (C * ∏ v, g v) := by
  let term (v) (n : ℕ) := geometricProb (w v) n * ofReal (exp (-(k v * n)))
  calc _ ≤ ∑' a : σ → ℕ, (∏ v, geometricProb (w v) (a v)) * ofReal (C * exp (-∑ v, k v * a v)) := by
        grw [le, ← ENNReal.tsum_comp_le_tsum_of_injective he]
    _ = ofReal C * ∑' a : σ → ℕ, ∏ v, term v (a v) := by
        simp [term, ← Finset.sum_neg_distrib, exp_sum, ENNReal.ofReal_mul hC, exp_nonneg,
          ENNReal.ofReal_prod_of_nonneg, Finset.prod_mul_distrib, ← ENNReal.tsum_mul_left,
          mul_left_comm]
    _ ≤ ofReal C * ∏ v, ofReal (g v) := by
        grw [ENNReal.tsum_pi_prod, ← hg, ← tsum_geometricProb_mul_exp_le (hw _) (hk _)]
    _ = _ := by
        rw [ENNReal.ofReal_mul hC,
          ENNReal.ofReal_prod_of_nonneg fun v _ ↦ (hg v).trans' (by positivity [hw v, hk v])]
