import Gln.ForMathlib.Complements

open Finset Complex
open scoped ComplexOrder

namespace Science.PrimeIdealTheorem

private theorem nonneg_of_eqOn_lSeries {a : ℕ → ℂ} (ha : 0 ≤ a) (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | 0 < s.re}) (e : ∀ s : ℂ, 1 < s.re → F s = LSeries a s)
    {σ : ℝ} (h0 : 0 < σ) (h2 : σ ≤ 2) : 0 ≤ F σ := by
  have hab : LSeries.abscissaOfAbsConv a < (2 : ℝ) :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun y hy =>
      hs y (by simpa using hy)).trans_lt (by exact_mod_cast one_lt_two)
  have hd : DifferentiableOn ℂ (fun z => F (-z)) (Metric.ball (-2) 2) := by
    refine hF.comp differentiable_neg.differentiableOn fun z hz => ?_
    have := (abs_re_le_norm (z - -2)).trans_lt (mem_ball_iff_norm.1 hz)
    simp only [sub_neg_eq_add, add_re, re_ofNat, abs_lt] at this
    simp only [Set.mem_ofPred_eq, neg_re]
    linarith [this.2]
  have := hd.nonneg_of_iteratedDeriv_nonneg (fun n => ?_) (z := -σ) ?_ ?_
  · simpa using this
  · have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
    have e' : Set.EqOn F (LSeries a) {s | 1 < s.re} := e
    rw [iteratedDeriv_comp_neg, neg_neg, smul_eq_mul, e'.iteratedDeriv_of_isOpen ho n (by simp)]
    simpa using LSeries.iteratedDeriv_alternating ha hab n
  · rw [neg_le_neg_iff]; exact_mod_cast h2
  · rw [mem_ball_iff_norm, show -(σ : ℂ) - -2 = ((2 - σ : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith

theorem sum_term_le_of_eqOn_lSeries {a : ℕ → ℂ} (ha : 0 ≤ a) (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | 0 < s.re}) (e : ∀ s : ℂ, 1 < s.re → F s = LSeries a s)
    {σ : ℝ} (h0 : 0 < σ) (h2 : σ ≤ 2) (S : Finset ℕ) : ∑ n ∈ S, LSeries.term a σ n ≤ F σ := by
  set a' : ℕ → ℂ := fun n => if n ∈ S then a n else 0 with ha'
  have ht : ∀ s, HasSum (LSeries.term a' s) (∑ n ∈ S, LSeries.term a s n) := fun s => by
    have : ∑ n ∈ S, LSeries.term a s n = ∑ n ∈ S, LSeries.term a' s n :=
      sum_congr rfl fun n hn => by simp [LSeries.term_def, ha', hn]
    rw [this]
    exact hasSum_sum_of_ne_finset_zero fun n hn => by simp [LSeries.term_def, ha', hn]
  rw [← sub_nonneg]
  refine nonneg_of_eqOn_lSeries (a := a - a') (F := fun s => F s - ∑ n ∈ S, LSeries.term a s n) (fun n => ?_)
    (fun s h => (hs s h).sub (ht s).summable) (hF.sub ?_) (fun s h => ?_) h0 h2
  · simp only [ha', Pi.sub_apply, Pi.zero_apply]
    split_ifs
    · simp
    · simpa using ha n
  · exact DifferentiableOn.fun_sum fun n _ s _ =>
      (LSeries.hasDerivAt_term a n s).differentiableAt.differentiableWithinAt
  · rw [LSeries_sub (hs s h) (ht s).summable, e s h]
    congr 1
    exact (ht s).tsum_eq.symm

theorem add_mul_mul_apply {f g b c : ArithmeticFunction ℂ} (h1 : ∀ n : ℕ, (b * f) n = log n * f n)
    (h2 : ∀ n : ℕ, (c * g) n = log n * g n) (n : ℕ) : ((b + c) * (f * g)) n = log n * (f * g) n := by
  rw [show (b + c) * (f * g) = (b * f) * g + f * (c * g) by ring, ArithmeticFunction.add_apply,
    ArithmeticFunction.mul_apply (f := b * f), ArithmeticFunction.mul_apply (f := f),
    ArithmeticFunction.mul_apply (f := f), ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨h3, h4⟩ := Nat.mem_divisorsAntidiagonal.1 hz
  rw [← h3] at h4
  rw [h1, h2, ← h3, ← natCast_log, ← natCast_log, ← natCast_log, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast left_ne_zero_of_mul h4) (by exact_mod_cast right_ne_zero_of_mul h4)]
  push_cast
  ring

private theorem nonneg_of_mul_apply {r c : ArithmeticFunction ℂ} (h : ∀ n : ℕ, (c * r) n = log n * r n) (h1 : r 1 = 1)
    (hc : ∀ n, 0 ≤ c n) (n : ℕ) : 0 ≤ r n := by
  have hc1 : c 1 = 0 := by simpa [h1] using h 1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | _ | n
  · simp
  · simp [h1]
  have hl : 0 < Real.log ((n + 1 + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega))
  have : 0 ≤ (c * r) (n + 1 + 1) := by
    rw [ArithmeticFunction.mul_apply]
    refine sum_nonneg fun z hz => ?_
    obtain ⟨h3, -⟩ := Nat.mem_divisorsAntidiagonal.1 hz
    rcases eq_or_ne z.1 1 with h4 | h4
    · simp [h4, hc1]
    · refine mul_nonneg (hc _) (ih _ ?_)
      have h5 : z.1 ≠ 0 := by rintro h; simp [h] at h3
      have h6 : 2 ≤ z.1 := by omega
      nlinarith
  rw [h, ← natCast_log] at this
  have h2 := mul_nonneg (zero_le_real.2 (inv_pos.2 hl).le) this
  rwa [← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hl.ne', ofReal_one, one_mul] at h2

theorem le_of_mul_apply {r c : ArithmeticFunction ℂ} (h : ∀ n : ℕ, (c * r) n = log n * r n) (h1 : r 1 = 1)
    (hc : ∀ n, 0 ≤ c n) (n : ℕ) : c n ≤ log n * r n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [← h, ArithmeticFunction.mul_apply]
  have := single_le_sum (f := fun z : ℕ × ℕ => c z.1 * r z.2) (s := n.divisorsAntidiagonal)
    (fun z _ => mul_nonneg (hc _) (nonneg_of_mul_apply h h1 hc _)) (a := (n, 1)) (by simp [hn])
  simpa [h1] using this

end Science.PrimeIdealTheorem
