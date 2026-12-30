import Mathlib

open Filter Topology Complex
open scoped Classical

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.EulerP

variable {e : ℕ → ℂ} {C : ℝ} {X : ℂ}

theorem term_le (he : ∀ j, ‖e j‖ ≤ C ^ j) (j : ℕ) : ‖X ^ j * e j‖ ≤ (C * ‖X‖) ^ j := by
  rw [norm_mul, norm_pow, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (he j) (by positivity)

theorem tail (h0 : e 0 = 1) (he : ∀ j, ‖e j‖ ≤ C ^ j) (hX : C * ‖X‖ ≤ 1 / 4) :
    ‖∑' j, X ^ j * e j - 1 - X * e 1‖ ≤ 4 / 3 * (C * ‖X‖) ^ 2 := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (he 1)
  set u := C * ‖X‖ with hu
  have u0 : 0 ≤ u := by positivity
  have u1 : u < 1 := by linarith
  have hs : Summable fun j => X ^ j * e j := .of_norm_bounded (summable_geometric_of_lt_one u0 u1) (term_le he)
  rw [← hs.sum_add_tsum_nat_add 2]
  have e1 : ∑ i ∈ Finset.range 2, X ^ i * e i + ∑' i, X ^ (i + 2) * e (i + 2) - 1 - X * e 1 = ∑' i, X ^ (i + 2) * e (i + 2) := by
    simp [Finset.sum_range_succ, h0]; ring
  rw [e1]
  refine (tsum_of_norm_bounded ((hasSum_geometric_of_lt_one u0 u1).mul_right (u ^ 2)) fun i => (term_le he _).trans_eq (pow_add _ _ _)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  norm_num; linarith

theorem near (h0 : e 0 = 1) (he : ∀ j, ‖e j‖ ≤ C ^ j) (hX : C * ‖X‖ ≤ 1 / 4) : ‖∑' j, X ^ j * e j - 1‖ ≤ 4 / 3 * (C * ‖X‖) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (he 1)
  have u0 : 0 ≤ C * ‖X‖ := by positivity
  have h1 := tail h0 he hX
  have h2 : ‖X * e 1‖ ≤ C * ‖X‖ := by simpa using term_le (X := X) he 1
  have h3 := norm_add_le (∑' j, X ^ j * e j - 1 - X * e 1) (X * e 1)
  rw [sub_add_cancel] at h3
  nlinarith

theorem slit (h0 : e 0 = 1) (he : ∀ j, ‖e j‖ ≤ C ^ j) (hX : C * ‖X‖ ≤ 1 / 4) : ∑' j, X ^ j * e j ∈ slitPlane := by
  have := mem_slitPlane_of_norm_lt_one (z := ∑' j, X ^ j * e j - 1) (by linarith [near h0 he hX])
  simpa using this

theorem log_near (h0 : e 0 = 1) (he : ∀ j, ‖e j‖ ≤ C ^ j) (hX : C * ‖X‖ ≤ 1 / 4) :
    ‖log (∑' j, X ^ j * e j) - X * e 1‖ ≤ 3 * (C * ‖X‖) ^ 2 := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (he 1)
  have u0 : 0 ≤ C * ‖X‖ := by positivity
  have h1 := tail h0 he hX
  have h2 := near h0 he hX
  set z := ∑' j, X ^ j * e j - 1 with hz
  have h3 := norm_log_one_add_sub_self_le (z := z) (by linarith)
  have h4 : (1 - ‖z‖)⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num; linarith
  have h5 : ‖z‖ ^ 2 ≤ (4 / 3 * (C * ‖X‖)) ^ 2 := by gcongr
  have h6 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ (4 / 3 * (C * ‖X‖)) ^ 2 * (3 / 2) :=
    mul_le_mul h5 h4 (inv_nonneg.2 (by linarith)) (by positivity)
  have h7 := norm_add_le (log (1 + z) - z) (z - X * e 1)
  rw [sub_add_sub_cancel, show 1 + z = ∑' j, X ^ j * e j by rw [hz]; ring] at h7
  rw [show 1 + z = ∑' j, X ^ j * e j by rw [hz]; ring] at h3
  nlinarith [sq_nonneg (C * ‖X‖)]

theorem log_le (h0 : e 0 = 1) (he : ∀ j, ‖e j‖ ≤ C ^ j) (hX : C * ‖X‖ ≤ 1 / 4) : ‖log (∑' j, X ^ j * e j)‖ ≤ 2 * (C * ‖X‖) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (he 1)
  have u0 : 0 ≤ C * ‖X‖ := by positivity
  have h1 := log_near h0 he hX
  have h2 : ‖X * e 1‖ ≤ C * ‖X‖ := by simpa using term_le (X := X) he 1
  have h3 := norm_add_le (log (∑' j, X ^ j * e j) - X * e 1) (X * e 1)
  rw [sub_add_cancel] at h3
  nlinarith

theorem norm_X {Q x : ℝ} {s : ℂ} (hQ : 1 ≤ Q) (hs : x ≤ s.re) : ‖(Q : ℂ) ^ (-s)‖ ≤ Q ^ (-x) := by
  rw [norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
  exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

theorem small {Q : ℝ} {s : ℂ} (hC : 0 ≤ C) (hQ : 1 ≤ Q) (h : 4 * C ≤ Q) (hs : 1 ≤ s.re) : C * ‖(Q : ℂ) ^ (-s)‖ ≤ 1 / 4 := by
  have h1 := norm_X hQ hs
  rw [Real.rpow_neg_one] at h1
  refine (mul_le_mul_of_nonneg_left h1 hC).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  linarith

theorem diff_log {Q : ℝ} (h0 : e 0 = 1) (he : ∀ j, ‖e j‖ ≤ C ^ j) (hQ : 1 ≤ Q) (h : 4 * C ≤ Q) :
    DifferentiableOn ℂ (fun s : ℂ => log (∑' j, ((Q : ℂ) ^ (-s)) ^ j * e j)) {s | 1 < s.re} := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (he 1)
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Q ≠ 0)
  refine DifferentiableOn.clog ?_ fun s hs => slit h0 he (small hC hQ h (le_of_lt hs))
  refine differentiableOn_tsum_of_summable_norm (u := fun j => (1 / 4 : ℝ) ^ j) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun j => Differentiable.differentiableOn ?_) (isOpen_lt continuous_const continuous_re) fun j s hs => ?_
  · exact ((differentiable_id.neg.const_cpow (.inl hQ0)).pow j).mul_const _
  · exact (term_le he j).trans (pow_le_pow_left₀ (by positivity) (small hC hQ h (le_of_lt hs)) j)

theorem prod {P ι : Type} (Q : P → ℝ) (hQ : ∀ v, 1 ≤ Q v) (hs : ∀ s : ℝ, 1 < s → Summable fun v => Q v ^ (-s)) (C : ℝ) (hC : 0 ≤ C) (T : Finset P)
    (hT : ∀ v ∉ T, 4 * C ≤ Q v) (e : ι → P → ℕ → ℂ) (h0 : ∀ σ v, e σ v 0 = 1) (he : ∀ σ v j, ‖e σ v j‖ ≤ C ^ j)
    (t : ι → P → ℝ) (M : P → ℝ) (hM : ∀ σ v, |t σ v| ≤ M v) (ht : ∀ σ, ∀ v ∉ T, t σ v = (e σ v 1).re) :
    ∃ D : ι → ℂ → ℂ, (∀ σ, DifferentiableOn ℂ (D σ) {s | 1 < s.re}) ∧ (∀ x > (1 : ℝ), ∃ L, ∀ σ (s : ℂ), x ≤ s.re → ‖D σ s‖ ≤ L) ∧
      (∃ A : ℝ, ∀ σ, ∀ s > (1 : ℝ), D σ s ≠ 0 ∧ |Real.log ‖D σ s‖ - ∑' v, t σ v * Q v ^ (-s)| ≤ A) ∧
      ∀ σ (s : ℂ), 1 < s.re → HasProd (fun v => if v ∈ T then 1 else ∑' j, ((Q v : ℂ) ^ (-s)) ^ j * e σ v j) (D σ s) := by
  let l : ι → P → ℂ → ℂ := fun σ v s => if v ∈ T then 0 else log (∑' j, ((Q v : ℂ) ^ (-s)) ^ j * e σ v j)
  have hl : ∀ σ v (x : ℝ) (s : ℂ), 1 ≤ x → x ≤ s.re → ‖l σ v s‖ ≤ 2 * (C * Q v ^ (-x)) := fun σ v x s hx h => by
    have : 0 ≤ Q v ^ (-x) := Real.rpow_nonneg (by linarith [hQ v]) _
    simp only [l]
    split_ifs with hv
    · rw [norm_zero]; positivity
    · refine (log_le (h0 σ v) (he σ v) (small hC (hQ v) (hT v hv) (hx.trans h))).trans ?_
      gcongr
      exact norm_X (hQ v) h
  have hu : ∀ x : ℝ, 1 < x → Summable fun v => 2 * (C * Q v ^ (-x)) := fun x hx => ((hs x hx).mul_left C).mul_left 2
  have hsum : ∀ σ (s : ℂ), 1 < s.re → Summable fun v => l σ v s := fun σ s h => .of_norm_bounded (hu _ h) fun v => hl σ v _ s h.le le_rfl
  refine ⟨fun σ s => exp (∑' v, l σ v s), fun σ s h => ?_, fun x hx => ⟨Real.exp (∑' v, 2 * (C * Q v ^ (-x))), fun σ s h => ?_⟩,
    ⟨∑' v, ((if v ∈ T then M v else 0) + 3 * (C ^ 2 * Q v ^ (-(2 : ℝ)))), fun σ s h => ⟨exp_ne_zero _, ?_⟩⟩, fun σ s h => ?_⟩
  · obtain ⟨x, h1, h2⟩ := exists_between (show 1 < s.re from h)
    have ho : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const continuous_re
    have : DifferentiableOn ℂ (fun s => ∑' v, l σ v s) {s | x < s.re} := by
      refine differentiableOn_tsum_of_summable_norm (hu x h1) (fun v => ?_) ho fun v s h => hl σ v x s h1.le (le_of_lt h)
      by_cases hv : v ∈ T
      · simp only [l, if_pos hv]; exact differentiableOn_const _
      · simp only [l, if_neg hv]
        exact (diff_log (h0 σ v) (he σ v) (hQ v) (hT v hv)).mono fun s (h : x < s.re) => h1.trans h
    exact (this.differentiableAt (ho.mem_nhds h2)).cexp.differentiableWithinAt
  · exact (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (tsum_of_norm_bounded (hu x hx).hasSum fun v => hl σ v x s hx.le h))
  · have h1 := hsum σ s (by simpa using h)
    have hA : Summable fun v => (if v ∈ T then M v else 0) + 3 * (C ^ 2 * Q v ^ (-(2 : ℝ))) :=
      (summable_of_ne_finset_zero (s := T) fun v hv => if_neg hv).add (((hs 2 one_lt_two).mul_left _).mul_left _)
    have hb : ∀ v, ‖(l σ v s).re - t σ v * Q v ^ (-s)‖ ≤ (if v ∈ T then M v else 0) + 3 * (C ^ 2 * Q v ^ (-(2 : ℝ))) := fun v => by
      have q0 : 0 < Q v := by linarith [hQ v]
      have : 0 ≤ Q v ^ (-(2 : ℝ)) := Real.rpow_nonneg q0.le _
      simp only [l]
      split_ifs with hv
      · rw [zero_re, zero_sub, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg q0.le _)]
        refine le_add_of_le_of_nonneg ((mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hM σ v)) (by positivity)
        exact Real.rpow_le_one_of_one_le_of_nonpos (hQ v) (by linarith)
      · have h2 := log_near (h0 σ v) (he σ v) (small (s := s) hC (hQ v) (hT v hv) (by simpa using h.le))
        have h3 : t σ v * Q v ^ (-s) = ((Q v : ℂ) ^ (-(s : ℂ)) * e σ v 1).re := by
          rw [← ofReal_neg, ← ofReal_cpow q0.le, re_ofReal_mul, ht σ v hv, mul_comm]
        rw [h3, ← sub_re, zero_add]
        refine (abs_re_le_norm _).trans (h2.trans ?_)
        have h4 := norm_X (s := s) (x := 1) (hQ v) (by simpa using h.le)
        have h5 : Q v ^ (-(2 : ℝ)) = (Q v ^ (-(1 : ℝ))) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le]; norm_num
        rw [h5, mul_pow]
        gcongr
    have h2 : Summable fun v => (l σ v s).re := (hasSum_re h1.hasSum).summable
    have h3 : Summable fun v => t σ v * Q v ^ (-s) := by
      simpa using h2.sub (Summable.of_norm_bounded hA hb)
    rw [norm_exp, Real.log_exp, re_tsum h1, ← h2.tsum_sub h3]
    exact tsum_of_norm_bounded hA.hasSum hb
  · convert (hsum σ s h).hasSum.cexp using 2 with v
    simp only [Function.comp, l]
    split_ifs with hv
    · exact exp_zero.symm
    · exact (exp_log (slitPlane_ne_zero (slit (h0 σ v) (he σ v) (small hC (hQ v) (hT v hv) h.le)))).symm

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.EulerP
