import Mathlib

noncomputable section
namespace AnalyticNumberTheory
open scoped Classical

def ExpBoundedBelow (f : ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ t : ℝ, Real.exp (-(C * (1 + |t|))) ≤ ‖f t‖

lemma ExpBoundedBelow.mul {f g : ℝ → ℂ} (hf : ExpBoundedBelow f) (hg : ExpBoundedBelow g) : ExpBoundedBelow (fun t => f t * g t) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun t => ?_⟩
  rw [norm_mul, show -((C + D) * (1 + |t|)) = -(C * (1 + |t|)) + -(D * (1 + |t|)) by ring, Real.exp_add]
  exact mul_le_mul (hC t) (hD t) (Real.exp_pos _).le (norm_nonneg _)

lemma ExpBoundedBelow.mono {f g : ℝ → ℂ} (hf : ExpBoundedBelow f) (h : ∀ t, ‖f t‖ ≤ ‖g t‖) : ExpBoundedBelow g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun t => (hC t).trans (h t)⟩

lemma exp_neg_abs_log_mul_le {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.exp (-(|Real.log c| * (1 + |t|))) ≤ c := by
  rw [← Real.le_log_iff_exp_le hc]
  have h1 := neg_abs_le (Real.log c)
  have h2 := mul_nonneg (abs_nonneg (Real.log c)) (abs_nonneg t)
  nlinarith

lemma ExpBoundedBelow.of_le {f : ℝ → ℂ} {c : ℝ} (hc : 0 < c) (h : ∀ t, c ≤ ‖f t‖) : ExpBoundedBelow f :=
  ⟨|Real.log c|, fun t => (exp_neg_abs_log_mul_le hc t).trans (h t)⟩

lemma ExpBoundedBelow.one : ExpBoundedBelow (fun _ => 1) := ExpBoundedBelow.of_le one_pos (fun _ => by simp)

lemma ExpBoundedBelow.prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℂ) (h : ∀ i ∈ S, ExpBoundedBelow (f i)) :
    ExpBoundedBelow (fun t => ∏ i ∈ S, f i t) := by
  induction S using Finset.induction_on with
  | empty => simpa using ExpBoundedBelow.one
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma ExpBoundedBelow.pow {f : ℝ → ℂ} (hf : ExpBoundedBelow f) (n : ℕ) : ExpBoundedBelow (fun t => f t ^ n) := by
  induction n with
  | zero => simpa using ExpBoundedBelow.one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma ExpBoundedBelow.of_one_le_abs {f : ℝ → ℂ} (h0 : ∀ t, f t ≠ 0) (hc : Continuous fun t => (f t)⁻¹) (C : ℝ)
    (h : ∀ t : ℝ, 1 ≤ |t| → Real.exp (-(C * (1 + |t|))) ≤ ‖f t‖) : ExpBoundedBelow f := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hM0 : 0 < M := by
    have h1 := hM 0 (by simp)
    have h2 : 0 < ‖(f 0)⁻¹‖ := norm_pos_iff.2 (inv_ne_zero (h0 0))
    linarith
  refine ⟨max C |Real.log M⁻¹|, fun t => ?_⟩
  have ht : 0 ≤ 1 + |t| := by positivity
  rcases le_total 1 |t| with h1 | h1
  · refine le_trans (Real.exp_le_exp.2 ?_) (h t h1)
    have := mul_le_mul_of_nonneg_right (le_max_left C |Real.log M⁻¹|) ht
    linarith
  · refine le_trans (Real.exp_le_exp.2 ?_) ((exp_neg_abs_log_mul_le (inv_pos.2 hM0) t).trans ?_)
    · have := mul_le_mul_of_nonneg_right (le_max_right C |Real.log M⁻¹|) ht
      linarith
    · have h2 := hM t (abs_le.1 h1)
      rw [norm_inv] at h2
      exact inv_le_of_inv_le₀ (norm_pos_iff.2 (h0 t)) h2

end AnalyticNumberTheory
