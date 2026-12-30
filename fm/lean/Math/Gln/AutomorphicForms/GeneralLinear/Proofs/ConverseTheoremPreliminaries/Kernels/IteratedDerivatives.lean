import Mathlib

open Filter Set NormedSpace
open scoped ContDiff Topology fwdDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionKernelExistence

theorem fd_le (s : ℝ) (s0 : 0 ≤ s) (N : ℕ) : ∀ (g : ℕ → ℝ → ℝ) (B : ℝ), (∀ i t, HasDerivAt (g i) (g (i + 1) t) t) →
    (∀ t, |g N t| ≤ B) → ∀ t, |(fwdDiff s)^[N] (g 0) t| ≤ s ^ N * B := by
  induction N with
  | zero => intro g B _ hB t; simpa using hB t
  | succ N ih =>
    intro g B hg hB t
    rw [Function.iterate_succ_apply]
    have := ih (fun i t => g i (t + s) - g i t) (s * B) (fun i t => by
      exact ((hg i (t + s)).comp_add_const t s).sub (hg i t)) (fun t => by
      have := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g N) (f' := g (N + 1)) (C := B)
        (fun x _ => (hg N x).hasDerivWithinAt) (fun x _ => hB x) (mem_univ t) (mem_univ (t + s))
      simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg s0] at this
      linarith) t
    calc _ ≤ s ^ N * (s * B) := this
      _ = _ := by ring

theorem fd_sum (s : ℝ) (s0 : 0 ≤ s) (N : ℕ) (g : ℕ → ℝ → ℝ) (B : ℝ) (hg : ∀ i t, HasDerivAt (g i) (g (i + 1) t) t)
    (hB : ∀ t, |g N t| ≤ B) : |∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j : ℝ) * g 0 (j * s)| ≤ s ^ N * B := by
  have h := fd_le s s0 N g B hg hB 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  have e : ∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j : ℝ) * g 0 (j * s) =
      (-1) ^ N * ∑ k ∈ Finset.range (N + 1), ((-1 : ℤ) ^ (N - k) * (N.choose k : ℤ)) • g 0 (0 + k • s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have : (-1 : ℝ) ^ N = (-1) ^ (N - j) * (-1) ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
    have h2 : ((-1 : ℝ) ^ (N - j)) * (-1) ^ (N - j) = 1 := by rw [← mul_pow]; simp
    rw [this]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, zero_add, nsmul_eq_mul]
    linear_combination (-(-1 : ℝ) ^ j * (N.choose j : ℝ) * g 0 (j * s)) * h2
  rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact h

section alg
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem ex_log : ∃ C δ : ℝ, 0 < δ ∧ ∀ u : A, ‖u - 1‖ ≤ δ → ∃ L : A, exp L = u ∧ ‖L‖ ≤ C * ‖u - 1‖ := by
  have h : HasStrictFDerivAt (exp : A → A) ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0 :=
    hasStrictFDerivAt_exp_zero
  have h1 := h.eventually_right_inverse
  have h2 := h.to_localInverse.hasFDerivAt.isBigO_sub
  rw [h.localInverse_apply_image] at h2
  rw [exp_zero] at h1 h2
  obtain ⟨C, hC⟩ := h2.bound
  obtain ⟨δ, d0, hd⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hC)
  refine ⟨C, δ / 2, by positivity, fun u hu => ?_⟩
  have := hd u (by rw [mem_ball_iff_norm]; linarith)
  exact ⟨_, this.1, by simpa using this.2⟩

def IteratedLeftMulFlowDeriv (f : A → ℝ) : ℕ → A × A → ℝ
  | 0 => fun p => f p.2
  | n + 1 => fun p => fderiv ℝ (IteratedLeftMulFlowDeriv f n) p (0, p.1 * p.2)

theorem contDiff_Ph₂ {f : A → ℝ} (hf : ContDiff ℝ ∞ f) : ∀ n, ContDiff ℝ ∞ (IteratedLeftMulFlowDeriv f n)
  | 0 => hf.comp contDiff_snd
  | n + 1 => ((contDiff_Ph₂ hf n).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const.prodMk (contDiff_fst.mul contDiff_snd))

theorem iteratedDeriv_eq_zero_of_not_mem {f : A → ℝ} {K : Set A} (hK : IsClosed K) (h : ∀ W, W ∉ K → f W = 0) :
    ∀ n (p : A × A), p.2 ∉ K → IteratedLeftMulFlowDeriv f n p = 0
  | 0 => fun p hp => h _ hp
  | n + 1 => fun p hp => by
    have : IteratedLeftMulFlowDeriv f n =ᶠ[𝓝 p] fun _ => 0 :=
      mem_of_superset ((hK.isOpen_compl.preimage continuous_snd).mem_nhds hp) fun q hq => iteratedDeriv_eq_zero_of_not_mem hK h n q hq
    show fderiv ℝ (IteratedLeftMulFlowDeriv f n) p _ = 0
    rw [this.fderiv_eq]
    simp

theorem hasDerivAt_iteratedDeriv_exp_mul {f : A → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (L Z : A) (t : ℝ) :
    HasDerivAt (fun t : ℝ => IteratedLeftMulFlowDeriv f n (L, exp (t • L) * Z)) (IteratedLeftMulFlowDeriv f (n + 1) (L, exp (t • L) * Z)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (L, exp (t • L) * Z)) (0, L * (exp (t • L) * Z)) t := by
    rw [← mul_assoc]
    exact (hasDerivAt_const t L).prodMk ((hasDerivAt_exp_smul_const' L t).mul_const Z)
  exact (((contDiff_Ph₂ hf n).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h1

end alg
end GeneralLinearForms.Proofs₂.ConvolutionKernelExistence
