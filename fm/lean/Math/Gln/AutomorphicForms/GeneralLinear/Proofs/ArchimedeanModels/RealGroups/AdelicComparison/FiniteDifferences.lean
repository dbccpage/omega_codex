import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Kernels.IteratedDerivatives

open Filter Set NormedSpace
open scoped ContDiff Topology fwdDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelFiniteDifferences
open GeneralLinearForms.Proofs₂.ConvolutionKernelExistence (ex_log)

theorem fd_le (s : ℝ) (s0 : 0 ≤ s) (N : ℕ) : ∀ (g : ℕ → ℝ → ℂ) (B : ℝ), (∀ i < N, ∀ t, HasDerivAt (g i) (g (i + 1) t) t) →
    (∀ t, ‖g N t‖ ≤ B) → ∀ t, ‖(fwdDiff s)^[N] (g 0) t‖ ≤ s ^ N * B := by
  induction N with
  | zero => intro g B _ hB t; simpa using hB t
  | succ N ih =>
    intro g B hg hB t
    rw [Function.iterate_succ_apply]
    have := ih (fun i t => g i (t + s) - g i t) (s * B) (fun i hi t => by
      exact ((hg i (by omega) (t + s)).comp_add_const t s).sub (hg i (by omega) t)) (fun t => by
      have := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g N) (f' := g (N + 1)) (C := B)
        (fun x _ => (hg N (by omega) x).hasDerivWithinAt) (fun x _ => hB x) (mem_univ t) (mem_univ (t + s))
      simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg s0] at this
      linarith) t
    calc _ ≤ s ^ N * (s * B) := this
      _ = _ := by ring

theorem fd_sum (s : ℝ) (s0 : 0 ≤ s) (N : ℕ) (g : ℕ → ℝ → ℂ) (B : ℝ) (hg : ∀ i < N, ∀ t, HasDerivAt (g i) (g (i + 1) t) t)
    (hB : ∀ t, ‖g N t‖ ≤ B) : ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * (N.choose j : ℂ) * g 0 (j * s)‖ ≤ s ^ N * B := by
  have h := fd_le s s0 N g B hg hB 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  have e : ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * (N.choose j : ℂ) * g 0 (j * s) =
      (-1) ^ N * ∑ k ∈ Finset.range (N + 1), ((-1 : ℤ) ^ (N - k) * (N.choose k : ℤ)) • g 0 (0 + k • s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have : (-1 : ℂ) ^ N = (-1) ^ (N - j) * (-1) ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
    have h2 : ((-1 : ℂ) ^ (N - j)) * (-1) ^ (N - j) = 1 := by rw [← mul_pow]; simp
    rw [this]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, zero_add, nsmul_eq_mul]
    linear_combination (-(-1 : ℂ) ^ j * (N.choose j : ℂ) * g 0 (j * s)) * h2
  rw [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact h

section alg
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def IteratedOneParameterDerivative (f : A → ℂ) : ℕ → A × A → ℂ
  | 0 => fun p => f p.2
  | n + 1 => fun p => fderiv ℝ (IteratedOneParameterDerivative f n) p (0, p.1 * p.2)

theorem contDiff_Ph {f : A → ℂ} : ∀ j m : ℕ, ContDiff ℝ ((m + j : ℕ) : ℕ∞ω) f → ContDiff ℝ (m : ℕ∞ω) (IteratedOneParameterDerivative f j)
  | 0, m, hf => by
    have := hf.comp (contDiff_snd (E := A) (F := A))
    simp only [add_zero] at this
    exact this
  | j + 1, m, hf => by
    have h := contDiff_Ph j (m + 1) (by rwa [show m + 1 + j = m + (j + 1) by omega])
    exact (h.fderiv_right (m := (m : ℕ∞ω)) (by push_cast; exact le_rfl)).clm_apply
      (contDiff_const.prodMk (contDiff_fst.mul contDiff_snd))

theorem iteratedFlowDeriv_eq_zero_of_notMem {f : A → ℂ} {K : Set A} (hK : IsClosed K) (h : ∀ W, W ∉ K → f W = 0) :
    ∀ n (p : A × A), p.2 ∉ K → IteratedOneParameterDerivative f n p = 0
  | 0 => fun p hp => h _ hp
  | n + 1 => fun p hp => by
    have : IteratedOneParameterDerivative f n =ᶠ[𝓝 p] fun _ => 0 :=
      mem_of_superset ((hK.isOpen_compl.preimage continuous_snd).mem_nhds hp) fun q hq => iteratedFlowDeriv_eq_zero_of_notMem hK h n q hq
    show fderiv ℝ (IteratedOneParameterDerivative f n) p _ = 0
    rw [this.fderiv_eq]
    simp

theorem hasDerivAt_iteratedFlowDeriv {f : A → ℂ} {N : ℕ} (hf : ContDiff ℝ (N : ℕ∞ω) f) (n : ℕ) (hn : n < N) (L Z : A) (t : ℝ) :
    HasDerivAt (fun t : ℝ => IteratedOneParameterDerivative f n (L, exp (t • L) * Z)) (IteratedOneParameterDerivative f (n + 1) (L, exp (t • L) * Z)) t := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  have h1 : HasDerivAt (fun t : ℝ => (L, exp (t • L) * Z)) (0, L * (exp (t • L) * Z)) t := by
    rw [← mul_assoc]
    exact (hasDerivAt_const t L).prodMk ((hasDerivAt_exp_smul_const' L t).mul_const Z)
  have h2 : ContDiff ℝ ((1 : ℕ) : ℕ∞ω) (IteratedOneParameterDerivative f n) := contDiff_Ph n 1 (hf.of_le (by exact_mod_cast (by omega : 1 + n ≤ N)))
  exact ((h2.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h1

theorem dif_pure [ProperSpace A] {f : A → ℂ} (N : ℕ) (hf : ContDiff ℝ (N : ℕ∞ω) f) (hc : HasCompactSupport f) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ (u : Aˣ) (Z : A), ‖u.val - 1‖ ≤ δ →
      ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * (N.choose j : ℂ) * f (((u ^ j)⁻¹ : Aˣ).val * Z)‖ ≤ C * ‖u.val - 1‖ ^ N := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  obtain ⟨C0, δ, d0, hl⟩ := ex_log (A := A)
  have hcN : Continuous (IteratedOneParameterDerivative f N) := (contDiff_Ph N 0 (by simpa using hf)).continuous
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : A) 1).prod hc).exists_bound_of_continuousOn hcN.continuousOn
  have hB' : ∀ p : A × A, ‖p.1‖ ≤ 1 → ‖IteratedOneParameterDerivative f N p‖ ≤ |B| := fun p hp => by
    by_cases h : p.2 ∈ tsupport f
    · exact (hB p ⟨by simpa using hp, h⟩).trans (le_abs_self B)
    · rw [iteratedFlowDeriv_eq_zero_of_notMem (isClosed_tsupport f) (fun W hW => image_eq_zero_of_notMem_tsupport hW) N p h, norm_zero]
      exact abs_nonneg B
  refine ⟨C0 ^ N * |B|, δ, d0, fun u Z hu => ?_⟩
  obtain ⟨L0, e0, n0⟩ := hl u hu
  set s := ‖-L0‖ with hs
  have s0 : 0 ≤ s := norm_nonneg _
  let L1 := s⁻¹ • (-L0)
  have n1 : ‖L1‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have e1 : s • L1 = -L0 := by
    by_cases h : s = 0
    · rw [h, zero_smul]; exact (norm_eq_zero.1 h).symm
    · exact smul_inv_smul₀ h _
  have e2 : exp (-L0) = (u⁻¹ : Aˣ).val := by rw [← Ring.inverse_exp, e0, Ring.inverse_unit]
  have := fd_sum s s0 N (fun i t => IteratedOneParameterDerivative f i (L1, exp (t • L1) * Z)) |B| (fun i hi t => hasDerivAt_iteratedFlowDeriv hf i hi L1 Z t)
    (fun t => hB' _ n1)
  have e3 : ∀ j : ℕ, exp (((j : ℝ) * s) • L1) = ((u ^ j)⁻¹ : Aˣ).val := fun j => by
    rw [mul_smul, e1, Nat.cast_smul_eq_nsmul, exp_nsmul, e2, ← inv_pow, Units.val_pow_eq_pow_val]
  simp only [IteratedOneParameterDerivative, e3] at this
  refine this.trans ?_
  rw [mul_right_comm, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 ?_ N) (abs_nonneg B)
  rw [hs, norm_neg]; exact n0

end alg
end GeneralLinearForms.Proofs₂.KernelFiniteDifferences
