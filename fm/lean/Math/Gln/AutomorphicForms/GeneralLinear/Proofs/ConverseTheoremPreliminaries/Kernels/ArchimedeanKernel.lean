import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Kernels.IteratedDerivatives

open Filter Set NormedSpace
open scoped ContDiff Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionKernelExistence

section alg
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [ProperSpace A]

theorem dif_pure {f : A → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (N : ℕ) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ (u : Aˣ) (Z : A), ‖u.val - 1‖ ≤ δ →
      |∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j : ℝ) * f (((u ^ j)⁻¹ : Aˣ).val * Z)| ≤ C * ‖u.val - 1‖ ^ N := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ A
  obtain ⟨C0, δ, d0, hl⟩ := ex_log (A := A)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : A) 1).prod hc).exists_bound_of_continuousOn
    (contDiff_Ph₂ hf N).continuous.continuousOn
  have hB' : ∀ p : A × A, ‖p.1‖ ≤ 1 → |IteratedLeftMulFlowDeriv f N p| ≤ |B| := fun p hp => by
    by_cases h : p.2 ∈ tsupport f
    · exact (hB p ⟨by simpa using hp, h⟩).trans (le_abs_self B)
    · rw [iteratedDeriv_eq_zero_of_not_mem (isClosed_tsupport f) (fun W hW => image_eq_zero_of_notMem_tsupport hW) N p h, abs_zero]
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
  have := fd_sum s s0 N (fun i t => IteratedLeftMulFlowDeriv f i (L1, exp (t • L1) * Z)) |B| (fun i t => hasDerivAt_iteratedDeriv_exp_mul hf i L1 Z t)
    (fun t => hB' _ n1)
  have e3 : ∀ j : ℕ, exp (((j : ℝ) * s) • L1) = ((u ^ j)⁻¹ : Aˣ).val := fun j => by
    rw [mul_smul, e1, Nat.cast_smul_eq_nsmul, exp_nsmul, e2, ← inv_pow, Units.val_pow_eq_pow_val]
  simp only [IteratedLeftMulFlowDeriv, e3] at this
  refine this.trans ?_
  rw [mul_right_comm, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 ?_ N) (abs_nonneg B)
  rw [hs, norm_neg]; exact n0

def ArchimedeanBumpKernel (Sq : A → ℝ) (r : ℝ) (Z : A) : ℝ :=
  Real.smoothTransition (r - Sq (Z - 1)) * Real.smoothTransition (r - Sq (Ring.inverse Z - 1))

theorem lt_of_archimedeanBumpKernel_ne_zero {Sq : A → ℝ} {r : ℝ} {Z : A} (h : ArchimedeanBumpKernel Sq r Z ≠ 0) : Sq (Z - 1) < r ∧ Sq (Ring.inverse Z - 1) < r := by
  constructor <;> by_contra c
  · exact h (by rw [ArchimedeanBumpKernel, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  · exact h (by rw [ArchimedeanBumpKernel, Real.smoothTransition.zero_of_nonpos (x := r - Sq (Ring.inverse Z - 1)) (by linarith), mul_zero])

theorem contDiff_and_hasCompactSupport_FF {Sq : A → ℝ} (hS : ContDiff ℝ ∞ Sq) {r : ℝ} (hr : ∀ X, Sq X < r → ‖X‖ ≤ 1 / 2) :
    ContDiff ℝ ∞ (ArchimedeanBumpKernel Sq r) ∧ HasCompactSupport (ArchimedeanBumpKernel Sq r) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun Z => ?_, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (1 : A) (1 / 2)) fun Z hZ => by
      rw [mem_closedBall_iff_norm]; exact hr _ (lt_of_archimedeanBumpKernel_ne_zero hZ).1⟩
  by_cases h : ‖Z - 1‖ < 1
  · obtain ⟨u, rfl⟩ : IsUnit Z := by
      have := isUnit_one_sub_of_norm_lt_one (x := 1 - Z) (by rwa [norm_sub_rev])
      rwa [sub_sub_cancel] at this
    have t : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    exact (t.contDiffAt.comp _ (contDiffAt_const.sub (hS.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)))).mul
      (t.contDiffAt.comp _ (contDiffAt_const.sub (hS.contDiffAt.comp _ ((contDiffAt_ringInverse ℝ u).sub contDiffAt_const))))
  · have o : IsOpen {W : A | 1 / 2 < ‖W - 1‖} := isOpen_lt continuous_const (by fun_prop)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (mem_of_superset (o.mem_nhds (by
      show 1 / 2 < ‖Z - 1‖
      linarith)) fun W (hW : 1 / 2 < ‖W - 1‖) => ?_)
    by_contra c
    exact absurd (hr _ (lt_of_archimedeanBumpKernel_ne_zero c).1) (not_le.2 hW)

end alg
end GeneralLinearForms.Proofs₂.ConvolutionKernelExistence
