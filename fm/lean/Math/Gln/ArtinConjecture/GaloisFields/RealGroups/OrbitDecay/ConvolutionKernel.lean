import Gln.ArtinConjecture.GaloisFields.RealGroups.OrbitDecay.LeftMultiplicationJacobian
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix MeasureTheory Filter Topology Metric
noncomputable section
namespace ArtinGaloisProofs.SmoothKernelIntegral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

abbrev ComplexSquareMatrix₃ (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev ComplexMatrixCoords (N : ℕ) := Fin N → Fin N → ℂ

theorem good_ball : ∃ r > 0, ∀ Y : ComplexSquareMatrix₃ N, Y ∈ ball (0 : ComplexSquareMatrix₃ N) r → (1 + Y).det ≠ 0 ∧ 0 < LeftMulJacobian Y := by
  have ho : IsOpen {Y : ComplexSquareMatrix₃ N | (1 + Y).det ≠ 0 ∧ 0 < LeftMulJacobian Y} :=
    (isOpen_ne_fun contDiff_det_one_add.continuous continuous_const).inter (isOpen_lt continuous_const contDiff_leftMulJacobian.continuous)
  have h0 : (0 : ComplexSquareMatrix₃ N) ∈ {Y : ComplexSquareMatrix₃ N | (1 + Y).det ≠ 0 ∧ 0 < LeftMulJacobian Y} :=
    ⟨by simp, by rw [leftMulJacobian_zero]; exact one_pos⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho 0 h0
  exact ⟨r, hr, fun Y hY => hb hY⟩

def kk (h : ComplexSquareMatrix₃ N → ℂ) (p : ComplexSquareMatrix₃ N × ComplexMatrixCoords N) : ℂ :=
  h ((1 + p.1)⁻¹ * Matrix.of p.2) * (((|LeftMulJacobian p.1|)⁻¹ : ℝ) : ℂ)

def CutoffConvolutionKernel (χ : ComplexSquareMatrix₃ N → ℝ) (h : ComplexSquareMatrix₃ N → ℂ) (p : ComplexSquareMatrix₃ N × ComplexMatrixCoords N) : ℂ := ((χ p.1 : ℝ) : ℂ) * kk h p

theorem contDiffAt_kk {h : ComplexSquareMatrix₃ N → ℂ} (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (p : ComplexSquareMatrix₃ N × ComplexMatrixCoords N)
    (h1 : (1 + p.1).det ≠ 0) (h2 : 0 < LeftMulJacobian p.1) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kk h) p := by
  have hQ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ComplexSquareMatrix₃ N × ComplexMatrixCoords N => (1 + q.1)⁻¹ * Matrix.of q.2) p := by
    refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffAt.sum fun k _ => ((contDiffAt_inv_one_add_entry p.1 h1 i k).comp p contDiffAt_fst).mul
      ((contDiff_pi_entry k j).contDiffAt.comp p contDiffAt_snd)
  have hJ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ComplexSquareMatrix₃ N × ComplexMatrixCoords N => (((|LeftMulJacobian q.1|)⁻¹ : ℝ) : ℂ)) p := by
    have a1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : ComplexSquareMatrix₃ N => (|LeftMulJacobian Y|)⁻¹) p.1 :=
      (contDiff_leftMulJacobian.contDiffAt.abs h2.ne').inv (abs_pos.2 h2.ne').ne'
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p (a1.comp p contDiffAt_fst)
  exact (hh.contDiffAt.comp p hQ).mul hJ

theorem contDiff_KK {h : ComplexSquareMatrix₃ N → ℂ} (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) {χ : ComplexSquareMatrix₃ N → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hsub : ∀ Y ∈ tsupport χ, (1 + Y).det ≠ 0 ∧ 0 < LeftMulJacobian Y) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (CutoffConvolutionKernel χ h) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p.1 ∈ tsupport χ
  · exact ((Complex.ofRealCLM.contDiff.comp hχ).comp contDiff_fst).contDiffAt.mul
      (contDiffAt_kk hh p (hsub _ hp).1 (hsub _ hp).2)
  · have e : χ =ᶠ[𝓝 p.1] 0 := notMem_tsupport_iff_eventuallyEq.1 hp
    have e2 : CutoffConvolutionKernel χ h =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds e] with q hq
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Pi.zero_apply] at hq
      simp [CutoffConvolutionKernel, hq]
    exact contDiffAt_const.congr_of_eventuallyEq e2

def KernelSupportSet₂ (h : ComplexSquareMatrix₃ N → ℂ) (R : ℝ) : Set (ComplexMatrixCoords N) :=
  (fun q : ComplexSquareMatrix₃ N × ComplexSquareMatrix₃ N => (fun i j => ((1 + q.1) * q.2) i j : ComplexMatrixCoords N)) '' (closedBall (0 : ComplexSquareMatrix₃ N) R ×ˢ tsupport h)

theorem isCompact_SS {h : ComplexSquareMatrix₃ N → ℂ} (hc : HasCompactSupport h) (R : ℝ) : IsCompact (KernelSupportSet₂ h R) := by
  refine ((isCompact_closedBall _ _).prod hc).image ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.mul_apply]
  refine continuous_finset_sum _ fun k _ => Continuous.mul ?_ ?_
  · exact (continuous_apply k).comp ((continuous_apply i).comp (continuous_const.add continuous_fst))
  · exact (continuous_apply j).comp ((continuous_apply k).comp continuous_snd)

theorem KK_eq_zero_of_not_mem {h : ComplexSquareMatrix₃ N → ℂ} {χ : ComplexSquareMatrix₃ N → ℝ} {R : ℝ} (hχ : tsupport χ ⊆ closedBall 0 R)
    (hsub : ∀ Y ∈ tsupport χ, (1 + Y).det ≠ 0 ∧ 0 < LeftMulJacobian Y) (p : ComplexSquareMatrix₃ N × ComplexMatrixCoords N)
    (hp : p.1 ∉ closedBall (0 : ComplexSquareMatrix₃ N) R ∨ p.2 ∉ KernelSupportSet₂ h R) : CutoffConvolutionKernel χ h p = 0 := by
  by_cases h1 : p.1 ∈ tsupport χ
  · have hne := (hsub _ h1).1
    have hz : h ((1 + p.1)⁻¹ * Matrix.of p.2) = 0 := by
      by_contra hz
      refine hp.elim (fun h' => h' (hχ h1)) (fun h' => h' ?_)
      refine ⟨(p.1, (1 + p.1)⁻¹ * Matrix.of p.2), ⟨hχ h1, subset_tsupport _ (Function.mem_support.2 hz)⟩, ?_⟩
      funext i j
      simp [Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hne)]
    simp [CutoffConvolutionKernel, kk, hz]
  · simp [CutoffConvolutionKernel, image_eq_zero_of_notMem_tsupport h1]

theorem hasCompactSupport_KK {h : ComplexSquareMatrix₃ N → ℂ} (hc : HasCompactSupport h) {χ : ComplexSquareMatrix₃ N → ℝ} {R : ℝ}
    (hχ : tsupport χ ⊆ closedBall 0 R) (hsub : ∀ Y ∈ tsupport χ, (1 + Y).det ≠ 0 ∧ 0 < LeftMulJacobian Y) :
    HasCompactSupport (CutoffConvolutionKernel χ h) := by
  refine HasCompactSupport.intro ((isCompact_closedBall (0 : ComplexSquareMatrix₃ N) R).prod (isCompact_SS hc R)) fun p hp => ?_
  refine KK_eq_zero_of_not_mem hχ hsub p ?_
  by_contra hc'
  push_neg at hc'
  exact hp ⟨hc'.1, hc'.2⟩

theorem conv_eq {h : ComplexSquareMatrix₃ N → ℂ} {χ : ComplexSquareMatrix₃ N → ℝ} (Y : ComplexSquareMatrix₃ N) (hχ1 : χ Y = 1) (h1 : (1 + Y).det ≠ 0)
    (v : ComplexSquareMatrix₃ N → ℂ) (w : ComplexSquareMatrix₃ N) :
    ∫ x : ComplexMatrixCoords N, h (Matrix.of x) * v (w * (1 + Y) * Matrix.of x) =
      ∫ x : ComplexMatrixCoords N, CutoffConvolutionKernel χ h (Y, x) * v (w * Matrix.of x) := by
  have hB : IsUnit (1 + Y).det := isUnit_iff_ne_zero.2 h1
  have e := cov (1 + Y) hB (fun x => h ((1 + Y)⁻¹ * Matrix.of x) * v (w * Matrix.of x))
  have eo : ∀ x : ComplexMatrixCoords N, Matrix.of (Lmul (1 + Y) x) = (1 + Y) * Matrix.of x := fun x => by ext i j; rfl
  simp only [eo] at e
  simp only [Matrix.nonsing_inv_mul_cancel_left _ _ hB] at e
  simp only [← Matrix.mul_assoc] at e
  rw [e, ← integral_smul]
  congr 1; ext x
  simp only [CutoffConvolutionKernel, kk, hχ1, LeftMulJacobian, Complex.real_smul, Complex.ofReal_one, one_mul]
  ring

end ArtinGaloisProofs.SmoothKernelIntegral
