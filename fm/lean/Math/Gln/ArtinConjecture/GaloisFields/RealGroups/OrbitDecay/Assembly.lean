import Gln.ArtinConjecture.GaloisFields.RealGroups.OrbitDecay.JointIntegrability
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix MeasureTheory Filter Topology Metric
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SmoothKernelIntegral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem main : ArtinGalois.KA.IncreasingWeightHaarBound → ArtinGalois.EllipticWhittakerLocal.OrthogonalPeriodWellDefined → ArtinGalois.EllipticWhittakerLocal.ReproducingTestFunctionExists → ArtinGalois.EllipticWhittakerLocal.HilbertNinetyUnitDet → ArtinGalois.EllipticWhittakerLocal.L2CmpSt →
    ArtinGalois.EllipticWhittakerLocal.OrthogonalPeriodDerivativeDecay := by
  intro hKA3 _ hL2h hH90 hCmp
  intro N l κ v Φ hN hκ hgap hps huf hsm hvec μ hμ hμR hPhi j
  obtain ⟨h, hh, hhc, hht, hrep⟩ := hL2h N l v hN hps huf hsm
  obtain ⟨r, hr, hball⟩ := good_ball (N := N)
  let χ : ContDiffBump (0 : ComplexSquareMatrix₃ N) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχt : tsupport χ ⊆ closedBall (0 : ComplexSquareMatrix₃ N) (r / 2) := χ.tsupport_eq.le
  have hsub : ∀ Y ∈ tsupport χ, (1 + Y).det ≠ 0 ∧ 0 < LeftMulJacobian Y := fun Y hY =>
    hball Y (closedBall_subset_ball (by linarith) (hχt hY))
  have hKc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (CutoffConvolutionKernel χ h) := contDiff_KK hh χ.contDiff hsub
  have hKs : HasCompactSupport (CutoffConvolutionKernel χ h) := hasCompactSupport_KK hhc hχt hsub
  have hb : ∀ m : ℕ, ∃ M, ∀ p, ‖iteratedFDeriv ℝ m (CutoffConvolutionKernel χ h) p‖ ≤ M := fun m =>
    (hKc.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hKs.iteratedFDeriv m)
  obtain ⟨Mj, hMj⟩ := hb j
  have hMj0 : 0 ≤ Mj := (norm_nonneg _).trans (hMj 0)
  obtain ⟨MK, hMK⟩ := hKc.continuous.bounded_above_of_compact_support hKs
  set S := KernelSupportSet₂ h (r / 2) with hSdef
  have hS : IsCompact S := isCompact_SS hhc _
  have hSu : ∀ x ∈ S, IsUnit (Matrix.of x).det := by
    rintro x ⟨⟨Y', z⟩, ⟨hY', hz⟩, rfl⟩
    show IsUnit ((1 + Y') * z).det
    rw [Matrix.det_mul]
    exact (isUnit_iff_ne_zero.2 (hball Y' (closedBall_subset_ball (by linarith) hY')).1).mul (hht hz)
  obtain ⟨c, hc, hcmp⟩ := hCmp N S hS (fun x hx => hSu x hx)
  obtain ⟨C3, hC3⟩ := hKA3 N l κ hN hκ hgap μ hμ hμR
  have hSfin : volume S < ⊤ := hS.measure_lt_top
  refine ⟨Mj * ((volume S).toReal * (max C3 0 * c ^ (-(κ : ℝ)))), fun s hs => ?_⟩
  obtain ⟨g, hgu, -, hgs⟩ := hH90 N s hs
  have hsp : 0 < ArtinGalois.KA.entrywiseNorm s := mnorm_pos hN s hs
  set B : ℝ := max C3 0 * (c * ArtinGalois.KA.entrywiseNorm s) ^ (-(κ : ℝ)) with hB
  have hB0 : 0 ≤ B := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (mul_pos hc hsp).le _)
  have hF0 := F0_int hsm.continuousOn hS hSu g hgu μ
  set f : ComplexMatrixCoords N → ℂ := fun x => ∫ o, S.indicator (fun x => v (orthogonalToComplex o * g * Matrix.of x)) x ∂μ with hfdef
  have hf : Integrable f volume := hF0.integral_prod_right
  have hfb : ∀ x, ‖f x‖ ≤ S.indicator (fun _ => B) x := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      simp only [hfdef, Set.indicator_of_mem hx]
      exact f_bound hN hps hvec hc (fun G hG => hC3 G hG) s g hgu hgs hsp (Matrix.of x) (hSu x hx)
        (hcmp (Matrix.of x) hx s)
    · simp [hfdef, Set.indicator_of_notMem hx]
  have hint : ∫ x, ‖f x‖ ≤ (volume S).toReal * B := by
    have hi : Integrable (S.indicator fun _ : ComplexMatrixCoords N => B) volume :=
      (integrableOn_const hSfin.ne).integrable_indicator hS.isClosed.measurableSet
    refine (integral_mono hf.norm hi hfb).trans_eq ?_
    rw [integral_indicator_const _ hS.isClosed.measurableSet, smul_eq_mul, Measure.real]
  have heq : (fun Y : ComplexSquareMatrix₃ N => Φ ((1 + Y)⁻¹ * s * (1 + Y).map conj)) =ᶠ[𝓝 0]
      fun Y => ∫ x, CutoffConvolutionKernel χ h (Y, x) * f x := by
    filter_upwards [ball_mem_nhds (0 : ComplexSquareMatrix₃ N) (by positivity : (0 : ℝ) < r / 4)] with Y hY
    have hχ1 : χ Y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hY)
    have h1 : (1 + Y).det ≠ 0 := (hball Y (ball_subset_ball (by linarith) hY)).1
    have hK0 : ∀ x ∉ S, CutoffConvolutionKernel χ h (Y, x) = 0 := fun x hx => KK_eq_zero_of_not_mem hχt hsub (Y, x) (Or.inr hx)
    have hgY : IsUnit (g * (1 + Y)).det := by
      rw [Matrix.det_mul]; exact hgu.mul (isUnit_iff_ne_zero.2 h1)
    have e1 : (1 + Y)⁻¹ * s * (1 + Y).map conj = (g * (1 + Y))⁻¹ * (g * (1 + Y)).map conj := by
      rw [Matrix.mul_inv_rev, Matrix.map_mul, ← hgs]
      simp only [Matrix.mul_assoc]
    rw [e1, hPhi _ hgY, integral_congr_ae (ae_of_all _ fun o => pt_eq hrep Y hχ1 h1 hK0 g hgu o)]
    have hKm : AEStronglyMeasurable (fun q : Matrix.orthogonalGroup (Fin N) ℝ × ComplexMatrixCoords N => CutoffConvolutionKernel χ h (Y, q.2))
        (μ.prod volume) :=
      (hKc.continuous.comp (continuous_const.prodMk continuous_snd)).aestronglyMeasurable
    have hprod := hF0.bdd_mul hKm (ae_of_all _ fun q => hMK (Y, q.2))
    rw [integral_integral_swap hprod]
    congr 1; ext x
    exact integral_const_mul _ _
  calc ‖iteratedFDeriv ℝ j (fun Y : ComplexSquareMatrix₃ N => Φ ((1 + Y)⁻¹ * s * (1 + Y).map conj)) 0‖
      = ‖iteratedFDeriv ℝ j (fun Y => ∫ x, CutoffConvolutionKernel χ h (Y, x) * f x) 0‖ := by
        rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    _ ≤ Mj * ∫ x, ‖f x‖ := deriv_bound hKc hb hf j Mj hMj 0
    _ ≤ Mj * ((volume S).toReal * B) := mul_le_mul_of_nonneg_left hint hMj0
    _ = Mj * ((volume S).toReal * (max C3 0 * c ^ (-(κ : ℝ)))) * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)) := by
        rw [hB, Real.mul_rpow hc.le hsp.le]; ring

end ArtinGaloisProofs.SmoothKernelIntegral
