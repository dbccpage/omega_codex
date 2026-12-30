import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.Weight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates (rowReplacedIdentity₂ inverseRowEntry e0 NonzeroCoordinateSet isOpen_nonzeroCoordinateSet)

section
variable {n l : ℕ} (L : Fin n) (hL : L.val + 1 = l) (p0 : Fin l) (hp : p0.val + 1 = l)
include hL hp

theorem exists_bump_integral_mul_eq_one (w : (Fin l → ℝ) → ℂ) (hwc : ContinuousOn w (NonzeroCoordinateSet p0)) (hw1 : w (e0 l) = 1) :
    ∃ F : (Fin l → ℝ) → ℂ, Bump l F ∧ ∫ ξ, F ξ * w ξ = 1 := by
  have hwa : ContinuousAt w (e0 l) := hwc.continuousAt ((isOpen_nonzeroCoordinateSet p0).mem_nhds (e0_U L hL p0 hp))
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hwa (1 / 2) (by norm_num)
  obtain ⟨r', hr'd⟩ : ∃ r', r' = min r (1 / 2) := ⟨_, rfl⟩
  have hr'0 : 0 < r' := by rw [hr'd]; exact lt_min hr (by norm_num)
  have hr'1 : r' ≤ r := by rw [hr'd]; exact min_le_left _ _
  have hr'2 : r' ≤ 1 / 2 := by rw [hr'd]; exact min_le_right _ _
  let b : ContDiffBump (e0 l) := ⟨r' / 4, r' / 2, by positivity, by linarith⟩
  have hbo : b.rOut = r' / 2 := rfl
  obtain ⟨B, hBd⟩ : ∃ B : (Fin l → ℝ) → ℂ, B = fun ξ => ((b ξ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hbs : ∀ ξ, b ξ ≠ 0 → dist ξ (e0 l) < r' / 2 := by
    intro ξ h; have : ξ ∈ Function.support b := h; rw [b.support_eq, Metric.mem_ball] at this; exact this
  have hbU : tsupport (fun ξ => B ξ * w ξ) ⊆ NonzeroCoordinateSet p0 := by
    refine (tsupport_mul_subset_left).trans ?_
    rw [hBd]
    refine (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero b).trans ?_
    rw [b.tsupport_eq]
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_eq_norm, hbo] at hξ
    have : ‖ξ - e0 l‖ ≤ 1 / 2 := by linarith
    exact (lt_of_lt_of_le (by norm_num) (GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.box p0 hp ξ this).1).ne'
  have hBwc : Continuous (fun ξ => B ξ * w ξ) := by
    refine ContinuousOn.continuous_of_tsupport_subset ?_ (isOpen_nonzeroCoordinateSet p0) hbU
    rw [hBd]; exact (Complex.continuous_ofReal.comp b.continuous).continuousOn.mul hwc
  have hBws : HasCompactSupport (fun ξ => B ξ * w ξ) := by
    rw [hBd]; exact (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hi1 : Integrable (fun ξ => B ξ * w ξ) := hBwc.integrable_of_hasCompactSupport hBws
  have hbi : Integrable b := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hBi : Integrable B := by rw [hBd]; exact hbi.ofReal
  have hb_pos : 0 < ∫ ξ, b ξ := b.integral_pos
  obtain ⟨I0, hI0d⟩ : ∃ I0, I0 = ∫ ξ, B ξ * w ξ := ⟨_, rfl⟩
  have hI0 : I0 ≠ 0 := by
    have hsub : Integrable (fun ξ => B ξ * w ξ - B ξ) := hi1.sub hBi
    have hsplit : I0 = (∫ ξ, B ξ) + ∫ ξ, (B ξ * w ξ - B ξ) := by
      rw [← integral_add hBi hsub, hI0d]
      congr 1; funext ξ; ring
    have hB : ∫ ξ, B ξ = ((∫ ξ, b ξ : ℝ) : ℂ) := by rw [hBd]; exact integral_ofReal
    have hbnd : ‖∫ ξ, (B ξ * w ξ - B ξ)‖ ≤ ∫ ξ, 1 / 2 * b ξ := by
      refine norm_integral_le_of_norm_le (hbi.const_mul _) (Eventually.of_forall fun ξ => ?_)
      have e : B ξ * w ξ - B ξ = B ξ * (w ξ - 1) := by ring
      rw [e, norm_mul]
      have hbx : ‖B ξ‖ = b ξ := by rw [hBd]; simp [Complex.norm_real, abs_of_nonneg b.nonneg]
      rw [hbx]
      by_cases h0 : b ξ = 0
      · rw [h0]; simp
      · have h1 := hball (lt_of_lt_of_le (hbs ξ h0) (by linarith))
        rw [hw1, dist_eq_norm] at h1
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1.le b.nonneg
    rw [integral_const_mul] at hbnd
    intro h0
    rw [h0, hB] at hsplit
    have h2 : ((∫ ξ, b ξ : ℝ) : ℂ) = -∫ ξ, (B ξ * w ξ - B ξ) := by linear_combination -hsplit
    have h3 : ‖((∫ ξ, b ξ : ℝ) : ℂ)‖ = ∫ ξ, b ξ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
    rw [h2, norm_neg] at h3
    linarith
  refine ⟨fun ξ => I0⁻¹ * B ξ, ⟨?_, fun ξ hξ => ?_⟩, ?_⟩
  · rw [hBd]; exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp b.contDiff)
  · have hB0 : B ξ ≠ 0 := right_ne_zero_of_mul hξ
    have hb1 : ((b ξ : ℝ) : ℂ) ≠ 0 := by rw [hBd] at hB0; exact hB0
    have hb0 : b ξ ≠ 0 := by exact_mod_cast hb1
    have := hbs ξ hb0
    rw [dist_eq_norm] at this
    show ‖ξ - e0 l‖ ≤ 1 / 2
    linarith
  · simp_rw [mul_assoc]
    rw [integral_const_mul, ← hI0d, inv_mul_cancel₀ hI0]

end
end GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
