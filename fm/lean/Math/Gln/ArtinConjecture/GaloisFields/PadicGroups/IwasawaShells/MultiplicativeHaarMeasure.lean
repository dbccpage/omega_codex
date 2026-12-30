import Gln.ArtinConjecture.GaloisFields.PadicGroups.IwasawaShells.AnnulusIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegrals
variable {x : LF}

local instance bKF : BorelSpace x.K := ⟨rfl⟩

theorem haar_units_univ_ne_zero_ne_top (D : Ms x) : D.dk 1 Set.univ ≠ 0 ∧ D.dk 1 Set.univ ≠ ⊤ := by
  have := D.haarK 1
  have : CompactSpace (RamanujanSelberg.KO x.v 1) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ 1)
  exact ⟨(Measure.measure_univ_pos.2 (NeZero.ne _)).ne', (isCompact_univ.measure_lt_top).ne⟩

theorem lintegral_mul_inv_norm_eq_tsum_shells (D : Ms x) (g : x.K → ℝ≥0∞) : ∫⁻ θ, g θ * ‖θ‖ₑ⁻¹ ∂D.dx =
    ENNReal.ofReal (vU D / (D.dk 1 Set.univ).toReal) * ∑' a : ℤ, ∫⁻ k, g ((D.ϖ ^ a).val * k.1.val 0 0) ∂D.dk 1 := by
  have hk : ∀ a : ℤ, ∫⁻ k, g ((D.ϖ ^ a).val * k.1.val 0 0) ∂D.dk 1 =
      ENNReal.ofReal ((D.dk 1 Set.univ).toReal / vU D) * ∫⁻ y in UnitNormCircle x, g ((D.ϖ ^ a).val * y) ∂D.dx := fun a =>
    lintegral_unit_entry D (fun y => g ((D.ϖ ^ a).val * y))
  simp only [hk]
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ vU D / (D.dk 1 Set.univ).toReal from
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  have h1 : vU D / (D.dk 1 Set.univ).toReal * ((D.dk 1 Set.univ).toReal / vU D) = 1 := by
    have a1 : vU D ≠ 0 := ENNReal.toReal_ne_zero.2 (measure_unitNormCircle_ne_zero_ne_top D)
    have a2 : (D.dk 1 Set.univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 (haar_units_univ_ne_zero_ne_top D)
    field_simp
  rw [h1, ENNReal.ofReal_one, one_mul]
  simp only [← lintegral_shell_eq_lintegral_unitNormCircle]
  rw [← lintegral_iUnion (Sh_meas D) (Sh_disj D), setLIntegral_congr (ae_eq_univ.2 (Sh_null D)), setLIntegral_univ]

theorem hasSum_shell_integrals_mul_inv_norm (D : Ms x) (g : x.K → ℂ) (hg : Integrable (fun θ => g θ * (‖θ‖⁻¹ : ℝ)) D.dx) :
    HasSum (fun a : ℤ => ∫ k, g ((D.ϖ ^ a).val * k.1.val 0 0) ∂D.dk 1)
      ((((D.dk 1 Set.univ).toReal / vU D : ℝ) : ℂ) * ∫ θ, g θ * (‖θ‖⁻¹ : ℝ) ∂D.dx) := by
  have hk : ∀ a : ℤ, ∫ k, g ((D.ϖ ^ a).val * k.1.val 0 0) ∂D.dk 1 =
      (((D.dk 1 Set.univ).toReal / vU D : ℝ) : ℂ) * ∫ θ in UniformizerPowerShell D a, g θ * ((‖θ‖⁻¹ : ℝ) : ℂ) ∂D.dx := fun a => by
    rw [integral_shell_eq_integral_unitNormCircle]
    exact integral_unit_entry D (fun y => g ((D.ϖ ^ a).val * y))
  simp only [hk]
  refine HasSum.mul_left _ ?_
  have hs := hasSum_integral_iUnion (Sh_meas D) (Sh_disj D) hg.integrableOn
  rwa [setIntegral_congr_set (ae_eq_univ.2 (Sh_null D)), setIntegral_univ] at hs

end ArtinGaloisProofs.ShellIntegrals
