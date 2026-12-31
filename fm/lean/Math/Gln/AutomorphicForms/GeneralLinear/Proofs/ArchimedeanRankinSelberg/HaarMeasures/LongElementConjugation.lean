import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.LowerTriangularJacobian
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.IwasawaMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.InnerIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LowerTriangularIntegration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure (UpperEntryIndex TriangularCoordinateMap Ph_val_apply UnipotentMatrixOfEntries NM_apply_of_lt NM_apply_eq_zero_of_gt NM_apply_diag)

variable {r : ℕ} {𝕜 : Type} [RCLike 𝕜]

theorem longElement_conj_val (P : GL (Fin r) 𝕜) (a c : Fin r) : (wl r * P * (wl r)⁻¹).val a c = P.val (Fin.rev a) (Fin.rev c) := by
  show ((1 : Matrix (Fin r) (Fin r) 𝕜).submatrix Fin.revPerm (Equiv.refl (Fin r)) * P.val * (1 : Matrix (Fin r) (Fin r) 𝕜).submatrix (Equiv.refl (Fin r)) Fin.revPerm : Matrix (Fin r) (Fin r) 𝕜) a c = _
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem lw_triangularCoordinateJoin_eq_conj [MeasurableSpace 𝕜] (u : UpperEntryIndex r → 𝕜) {t : Fin r → 𝕜} (ht : ∀ i, t i ≠ 0) :
    ArchimedeanWhittakerIntegrals.lw (TriangularCoordinateJoin ((fun p => t p.1.2 * u p), t)) = wl r * TriangularCoordinateMap u t * (wl r)⁻¹ := by
  unfold ArchimedeanWhittakerIntegrals.lw
  refine LastRowIntegrationFormula.gm_eq _ ?_
  ext a c
  rw [longElement_conj_val, Ph_val_apply u ht]
  show tri _ c a = _
  rcases lt_trichotomy c a with h | h | h
  · rw [NM_apply_of_lt u (Fin.rev_lt_rev.2 h)]
    simp only [tri, of_apply, dif_pos h.le]
    rw [Ps_lt _ h]; exact mul_comm _ _
  · subst h
    rw [NM_apply_diag, one_mul]
    simp only [tri, of_apply, dif_pos le_rfl]
    exact triangularCoordinateJoin_diag _ c
  · rw [NM_apply_eq_zero_of_gt u (Fin.rev_lt_rev.2 h), zero_mul]
    simp only [tri, of_apply, dif_neg (not_le.2 h)]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem measurable_lw : Measurable (ArchimedeanWhittakerIntegrals.lw : (Tri r → 𝕜) → GL (Fin r) 𝕜) := by
  unfold ArchimedeanWhittakerIntegrals.lw
  refine LastRowIntegrationFormula.gm_meas.comp (measurable_pi_lambda fun a => measurable_pi_lambda fun c => ?_)
  by_cases h : c ≤ a
  · simp only [tri, of_apply, dif_pos h]; exact measurable_pi_apply _
  · simp only [tri, of_apply, dif_neg h]; exact measurable_const

def rho (b : Tri r → 𝕜) : ℝ≥0∞ := ENNReal.ofReal (∏ a : Fin r, md (b (dgT a)) ^ (-(a.val : ℝ) - 1))

theorem rho_meas : Measurable (rho : (Tri r → 𝕜) → ℝ≥0∞) :=
  ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun a _ => ((BorelSubgroupHaarMeasure.continuous_modulus_rclike.measurable.comp (measurable_pi_apply _)).pow_const _))

theorem core (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (hsc : ∀ a : 𝕜, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ)
    {F : GL (Fin r) 𝕜 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ b, F (ArchimedeanWhittakerIntegrals.lw b) * rho b ∂(Measure.pi fun _ : Tri r => μ) = ∫⁻ x, F (wl r * x * (wl r)⁻¹) ∂mB μ r := by
  have hG : Measurable fun b : Tri r → 𝕜 => F (ArchimedeanWhittakerIntegrals.lw b) * rho b := (hF.comp measurable_lw).mul rho_meas
  have hF' : Measurable fun x : GL (Fin r) 𝕜 => F (wl r * x * (wl r)⁻¹) := hF.comp ((measurable_const_mul _).mul_const _)
  rw [← (Ps_mp μ).lintegral_comp hG, lintegral_prod_symm (fun a : (UpperEntryIndex r → 𝕜) × (Fin r → 𝕜) => F (ArchimedeanWhittakerIntegrals.lw (TriangularCoordinateJoin a)) * rho (TriangularCoordinateJoin a)) (hG.comp (Ps_mp μ).measurable).aemeasurable, BorelSubgroupHaarMeasure.formula μ hF']
  refine lintegral_congr_ae ((BorelSubgroupHaarMeasure.ae_ne μ).mono fun t ht => ?_)
  have hm : Measurable fun v : UpperEntryIndex r → 𝕜 => F (ArchimedeanWhittakerIntegrals.lw (TriangularCoordinateJoin (v, t))) := hF.comp (measurable_lw.comp ((Ps_mp μ).measurable.comp measurable_prodMk_right))
  have e1 : ∀ v : UpperEntryIndex r → 𝕜, rho (TriangularCoordinateJoin (v, t)) = ENNReal.ofReal (∏ a : Fin r, md (t (Fin.rev a)) ^ (-(a.val : ℝ) - 1)) := fun v => by
    simp only [rho, triangularCoordinateJoin_diag]
  simp only [e1, ← lw_triangularCoordinateJoin_eq_conj _ ht]
  rw [lintegral_mul_const _ hm, BorelSubgroupHaarMeasure.lintegral_pi_scale μ hsc (fun p : UpperEntryIndex r => t p.1.2) (fun p => ht _) hm, BorelSubgroupHaarMeasure.W, BorelSubgroupHaarMeasure.wr,
    ← prod_rpow_mul_prod_inv_eq_prod_rev (fun i => md (t i)) (fun i => BorelSubgroupHaarMeasure.md_pos (ht i)),
    ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (BorelSubgroupHaarMeasure.modulus_nonneg₅ _) _)]
  ring

end GeneralLinearForms.Proofs₂.LowerTriangularIntegration
