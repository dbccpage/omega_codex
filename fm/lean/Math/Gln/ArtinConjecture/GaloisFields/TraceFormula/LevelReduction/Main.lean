import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.LeftIntegrability
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000
open MeasureTheory Matrix Filter
open scoped ENNReal ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

set_option maxHeartbeats 800000 in
theorem main {G : Glob F k} (hI : SplitOrbitalIntegrable (F := F) (k := k)) (Q : QS G) (n r j : ℕ) (H : IsLevelReductionRange n r j) (hr0 : 0 < r)
    (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hΦ : Q.Test ω Φ)
    (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (h1 : IsLocallyConstant η) (h2 : HasCompactSupport η)
    (g₁ g₂ : Q.x.G r) (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K) :
    (∫ q, η q.2 * (Φ ((lowerUnipotentRow n r j q.2.1)⁻¹ *
        ((Q.factoredUnipotentSection n r (j - 1) q.1.1 q.1.2.1 q.1.2.2.1.1 q.1.2.2.1.2 *
          upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j - 1 + r - n + 1) r (Q.uT U) * g₁.val))⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) *
          (Q.factoredUnipotentSection n r (j - 1) 0 0 q.1.2.2.2.1 q.1.2.2.2.2 * upperLeftBlockEmbed n g₂.val)) * lowerUnipotentRow n r j q.2.2) *
        (conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) q.1.1 q.1.2.1 q.1.2.2.1.1 q.1.2.2.1.2)) *
          Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) 0 0 q.1.2.2.2.1 q.1.2.2.2.2)))
      ∂((Q.FactoredOrbitalMeasure n r (j - 1)).prod (mu2 Q r))) =
      ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) *
        ((‖(2 : Q.x.K) * Q.dv‖ ^ (((0 : ℤ) : ℝ) + (r + n - j : ℕ) / 2) : ℝ) : ℂ) *
      ∫ q, MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByZeroColumn Q h U) q *
        SL Q n r j η g₁.val g₂.val U (lastRow Q q.1) (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) ∂MixedParameterMeasure Q n r j := by
  have H' := H
  obtain ⟨h2r, hrj, hjn, hl⟩ := H'
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar' Q
  have : SFinite (MixedParameterMeasure Q n r j) := by unfold MixedParameterMeasure; infer_instance
  have hJ := joint_L hI Q n r j H hr0 ω Φ hΦ η h1 h2 g₁ g₂ U
  have hmeas : Measurable (LeftSidePushforwardPoint Q H ∘ Sig Q H (a1G Q U g₁) g₂ ∘ SR Q H) :=
    (measurePreserving_to_factoredOrbitalMeasure_pred Q H).measurable.comp ((meas_Sig Q H (a1G Q U g₁) g₂).comp (measurePreserving_to_splitQuotientMeasure_prod Q H).measurable)
  have hmap := map_Psi Q H (a1G Q U g₁) g₂
  have hd : 0 < ‖(2 : Q.x.K) * Q.dv‖ := norm_pos_iff.2 (two_mul_delta_ne_zero_split Q)
  have hg1 : 0 < ‖g₁.val.det‖ := norm_pos_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero g₁)
  have hg2 : 0 < ‖g₂.val.det‖ := norm_pos_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero g₂)
  have hCr : ((ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ r *
        ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ (n - j)) *
        (ENNReal.ofReal ‖(a1G Q U g₁).val.det‖⁻¹ * ENNReal.ofReal ‖(-g₂).val.det‖⁻¹)).toReal =
      (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ r * (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ (n - j) *
        (‖g₁.val.det‖⁻¹ * ‖g₂.val.det‖⁻¹) := by
    rw [det_unitriangular_translate_eq_det, neg_det_norm]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  have hCtop : ((ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ r *
        ENNReal.ofReal (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ (n - j)) *
        (ENNReal.ofReal ‖(a1G Q U g₁).val.det‖⁻¹ * ENNReal.ofReal ‖(-g₂).val.det‖⁻¹)) ≠ ∞ := by
    simp only [ne_eq, ENNReal.mul_eq_top, ENNReal.pow_eq_top_iff, ENNReal.ofReal_ne_top, false_and, and_false, or_self,
      not_false_eq_true]
  have hJ' := hJ.smul_measure hCtop
  rw [← hmap] at hJ'
  have key := integral_map hmeas.aemeasurable hJ'.aestronglyMeasurable
  rw [hmap, integral_smul_measure, hCr] at key
  have hint := (integrable_map_measure hJ'.aestronglyMeasurable hmeas.aemeasurable).1 hJ'
  have hC0 : (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ r * (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ (n - j) *
      (‖g₁.val.det‖⁻¹ * ‖g₂.val.det‖⁻¹) ≠ 0 := by positivity
  refine ((eq_inv_smul_iff₀ hC0).2 key).trans ?_
  refine (congrArg (fun z : ℂ => ((‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ r *
    (‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))) ^ (n - j) * (‖g₁.val.det‖⁻¹ * ‖g₂.val.det‖⁻¹))⁻¹ • z)
    (integral_prod _ hint)).trans ?_
  have hpt : ∀ q₁ : MixedParameterSpace Q n r j, (∫ y, (fun q => η q.2 * (Φ ((lowerUnipotentRow n r j q.2.1)⁻¹ *
        ((Q.factoredUnipotentSection n r (j - 1) q.1.1 q.1.2.1 q.1.2.2.1.1 q.1.2.2.1.2 *
          upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j - 1 + r - n + 1) r (Q.uT U) * g₁.val))⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) *
          (Q.factoredUnipotentSection n r (j - 1) 0 0 q.1.2.2.2.1 q.1.2.2.2.2 * upperLeftBlockEmbed n g₂.val)) * lowerUnipotentRow n r j q.2.2) *
        (conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) q.1.1 q.1.2.1 q.1.2.2.1.1 q.1.2.2.1.2)) *
          Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) 0 0 q.1.2.2.2.1 q.1.2.2.2.2))))
          ((LeftSidePushforwardPoint Q H ∘ Sig Q H (a1G Q U g₁) g₂ ∘ SR Q H) (q₁, y)) ∂(muExt Q n r j)) =
      MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByZeroColumn Q h U) q₁ *
        SL Q n r j η g₁.val g₂.val U (lastRow Q q₁.1) (firstColumn Q q₁.2.2.1.2) (firstColumn Q q₁.2.2.2.2) := by
    intro q₁
    rw [SL, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact point Q H h U g₁ g₂ Φ η q₁ y
  simp only [Function.comp_apply] at hpt
  simp only [Function.comp_apply, hpt]
  rw [Complex.real_smul, const_real _ _ _ hd hg1 hg2, show r + n - j = r + (n - j) by omega]
  push_cast
  ring

end ArtinGaloisProofs.StepLeftSideReduction

theorem ArtinGalois.EllipticWhittakerLocal.stepLeftSideProductFormAllFields_holds : ArtinGalois.EllipticWhittakerLocal.StepLeftSideProductFormAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.StepLeftSideProductFormAllFields ArtinGalois.EllipticWhittakerLocal.StepLeftSideProductForm
  intro F k _ _ _ _ _ hI _ G Q n r j h2r hr0 hrj hjn hl _
  exact ⟨0, fun ω Φ hΦ η h1 h2 g₁ g₂ h U =>
    ArtinGaloisProofs.StepLeftSideReduction.main hI Q n r j ⟨h2r, hrj, hjn, hl⟩ hr0 ω Φ hΦ η h1 h2 g₁ g₂ h U⟩
