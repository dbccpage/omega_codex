import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.MatrixFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.InvertibleMatrixContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowReductionThirdIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.RowReductionRightSide

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

theorem isUnit_Vm (r : 𝕜) : IsUnit (of (ElementaryUnipotentFactor r : Mx (l + 2) 𝕜)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_elementaryUnipotentFactor]; exact isUnit_one

theorem transvectionUnit_zero_one_val (r : 𝕜) : (tv 0 1 r : GL (Fin (l + 2)) 𝕜).val = Matrix.transvection 0 1 r := by
  rw [transvection_eq_gm_elementaryUnipotentFactor, GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth.gm_val' _ (isUnit_Vm r), Vm_eq_transvection]

theorem continuous_transvectionUnit_zero_one : Continuous fun r : 𝕜 => (tv 0 1 r : GL (Fin (l + 2)) 𝕜) := by
  have cV : Continuous (ElementaryUnipotentFactor : 𝕜 → Mx (l + 2) 𝕜) := by
    refine continuous_pi fun i => continuous_pi fun k => ?_
    unfold ElementaryUnipotentFactor
    by_cases h : i = k
    · simp only [if_pos h]; exact continuous_const
    · by_cases h' : i.val = 0 ∧ k.val = 1
      · simp only [if_neg h, if_pos h']; exact continuous_id
      · simp only [if_neg h, if_neg h']; exact continuous_const
  exact continuousOn_univ.1 (GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth.gm_cont (ElementaryUnipotentFactor : 𝕜 → Mx (l + 2) 𝕜) cV Set.univ fun p _ => isUnit_Vm p)

theorem transvectionUnit_zero_one_zero : (tv 0 1 (0 : 𝕜) : GL (Fin (l + 2)) 𝕜) = 1 := by
  apply Units.ext; rw [transvectionUnit_zero_one_val, Matrix.transvection_zero]; rfl

theorem transvectionUnit_zero_one_inv (r : 𝕜) : (tv 0 1 r : GL (Fin (l + 2)) 𝕜)⁻¹ = tv 0 1 (-r) := by
  rw [inv_eq_iff_mul_eq_one]
  apply Units.ext
  rw [Units.val_mul, transvectionUnit_zero_one_val, transvectionUnit_zero_one_val, Matrix.transvection_mul_transvection_same _ _ (by simp [Fin.ext_iff]), add_neg_cancel, Matrix.transvection_zero]; rfl

theorem tr_ent (r : 𝕜) (a b : Fin (l + 2)) : ‖(Matrix.transvection (0 : Fin (l + 2)) 1 r) a b‖ ≤ 1 + ‖r‖ := by
  rw [← Vm_eq_transvection]
  show ‖ElementaryUnipotentFactor r a b‖ ≤ _
  unfold ElementaryUnipotentFactor
  split_ifs
  · simp
  · linarith [norm_nonneg r]
  · simp; positivity

theorem bn_one_add_norm_tv (r : 𝕜) : HasEntriesBoundedBy (1 + ‖r‖) (tv 0 1 r : GL (Fin (l + 2)) 𝕜) := by
  intro a b
  constructor
  · rw [transvectionUnit_zero_one_val]; exact tr_ent r a b
  · have : (tv 0 1 r : GL (Fin (l + 2)) 𝕜).inv = (tv 0 1 r : GL (Fin (l + 2)) 𝕜)⁻¹.val := rfl
    rw [this, transvectionUnit_zero_one_inv, transvectionUnit_zero_one_val]
    have := tr_ent (l := l) (-r) a b
    rwa [norm_neg] at this

theorem gaussian_zero_eq_exp₂ (x : 𝕜) : gau 0 x = (Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2) : ℝ) := by
  have : wt 𝕜 0 = 0 := by unfold wt; split_ifs <;> simp
  unfold gau; rw [this, pow_zero, one_mul]

theorem gaussian_zero_neg (x : 𝕜) : gau 0 (-x) = gau 0 x := by rw [gaussian_zero_eq_exp₂, gaussian_zero_eq_exp₂, norm_neg]
theorem norm_gaussian_zero_le_one (x : 𝕜) : ‖gau 0 x‖ ≤ 1 := by
  rw [gaussian_zero_eq_exp₂, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have : 0 ≤ Real.pi * dd 𝕜 * ‖x‖ ^ 2 := by positivity
  linarith
theorem continuous_gaussian_zero : Continuous (gau 0 : 𝕜 → ℂ) := by
  have : (gau 0 : 𝕜 → ℂ) = fun x => ((Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2) : ℝ) : ℂ) := funext gaussian_zero_eq_exp₂
  rw [this]
  exact continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
theorem gaussian_zero_zero : gau 0 (0 : 𝕜) = 1 := by rw [gaussian_zero_eq_exp₂]; simp

theorem sca (hgsw : GaussianIsSchwartz) (ε : ℝ) (hε : ε ≠ 0) : ∃ α : 𝓢(𝕜, ℂ), ∀ t, α t = gau 0 ((ε : 𝕜) * t) := by
  obtain ⟨Φ, hΦ⟩ := hgsw 𝕜 0
  let e : 𝕜 ≃L[ℝ] 𝕜 := (LinearEquiv.smulOfNeZero ℝ 𝕜 ε hε).toContinuousLinearEquiv
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e Φ, fun t => ?_⟩
  have : (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e Φ) t = Φ (ε • t) := rfl
  rw [this, hΦ, RCLike.real_smul_eq_coe_mul]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem integral_prod_pi_fin_zero (μ : Measure 𝕜) [SFinite μ] (F : 𝕜 × (Fin 0 → 𝕜) → ℂ) :
    ∫ p, F p ∂μ.prod (Measure.pi fun _ : Fin 0 => μ) = ∫ t, F (t, 0) ∂μ ∧ (Integrable F (μ.prod (Measure.pi fun _ : Fin 0 => μ)) → Integrable (fun t => F (t, 0)) μ) := by
  have e : (Measure.pi fun _ : Fin 0 => μ) = Measure.dirac (0 : Fin 0 → 𝕜) := by
    rw [Measure.pi_of_empty]; congr 1; exact Subsingleton.elim _ _
  rw [e, Measure.prod_dirac]
  have me : MeasurableEmbedding fun t : 𝕜 => (t, (0 : Fin 0 → 𝕜)) := by
    let E : 𝕜 ≃ᵐ 𝕜 × (Fin 0 → 𝕜) := ⟨⟨fun t => (t, 0), Prod.fst, fun _ => rfl, fun p => Prod.ext rfl (Subsingleton.elim _ _)⟩, measurable_id.prodMk measurable_const, measurable_fst⟩
    exact E.measurableEmbedding
  exact ⟨me.integral_map F, fun h => (me.integrable_map_iff).1 h⟩

end GeneralLinearForms.Proofs₂.RowReductionThirdIdentity
