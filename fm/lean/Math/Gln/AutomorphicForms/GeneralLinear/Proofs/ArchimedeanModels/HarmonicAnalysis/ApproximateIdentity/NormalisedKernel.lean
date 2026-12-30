import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ClassPreservation.EmbeddingContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelFubini

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanApproximationIteration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (cw lam IGc_iff_integrable_cw vl isOpenEmbedding_vl₂ measurableEmbedding_vl)

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

def IsNormalisedKernel (μ : Measure 𝕜) (F : GL (Fin n) 𝕜 → ℂ) : Prop :=
  Integrable (cw F) (lam μ) ∧ ∫ h, ‖cw F h‖ ∂lam μ = 1 ∧ ∫ h, cw F h ∂lam μ = 1

theorem modulus_det_ne_zero (h : GL (Fin n) 𝕜) : md (of (vl h)).det ≠ 0 := by
  have hd : (of (vl h)).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero
  unfold md
  exact pow_ne_zero _ (norm_ne_zero_iff.2 hd)

theorem modulus_nonneg₃ (x : 𝕜) : 0 ≤ md x := by unfold md; positivity

theorem norm_ex (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (β0 : Mx n 𝕜 → ℝ) (hβ : IsSymmetricBumpKernel β0) :
    ∃ β : Mx n 𝕜 → ℝ, IsSymmetricBumpKernel β ∧ (∀ x, β x ≠ 0 → β0 x ≠ 0) ∧ IsNormalisedKernel μ fun x : GL (Fin n) 𝕜 => (β x.val : ℂ) := by
  have s1 : SigmaFinite μ := inferInstance
  have j1 : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  have : (muM μ n n).IsAddHaarMeasure := by unfold muM; infer_instance
  set r : GL (Fin n) 𝕜 → ℝ := fun h => β0 (vl h) / md (of (vl h)).det ^ n with hr
  have hcw0 : cw (fun x : GL (Fin n) 𝕜 => (β0 x.val : ℂ)) = fun h => (r h : ℂ) := by
    funext h; simp only [cw, hr]; push_cast; rfl
  have hI0 : Integrable (cw fun x : GL (Fin n) 𝕜 => (β0 x.val : ℂ)) (lam μ) := by
    refine (IGc_iff_integrable_cw μ _).1 ?_
    have := GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.integrableGL_compactSupport_mul μ (fun x => (β0 x : ℂ)) hβ.1 (fun _ => 1) continuous_const
    simpa using this
  have hIr : Integrable r (lam μ) := by
    rw [hcw0] at hI0
    exact hI0.re.congr (Eventually.of_forall fun h => by simp)
  have r0 : ∀ h, 0 ≤ r h := fun h => div_nonneg (hβ.2.2.1 _) (pow_nonneg (modulus_nonneg₃ _) _)
  set c0 : ℝ := ∫ h, r h ∂lam μ with hc0
  have hpos : 0 < c0 := by
    refine (integral_pos_iff_support_of_nonneg r0 hIr).2 ?_
    have hc : Continuous fun h : GL (Fin n) 𝕜 => β0 (vl h) := hβ.2.1.continuous.comp isOpenEmbedding_vl₂.continuous
    have hV : IsOpen {h : GL (Fin n) 𝕜 | 0 < β0 (vl h)} := isOpen_lt continuous_const hc
    have h1 : (1 : GL (Fin n) 𝕜) ∈ {h : GL (Fin n) 𝕜 | 0 < β0 (vl h)} := hβ.2.2.2.1
    have hs : {h : GL (Fin n) 𝕜 | 0 < β0 (vl h)} ⊆ Function.support r := by
      intro h hh
      exact div_ne_zero (ne_of_gt hh) (pow_ne_zero _ (modulus_det_ne_zero h))
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    unfold GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam
    rw [measurableEmbedding_vl.comap_apply]
    exact (isOpenEmbedding_vl₂.isOpenMap _ hV).measure_pos _ ⟨_, Set.mem_image_of_mem _ h1⟩
  have hcp : 0 < c0⁻¹ := inv_pos.2 hpos
  refine ⟨fun x => c0⁻¹ * β0 x, ⟨⟨?_, ?_, ?_⟩, contDiff_const.mul hβ.2.1, fun x => mul_nonneg hcp.le (hβ.2.2.1 x),
    mul_pos hcp hβ.2.2.2.1, fun x => congrArg (c0⁻¹ * ·) (hβ.2.2.2.2 x)⟩, fun x hx h0 => hx (by show c0⁻¹ * β0 x = 0; rw [h0, mul_zero]), ?_⟩
  · simp only [ofReal_mul]; exact continuous_const.mul hβ.1.1
  · simp only [ofReal_mul]; exact hβ.1.2.1.mul_left
  · simp only [ofReal_mul]; exact (tsupport_mul_subset_right).trans hβ.1.2.2
  · have hcw : cw (fun x : GL (Fin n) 𝕜 => ((c0⁻¹ * β0 x.val : ℝ) : ℂ)) = fun h => ((c0⁻¹ * r h : ℝ) : ℂ) := by
      funext h; simp only [cw, hr]; push_cast
      rw [mul_div_assoc]; rfl
    have e1 : ∫ h, c0⁻¹ * r h ∂lam μ = 1 := by
      rw [integral_const_mul, ← hc0, inv_mul_cancel₀ hpos.ne']
    unfold IsNormalisedKernel
    rw [hcw]
    refine ⟨(hIr.const_mul _).ofReal, ?_, ?_⟩
    · rw [← e1]
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      simp only [Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (mul_nonneg hcp.le (r0 h))
    · show ∫ h, ((c0⁻¹ * r h : ℝ) : ℂ) ∂GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam μ = 1
      rw [integral_complex_ofReal, e1, ofReal_one]

end GeneralLinearForms.Proofs₂.ArchimedeanApproximationIteration
