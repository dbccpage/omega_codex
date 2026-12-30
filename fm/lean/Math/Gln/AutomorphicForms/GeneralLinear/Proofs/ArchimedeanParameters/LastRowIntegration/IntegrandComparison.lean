import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.InnerIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem meas_D : Measurable (D : (Fin n → 𝕜) → GL (Fin n) 𝕜) :=
  gm_meas.comp (show Continuous fun t : Fin n → 𝕜 => (of.symm (diagonal t) : Mx n 𝕜) from Continuous.matrix_diagonal continuous_id).measurable
theorem measurable_weight₂ (hc : Continuous (md : 𝕜 → ℝ)) : Measurable (wn n : (Fin n → 𝕜) → ℝ) := by
  show Measurable fun t : Fin n → 𝕜 => ∏ i : Fin n, md (t i) ^ (2 * (i.val : ℝ) - n)
  exact Finset.measurable_prod _ fun i _ => ((hc.measurable.comp (measurable_pi_apply i)).pow_const _)
theorem meas_up : Measurable (up m.le_succ : GL (Fin m) 𝕜 → GL (Fin (m + 1)) 𝕜) := by
  unfold up
  refine (Continuous.units_map _ ?_).measurable
  show Continuous fun g : Matrix (Fin m) (Fin m) 𝕜 => (1 + inc 𝕜 (m + 1) m * (g - 1) * (inc 𝕜 (m + 1) m)ᵀ : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)
  exact continuous_const.add ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const)
theorem meas_eta : Measurable (eta : (Fin (m + 1) → 𝕜) → GL (Fin (m + 1)) 𝕜) := by
  refine gm_meas.comp (measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_)
  by_cases h : a = Fin.last m
  · simp only [h, if_true]; exact measurable_pi_apply b
  · simp only [h, if_false]; exact measurable_const
theorem measurable_md_det (hc : Continuous (md : 𝕜 → ℝ)) : Measurable fun a : GL (Fin n) 𝕜 => md a.val.det :=
  (hc.comp (GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.cont_det.comp GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.emb.continuous)).measurable

def φ1 (p : GL (Fin n) 𝕜 × (Fin n → 𝕜)) : GL (Fin n) 𝕜 := D p.2 * p.1
def w1 (p : GL (Fin n) 𝕜 × (Fin n → 𝕜)) : ℝ≥0 := (wn n p.2).toNNReal
def φ2 (p : (Fin (m + 1) → 𝕜) × GL (Fin m) 𝕜 × (Fin m → 𝕜)) : GL (Fin (m + 1)) 𝕜 := up m.le_succ (D p.2.2 * p.2.1) * eta p.1
def w2 (p : (Fin (m + 1) → 𝕜) × GL (Fin m) 𝕜 × (Fin m → 𝕜)) : ℝ≥0 :=
  ((md (D p.2.2 * p.2.1).val.det)⁻¹ * wn m p.2.2 * (md (p.1 (Fin.last m)))⁻¹).toNNReal

theorem meas_φ1 : Measurable (φ1 : GL (Fin n) 𝕜 × (Fin n → 𝕜) → _) := (meas_D.comp measurable_snd).mul measurable_fst
theorem meas_w1 (hc : Continuous (md : 𝕜 → ℝ)) : Measurable (w1 : GL (Fin n) 𝕜 × (Fin n → 𝕜) → _) :=
  measurable_real_toNNReal.comp ((measurable_weight₂ hc).comp measurable_snd)
theorem meas_φ2 : Measurable (φ2 : (Fin (m + 1) → 𝕜) × GL (Fin m) 𝕜 × (Fin m → 𝕜) → _) :=
  (meas_up.comp (meas_φ1.comp measurable_snd)).mul (meas_eta.comp measurable_fst)
theorem meas_w2 (hc : Continuous (md : 𝕜 → ℝ)) : Measurable (w2 : (Fin (m + 1) → 𝕜) × GL (Fin m) 𝕜 × (Fin m → 𝕜) → _) :=
  measurable_real_toNNReal.comp (((((measurable_md_det hc).comp (meas_φ1.comp measurable_snd)).inv).mul ((measurable_weight₂ hc).comp (measurable_snd.comp measurable_snd))).mul
    ((hc.measurable.comp ((measurable_pi_apply _).comp measurable_fst)).inv))

variable (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

theorem hAA (hc : Continuous (md : 𝕜 → ℝ)) (ν : Measure (GL (Fin n) 𝕜)) [SFinite ν] (f : GL (Fin n) 𝕜 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f (φ1 p) * w1 p ∂(ν.prod (Measure.pi fun _ => μ)) = AA μ ν f :=
  lintegral_prod _ ((hf.comp meas_φ1).mul (meas_w1 hc).coe_nnreal_ennreal).aemeasurable

theorem hBB (hc : Continuous (md : 𝕜 → ℝ)) (ν : Measure (GL (Fin m) 𝕜)) [SFinite ν] (f : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f (φ2 p) * w2 p ∂((Measure.pi fun _ => μ).prod (ν.prod (Measure.pi fun _ => μ))) = BB μ ν f := by
  have hm : Measurable fun p : (Fin (m + 1) → 𝕜) × GL (Fin m) 𝕜 × (Fin m → 𝕜) => f (φ2 p) * w2 p := (hf.comp meas_φ2).mul (meas_w2 hc).coe_nnreal_ennreal
  rw [lintegral_prod _ hm.aemeasurable, BB]
  refine lintegral_congr fun y => ?_
  exact lintegral_prod _ (hm.comp measurable_prodMk_left).aemeasurable

theorem ae_ne (k : ℕ) : ∀ᵐ t ∂(Measure.pi fun _ : Fin k => μ), ∀ i, t i ≠ 0 :=
  ae_all_iff.2 fun i => Measure.ae_eval_ne (fun _ => μ) i 0

theorem f2_eq (hpos : ∀ x : 𝕜, x ≠ 0 → 0 < md x) (F : GL (Fin (m + 1)) 𝕜 → ℂ) (p : (Fin (m + 1) → 𝕜) × GL (Fin m) 𝕜 × (Fin m → 𝕜)) (h : ∀ i, p.2.2 i ≠ 0) :
    inI (fun a => F (up m.le_succ a * eta p.1) * mp a.val.det (-1)) p.2.1 p.2.2 / md (p.1 (Fin.last m)) = w2 p • F (φ2 p) := by
  have hd : (D p.2.2 * p.2.1).val.det ≠ 0 := GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.det_ne _
  have e : mp (D p.2.2 * p.2.1).val.det (-1) = (((md (D p.2.2 * p.2.1).val.det)⁻¹ : ℝ) : ℂ) := by
    rw [← Real.rpow_neg_one, ← mp_real hpos hd]; push_cast; rfl
  rw [inner_integrand_eq_weight_smul hpos _ _ h, e, w2, φ2, NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ (wn_nonneg _),
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (inv_nonneg.2 (zero_le_modulus _)) (wn_nonneg _)) (inv_nonneg.2 (zero_le_modulus _))), Complex.real_smul, Complex.real_smul]
  push_cast
  ring
end GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
