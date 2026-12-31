import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.MatrixFubini

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem zero_le_modulus (x : 𝕜) : 0 ≤ md x := by unfold md; positivity

def Q (y : Fin (m + 1) → 𝕜) (Z : Fin m → Fin (m + 1) → 𝕜) : Mx (m + 1) 𝕜 := AppendLastRow y (of.symm (of Z * of (lastRowMatrix₃ y)))

theorem Q_eq (y : Fin (m + 1) → 𝕜) (Z : Fin m → Fin (m + 1) → 𝕜) : of (Q y Z) = of (AppendLastRow el Z) * of (lastRowMatrix₃ y) := by
  rw [Rw_mul, Q]
  congr 2
  funext b; simp [lastRowMatrix₃]

theorem det_Q (y : Fin (m + 1) → 𝕜) (x : Mx m 𝕜) (b : Fin m → 𝕜) : (of (Q y (AppendLastColumn₂ x b))).det = (of x).det * y (Fin.last m) := by
  rw [Q_eq, Matrix.det_mul, det_E, det_eta]

theorem wt (hmul : ∀ x y : 𝕜, md (x * y) = md x * md y) (A B : 𝕜) (hB : md B ≠ 0) (h : ℝ≥0∞) (m : ℕ) :
    ENNReal.ofReal (md B ^ m) * (h * ENNReal.ofReal ((md (A * B))⁻¹ ^ (m + 1))) = h * ENNReal.ofReal ((md B)⁻¹ * (md A)⁻¹ ^ (m + 1)) := by
  have := zero_le_modulus B
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [hmul, mul_inv, mul_pow, pow_succ (md B)⁻¹ m]
  have h1 : md B ^ m * (md B)⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hB, one_pow]
  linear_combination ((md A)⁻¹ ^ (m + 1) * (md B)⁻¹) * h1

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem measurable_appendLastColumn : Measurable (fun p : Mx m 𝕜 × (Fin m → 𝕜) => AppendLastColumn₂ p.1 p.2) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp only [Zx_last]; exact (measurable_pi_apply i).comp measurable_snd
  · simp only [Zx_castSucc]; exact (measurable_pi_apply j').comp ((measurable_pi_apply i).comp measurable_fst)

theorem meas_Rw (y : Fin (m + 1) → 𝕜) : Measurable (fun Z : Fin m → Fin (m + 1) → 𝕜 => AppendLastRow y Z) := by
  refine measurable_pi_iff.2 fun a => ?_
  refine Fin.lastCases ?_ (fun i => ?_) a
  · simp only [Rw_l]; exact measurable_const
  · simp only [Rw_c]; exact measurable_pi_apply i

theorem meas_mulR (M : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) : Measurable fun Z : Fin m → Fin (m + 1) → 𝕜 => (of.symm (of Z * M) : Fin m → Fin (m + 1) → 𝕜) :=
  (show Continuous fun Z : Fin m → Fin (m + 1) → 𝕜 => (of.symm (of Z * M) : Fin m → Fin (m + 1) → 𝕜) from
    Continuous.matrix_mul continuous_id continuous_const).measurable

theorem meas_Q (y : Fin (m + 1) → 𝕜) : Measurable (fun Z : Fin m → Fin (m + 1) → 𝕜 => Q y Z) := (meas_Rw y).comp (meas_mulR _)

theorem measurable_inv_modulus_det_pow (hc : Continuous (md : 𝕜 → ℝ)) (k : ℕ) : Measurable fun x : Mx n 𝕜 => ENNReal.ofReal ((md (of x).det)⁻¹ ^ k) :=
  ENNReal.measurable_ofReal.comp (((hc.comp GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.cont_det).measurable.inv).pow_const k)

variable (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

def LastRowIteratedIntegral (H : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ y, ∫⁻ x, ∫⁻ b, H (gm (Q y (AppendLastColumn₂ x b))) *
  ENNReal.ofReal ((md (y (Fin.last m)))⁻¹ * (md (of x).det)⁻¹ ^ (m + 1)) ∂(Measure.pi fun _ => μ) ∂muM μ m m ∂(Measure.pi fun _ => μ)

theorem T1 (hmul : ∀ x y : 𝕜, md (x * y) = md x * md y) (hpos : ∀ x : 𝕜, x ≠ 0 → 0 < md x) (hc : Continuous (md : 𝕜 → ℝ))
    (hg : ∀ F : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞, Measurable F → ∫⁻ x, F x ∂mG μ (m + 1) =
      ∫⁻ x, F (gm x) * ENNReal.ofReal ((md (of x).det)⁻¹ ^ (m + 1)) ∂muM μ (m + 1) (m + 1))
    (ht : ∀ k l, MeasurePreserving (fun (x : Fin k → Fin l → 𝕜) a b => x b a) (muM μ k l) (muM μ l k))
    (hr : ∀ g : GL (Fin (m + 1)) 𝕜, (muM μ m (m + 1)).map (fun x => of.symm (of x * g.val)) = ENNReal.ofReal ((md g.val.det)⁻¹ ^ m) • muM μ m (m + 1))
    (H : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞) (hH : Measurable H) : ∫⁻ x, H x ∂mG μ (m + 1) = LastRowIteratedIntegral μ H := by
  have hΦ : Measurable fun X : Mx (m + 1) 𝕜 => H (gm X) * ENNReal.ofReal ((md (of X).det)⁻¹ ^ (m + 1)) :=
    (hH.comp gm_meas).mul (measurable_inv_modulus_det_pow hc _)
  rw [hg H hH, lint_M μ _ hΦ, LastRowIteratedIntegral]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_eval_ne (fun _ => μ) (Fin.last m) 0] with y hy
  have hy' := (hpos _ hy).ne'
  have h1 : ∫⁻ Z, (fun X : Mx (m + 1) 𝕜 => H (gm X) * ENNReal.ofReal ((md (of X).det)⁻¹ ^ (m + 1))) (Q y Z) ∂muM μ m (m + 1) =
      ENNReal.ofReal ((md (y (Fin.last m)))⁻¹ ^ m) * ∫⁻ Z, (fun X : Mx (m + 1) 𝕜 => H (gm X) * ENNReal.ofReal ((md (of X).det)⁻¹ ^ (m + 1))) (AppendLastRow y Z) ∂muM μ m (m + 1) := by
    have := hr (eta y)
    rw [eta_val hy, det_eta] at this
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← this]
    exact (lintegral_map (hΦ.comp (meas_Rw y)) (meas_mulR _)).symm
  have h2 : ∫⁻ Z, (fun X : Mx (m + 1) 𝕜 => H (gm X) * ENNReal.ofReal ((md (of X).det)⁻¹ ^ (m + 1))) (AppendLastRow y Z) ∂muM μ m (m + 1) =
      ENNReal.ofReal (md (y (Fin.last m)) ^ m) * ∫⁻ Z, (fun X : Mx (m + 1) 𝕜 => H (gm X) * ENNReal.ofReal ((md (of X).det)⁻¹ ^ (m + 1))) (Q y Z) ∂muM μ m (m + 1) := by
    have := zero_le_modulus (y (Fin.last m))
    rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hy', one_pow, ENNReal.ofReal_one, one_mul]
  refine h2.trans ?_
  rw [lint_Z μ ht (fun Z => (fun X : Mx (m + 1) 𝕜 => H (gm X) * ENNReal.ofReal ((md (of X).det)⁻¹ ^ (m + 1))) (Q y Z)) (hΦ.comp (meas_Q y)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun b => ?_
  beta_reduce
  rw [det_Q, wt hmul _ _ hy']
end GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
