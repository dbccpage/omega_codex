import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelFubini

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology Nat ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.L_j35 GeneralLinearForms.Proofs₂.GammaFactorGrowth GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem continuous_of_smoothGL {F : GL (Fin n) 𝕜 → ℂ} (hF : Sm F) : Continuous F := by
  have h := ((smooth_iff_contDiffOn_extendZero F).1 hF).continuousOn
  have h2 : Continuous fun g : GL (Fin n) 𝕜 => ex0 F (vl g) :=
    h.comp_continuous (Units.continuous_val : Continuous fun g : GL (Fin n) 𝕜 => g.val) fun g => mem_U g
  simpa only [extendZero_apply_toMatrix] using h2

theorem smoothGL_mul_left {F : GL (Fin n) 𝕜 → ℂ} (hF : Sm F) (y : GL (Fin n) 𝕜) : Sm fun z => F (y * z) := by
  intro g
  obtain ⟨Φ, h1, h2⟩ := hF (y * g)
  exact ⟨Φ, h1, fun h => by rw [← h2 h, mul_assoc]⟩

def mulR (A : Matrix (Fin n) (Fin n) 𝕜) : Mx n 𝕜 →L[ℝ] Mx n 𝕜 := LinearMap.toContinuousLinearMap
  { toFun := fun x => (Matrix.of x * A : Matrix (Fin n) (Fin n) 𝕜)
    map_add' := fun x y => Matrix.add_mul (Matrix.of x) (Matrix.of y) A
    map_smul' := fun c x => Matrix.smul_mul c (Matrix.of x) A }

theorem smoothGL_mul_right {F : GL (Fin n) 𝕜 → ℂ} (hF : Sm F) (y : GL (Fin n) 𝕜) : Sm fun z => F (z * y) := by
  refine smooth_of_contDiffOn (Ψ := fun x => ex0 F (mulR y.val x)) (fun g => (extendZero_apply_toMatrix F (g * y)).symm) ?_
  refine ((smooth_iff_contDiffOn_extendZero F).1 hF).comp (mulR y.val).contDiff.contDiffOn fun x hx => ?_
  show (Matrix.of x * y.val).det ≠ 0
  rw [Matrix.det_mul]
  exact mul_ne_zero hx (mem_U y)

theorem smoothGL_conj {F : GL (Fin n) 𝕜 → ℂ} (hF : Sm F) : Sm fun z => conj (F z) := by
  refine smooth_of_contDiffOn (Ψ := fun x => conj (ex0 F x)) (fun g => by rw [extendZero_apply_toMatrix]) ?_
  exact Complex.conjCLE.contDiff.comp_contDiffOn ((smooth_iff_contDiffOn_extendZero F).1 hF)

theorem testFunction_conj {κ : Mx n 𝕜 → ℂ} (h : IsSmoothCompactSupportKernel κ) : IsSmoothCompactSupportKernel fun X => conj (κ X) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have hs : tsupport (fun X => conj (κ X)) ⊆ tsupport κ := closure_mono fun X hX hk => hX (by simp [hk])
  exact ⟨⟨Complex.continuous_conj.comp h1, h2.comp_left (map_zero _), hs.trans h3⟩, Complex.conjCLE.contDiff.comp h4⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem groupIntegral_conj (μ : Measure 𝕜) (F : GL (Fin n) 𝕜 → ℂ) : GeneralLinearIntegral μ (fun x => conj (F x)) = conj (GeneralLinearIntegral μ F) := by
  unfold GeneralLinearIntegral
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [map_div₀, map_pow, conj_ofReal]
  congr 1
  unfold ex0; split_ifs <;> simp

theorem testElement (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (H : GL (Fin n) 𝕜 → ℂ) (hH : Continuous H)
    (h : ∀ κ : Mx n 𝕜 → ℂ, IsSmoothCompactSupportKernel κ → GeneralLinearIntegral μ (fun x => κ x.val * H x) = 0) : H 1 = 0 := by
  by_contra hne
  have := haar (n := n) μ
  obtain ⟨β, b1, b2, b3, b4, b5, b6⟩ := bump μ H hH hne
  have hs : tsupport (fun X => (β X : ℂ)) ⊆ tsupport β := closure_mono fun X hX hk => hX (by simp [hk])
  have hC : Cpt fun X => (β X : ℂ) := ⟨continuous_ofReal.comp b1.continuous, b2.comp_left (g := fun r : ℝ => (r : ℂ)) rfl, hs.trans b5⟩
  have hT : IsSmoothCompactSupportKernel fun X => (β X : ℂ) := ⟨hC, Complex.ofRealCLM.contDiff.comp b1⟩
  have h0 := h _ hT
  rw [ig1 μ (fun X => (β X : ℂ)) H] at h0
  have hi := int1 μ _ hC _ (hH.mul continuous_mw)
  have hi2 : Integrable (fun X => (β X : ℂ) * ex0 (fun x => H x * mw x) X / H 1) (muM μ n n) := hi.div_const _
  have e1 : ∫ X, ((β X : ℂ) * ex0 (fun x => H x * mw x) X / H 1).re ∂muM μ n n = 0 := by
    have := integral_re hi2
    simp only [RCLike.re_to_complex] at this
    rw [this, integral_div, h0]; simp
  have e2 : ∫ X, β X * (1 / 2 * (1 / 2 ^ n)) ∂muM μ n n ≤ ∫ X, ((β X : ℂ) * ex0 (fun x => H x * mw x) X / H 1).re ∂muM μ n n := by
    refine integral_mono ((b1.continuous.integrable_of_hasCompactSupport b2).mul_const _) hi2.re fun X => ?_
    simp only
    by_cases hX : β X = 0
    · simp [hX]
    · have hu : IsUnit (of X) := b5 (subset_tsupport _ hX)
      obtain ⟨c1, -, c3, c4⟩ := b6 hu.unit hX
      have e : ex0 (fun x => H x * mw x) X = H hu.unit * mw hu.unit := by simp [ex0, hu]
      have em : mw hu.unit = ((1 / md (dt hu.unit).val ^ n : ℝ) : ℂ) := by
        simp only [mw]; push_cast; rfl
      have e3 : (β X : ℂ) * (H hu.unit * mw hu.unit) / H 1 = ((β X * (1 / md (dt hu.unit).val ^ n) : ℝ) : ℂ) * (H hu.unit / H 1) := by
        rw [em]; push_cast; ring
      rw [e, e3, re_ofReal_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (b3 X)
      have hp : 0 < md (dt hu.unit).val := by linarith
      have h5 : 1 / (2 : ℝ) ^ n ≤ 1 / md (dt hu.unit).val ^ n :=
        one_div_le_one_div_of_le (pow_pos hp n) (pow_le_pow_left₀ hp.le c4 n)
      calc 1 / 2 * (1 / (2 : ℝ) ^ n) = 1 / (2 : ℝ) ^ n * (1 / 2) := by ring
        _ ≤ 1 / md (dt hu.unit).val ^ n * (H hu.unit / H 1).re := mul_le_mul h5 c1 (by norm_num) (by positivity)
  rw [e1, integral_mul_const] at e2
  have : 0 < (∫ X, β X ∂muM μ n n) * (1 / 2 * (1 / 2 ^ n)) := by positivity
  linarith

end GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
