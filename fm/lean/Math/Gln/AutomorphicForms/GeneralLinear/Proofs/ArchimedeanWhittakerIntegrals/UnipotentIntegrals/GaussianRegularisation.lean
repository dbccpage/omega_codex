import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.ShearSubstitution

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜]

theorem gaussian_zero_eq_exp (x : 𝕜) : gau 0 x = (Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2) : ℝ) := by
  simp [gau, wt]

theorem gaussian_zero_continuous : Continuous (gau 0 : 𝕜 → ℂ) := by
  have : (gau 0 : 𝕜 → ℂ) = fun x => ((Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2) : ℝ) : ℂ) := funext gaussian_zero_eq_exp
  rw [this]; fun_prop

theorem norm_gau_le_one (x : 𝕜) : ‖(gau 0 x : ℂ)‖ ≤ 1 := by
  rw [gaussian_zero_eq_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have : 0 ≤ Real.pi * dd 𝕜 * ‖x‖ ^ 2 := by positivity
  linarith

theorem gau_apply_neg (x : 𝕜) : (gau 0 (-x) : ℂ) = gau 0 x := by rw [gaussian_zero_eq_exp, gaussian_zero_eq_exp, norm_neg]

theorem gau_apply_zero : (gau 0 (0 : 𝕜) : ℂ) = 1 := by rw [gaussian_zero_eq_exp]; simp

theorem norm_addChar_eq_one₂ (a : 𝕜) : ‖ek a‖ = 1 := by
  unfold ek; rw [Complex.norm_exp]; simp

theorem continuous_addChar_field : Continuous (ek : 𝕜 → ℂ) := by
  unfold ek
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp RCLike.continuous_re))

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem fubini_integral_mul_character_integral_swap (μ : Measure 𝕜) [SigmaFinite μ] {P : Type} [MeasurableSpace P] (ν : Measure P) [SFinite ν] (φ : 𝕜 → ℂ) (hφ : Integrable φ μ)
    (R : P → ℂ) (hR : Integrable R ν) (u : P → 𝕜) (hu : Measurable u) :
    ∫ r, φ r * ∫ p, ek (r * u p) * R p ∂ν ∂μ = ∫ p, R p * ∫ r, φ r * ek (r * u p) ∂μ ∂ν := by
  have hJ : Integrable (Function.uncurry fun (r : 𝕜) (p : P) => ek (r * u p) * (φ r * R p)) (μ.prod ν) := by
    refine (hφ.mul_prod hR).bdd_mul (c := 1) ?_ (Eventually.of_forall fun z => (norm_addChar_eq_one₂ _).le)
    exact (continuous_addChar_field.measurable.comp (measurable_fst.mul (hu.comp measurable_snd))).aestronglyMeasurable
  have := integral_integral_swap hJ
  calc _ = ∫ r, ∫ p, ek (r * u p) * (φ r * R p) ∂ν ∂μ := by
        congr 1; funext r; rw [← integral_const_mul]; congr 1; funext p; ring
    _ = _ := this
    _ = _ := by congr 1; funext p; rw [← integral_const_mul]; congr 1; funext r; ring

theorem la (μ : Measure 𝕜) [SigmaFinite μ] (j : ℕ) (G : 𝕜 × (Fin (j + 1) → 𝕜) → ℂ) (hG : Integrable G (μ.prod (Measure.pi fun _ => μ)))
    (φ : 𝕜 → ℂ) (hφ : Continuous φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    ∫ r, φ r * ∫ p : 𝕜 × (Fin j → 𝕜), G (p.1, (Fin.last j).insertNth r p.2) ∂(μ.prod (Measure.pi fun _ => μ)) ∂μ =
      ∫ p, φ (p.2 (Fin.last j)) * G p ∂(μ.prod (Measure.pi fun _ => μ)) := by
  have hF : Integrable (fun p : 𝕜 × (Fin (j + 1) → 𝕜) => φ (p.2 (Fin.last j)) * G p) (μ.prod (Measure.pi fun _ => μ)) :=
    hG.bdd_mul (c := 1) (hφ.measurable.comp ((measurable_pi_apply _).comp measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun z => hb _)
  have r := mp_int (reord μ j (Fin.last j)) _ hF
  rw [← r.2, integral_prod _ r.1]
  congr 1; funext x
  rw [← integral_const_mul]
  congr 1; funext p
  simp only [Fin.insertNth_apply_same]

theorem lb (μ : Measure 𝕜) {P : Type} [MeasurableSpace P] (ν : Measure P) (G : P → ℂ) (hG : Integrable G ν) (u : P → 𝕜) (hu : Measurable u) :
    Tendsto (fun ε : ℝ => ∫ p, gau 0 ((ε : 𝕜) * u p) * G p ∂ν) (𝓝[>] 0) (𝓝 (∫ p, G p ∂ν)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖G p‖) ?_ ?_ hG.norm ?_
  · refine Eventually.of_forall fun ε => ?_
    exact ((gaussian_zero_continuous.measurable.comp (measurable_const.mul hu)).aestronglyMeasurable).mul hG.1
  · refine Eventually.of_forall fun ε => Eventually.of_forall fun p => ?_
    rw [norm_mul]; nlinarith [norm_gau_le_one ((ε : 𝕜) * u p), norm_nonneg (G p)]
  · refine Eventually.of_forall fun p => ?_
    have c : Continuous fun ε : ℝ => gau 0 ((ε : 𝕜) * u p) * G p := by
      have := gaussian_zero_continuous (𝕜 := 𝕜)
      have h2 : Continuous fun ε : ℝ => ((ε : 𝕜) * u p) := (RCLike.continuous_ofReal).mul continuous_const
      exact (this.comp h2).mul continuous_const
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [gau_apply_zero] using this

end GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep
