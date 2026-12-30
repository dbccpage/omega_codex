import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegral

open Complex MeasureTheory Filter
open scoped Topology
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.RationalityLaplaceTransform

theorem exp_mul_le_exp_add_exp (a σ l : ℝ) (h1 : σ - 2 ≤ a) (h2 : a ≤ σ + 2) : Real.exp (a * l) ≤ Real.exp ((σ + 2) * l) + Real.exp ((σ - 2) * l) := by
  rcases le_total 0 l with h | h
  · have : Real.exp (a * l) ≤ Real.exp ((σ + 2) * l) := Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_pos ((σ - 2) * l)]
  · have : Real.exp (a * l) ≤ Real.exp ((σ - 2) * l) := Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_pos ((σ + 2) * l)]

theorem main : St_lap := by
  intro X _ μ l F hl hI s₀
  have hF : AEStronglyMeasurable F μ := by
    have := (hI 0).aestronglyMeasurable
    simpa using this
  have hlc : Measurable fun x => ((l x : ℝ) : ℂ) := Complex.measurable_ofReal.comp hl
  have hm : ∀ s : ℂ, AEStronglyMeasurable (fun x => F x * exp (s * l x)) μ := fun s =>
    hF.mul (Complex.measurable_exp.comp (hlc.const_mul s)).aestronglyMeasurable
  have nrm : ∀ (s : ℂ) (x : X), ‖exp (s * l x)‖ = Real.exp (s.re * l x) := fun s x => by
    rw [Complex.norm_exp]; simp
  have hIn : ∀ σ : ℝ, Integrable (fun x => ‖F x‖ * Real.exp (σ * l x)) μ := fun σ => by
    have := (hI σ).norm
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [norm_mul]
    rw [nrm]; simp
  have hb : Integrable (fun x => ‖F x‖ * (Real.exp ((s₀.re + 2) * l x) + Real.exp ((s₀.re - 2) * l x))) μ := by
    have := (hIn (s₀.re + 2)).add (hIn (s₀.re - 2))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have hint : Integrable (fun x => F x * exp (s₀ * l x)) μ := by
    refine (hIn s₀.re).mono' (hm s₀) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, nrm]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun s x => F x * exp (s * l x)) (F' := fun s x => F x * (exp (s * l x) * l x))
    (x₀ := s₀) (s := Metric.ball s₀ 1) (bound := fun x => ‖F x‖ * (Real.exp ((s₀.re + 2) * l x) + Real.exp ((s₀.re - 2) * l x)))
    (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall hm) hint
    (hF.mul ((Complex.measurable_exp.comp (hlc.const_mul s₀)).mul hlc).aestronglyMeasurable)
    (Eventually.of_forall fun x s hs => by
      rw [norm_mul, norm_mul, nrm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hre : |s.re - s₀.re| < 1 := by
        have h1 : |(s - s₀).re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
        rw [Metric.mem_ball, dist_eq_norm] at hs
        simpa using lt_of_le_of_lt h1 hs
      obtain ⟨r1, r2⟩ := abs_lt.mp hre
      have hl1 : ‖((l x : ℝ) : ℂ)‖ ≤ Real.exp |l x| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith [Real.add_one_le_exp |l x|]
      calc Real.exp (s.re * l x) * ‖((l x : ℝ) : ℂ)‖ ≤ Real.exp (s.re * l x) * Real.exp |l x| := by gcongr
        _ = Real.exp (s.re * l x + |l x|) := (Real.exp_add _ _).symm
        _ ≤ _ := by
          rcases abs_cases (l x) with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h, show s.re * l x + l x = (s.re + 1) * l x by ring]
            exact exp_mul_le_exp_add_exp _ _ _ (by linarith) (by linarith)
          · rw [h, show s.re * l x + -l x = (s.re - 1) * l x by ring]
            exact exp_mul_le_exp_add_exp _ _ _ (by linarith) (by linarith))
    hb
    (Eventually.of_forall fun x s _ => by
      have h1 : HasDerivAt (fun s : ℂ => s * (l x : ℂ)) (l x : ℂ) s := by
        simpa using (hasDerivAt_id s).mul_const (l x : ℂ)
      exact (h1.cexp).const_mul (F x))
  exact key.2.differentiableAt

end GeneralLinearForms.Proofs₂.RationalityLaplaceTransform
