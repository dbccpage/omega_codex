import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Continuation.MellinIntegrability

open MeasureTheory Complex Filter Topology Set

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergMellinTransform

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {F : X → ℂ} {l : X → ℝ} {K : ℝ}

theorem diff (hl : Measurable l) (hF : AEStronglyMeasurable F μ) (hK : 0 ≤ K)
    (hI : ∀ x : ℝ, x + 1 ≤ 0 → ∫⁻ g in {g | l g ∈ Set.Icc x (x + 1)}, ‖F g‖ₑ ∂μ ≤ ENNReal.ofReal K) :
    DifferentiableOn ℂ (fun s => ∫ g in {g | l g < 0}, F g * cexp (s * l g) ∂μ) {s | 0 < s.re} := by
  intro s0 hs0
  have hσ : 0 < s0.re := hs0
  set σ := s0.re with hσ_def
  have hmeasS : MeasurableSet {g | l g < 0} := hl measurableSet_Iio
  have hmE : ∀ s : ℂ, AEStronglyMeasurable (fun g => cexp (s * l g)) (μ.restrict {g | l g < 0}) :=
    fun s => (by fun_prop : Measurable fun g => cexp (s * (l g : ℂ))).aestronglyMeasurable
  obtain ⟨hI4, -⟩ := integ hl hF hK hI ((σ / 4 : ℝ) : ℂ) (by simp; linarith)
  have h_bound : ∀ᵐ g ∂(μ.restrict {g | l g < 0}), ∀ s ∈ Metric.ball s0 (σ / 2),
      ‖F g * (cexp (s * l g) * l g)‖ ≤ 4 / σ * ‖F g * cexp (((σ / 4 : ℝ) : ℂ) * l g)‖ := by
    refine (ae_restrict_iff' hmeasS).mpr (Eventually.of_forall fun g hg s hs => ?_)
    have hg' : l g < 0 := hg
    have hre : σ / 2 ≤ s.re := by
      have h1 : dist s s0 < σ / 2 := hs
      rw [Complex.dist_eq] at h1
      have h2 := Complex.abs_re_le_norm (s - s0)
      rw [Complex.sub_re] at h2
      have h3 := neg_abs_le (s.re - s0.re)
      linarith
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_real,
      Real.norm_eq_abs]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    calc ‖F g‖ * (Real.exp (s.re * l g) * |l g|) ≤ ‖F g‖ * (4 / σ * Real.exp (σ / 4 * l g)) := by
          exact mul_le_mul_of_nonneg_left (tail σ s.re (l g) hσ hg' hre) (norm_nonneg _)
      _ = 4 / σ * (‖F g‖ * Real.exp (σ / 4 * l g)) := by ring
  have h_diff : ∀ᵐ g ∂(μ.restrict {g | l g < 0}), ∀ s ∈ Metric.ball s0 (σ / 2),
      HasDerivAt (fun s => F g * cexp (s * l g)) (F g * (cexp (s * l g) * l g)) s :=
    Eventually.of_forall fun g s _ => ((hasDerivAt_mul_const (l g : ℂ)).cexp).const_mul (F g)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict {g | l g < 0}) (x₀ := s0)
    (F := fun s g => F g * cexp (s * l g)) (F' := fun s g => F g * (cexp (s * l g) * l g))
    (bound := fun g => 4 / σ * ‖F g * cexp (((σ / 4 : ℝ) : ℂ) * l g)‖)
    (Metric.ball_mem_nhds _ (by linarith)) (Eventually.of_forall fun s => hF.restrict.mul (hmE s))
    (integ hl hF hK hI s0 hσ).1
    (hF.restrict.mul ((hmE s0).mul (by fun_prop : Measurable fun g => (l g : ℂ)).aestronglyMeasurable))
    h_bound (hI4.norm.const_mul _) h_diff
  exact key.2.differentiableAt.differentiableWithinAt

theorem main : GeneralLinearForms.RankinSelbergIntegrals.MellinIntegralSlabBound := by
  intro X _ μ F l K hF hl hK hI
  exact ⟨diff hl hF hK hI, fun s hs => integ hl hF hK hI s hs⟩

end GeneralLinearForms.Proofs₂.RankinSelbergMellinTransform
