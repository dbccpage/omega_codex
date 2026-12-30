import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InducedZetaIntegral.Integrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K} {n : ℕ}

theorem unit_det {x : Mx n K} (h : IsUnit (of x)) : (of x).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)

theorem cpt_cut (ρ : Mx n K → ℂ) (hρ : Cpt ρ) (Ψ : Mx n K → ℂ) (hΨ : Continuous Ψ) (s : ℂ) :
    Cpt (fun x => ρ x * (Ψ x * ew n s x)) := by
  refine ⟨?_, hρ.2.1.mul_right, le_trans (tsupport_mul_subset_left) hρ.2.2⟩
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport ρ
  · have hd := unit_det (hρ.2.2 hx)
    have hew : ContinuousAt (ew n s : Mx n K → ℂ) x := by
      unfold ew
      refine Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp ?_))
      exact ((continuous_norm.comp (cont_det (K := K) (n := n))).continuousAt).log (norm_ne_zero_iff.mpr hd)
    exact hρ.1.continuousAt.mul (hΨ.continuousAt.mul hew)
  · have h0 := (notMem_tsupport_iff_eventuallyEq.mp hx)
    refine ContinuousAt.congr (f := fun _ => (0 : ℂ)) continuousAt_const (h0.mono fun y hy => ?_)
    show (0 : ℂ) = ρ y * _
    rw [show ρ y = 0 from hy, zero_mul]

theorem tend_cut (ρ : ℕ → Mx n K → ℂ) (hρ1 : ∀ R x, ‖ρ R x‖ ≤ 1) (hρm : ∀ R, Measurable (ρ R))
    (hρlim : ∀ x, IsUnit (of x) → ∀ᶠ R in atTop, ρ R x = 1) (G φ : Mx n K → ℂ)
    (hint : Integrable (fun x => G x * φ x) (muM μ n n)) (hG0 : ∀ x, ¬ IsUnit (of x) → G x = 0) :
    Tendsto (fun R => ∫ x, G x * (ρ R x * φ x) ∂muM μ n n) atTop (𝓝 (∫ x, G x * φ x ∂muM μ n n)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖G x * φ x‖) (fun R => ?_) hint.norm
    (fun R => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · have := (hρm R).aestronglyMeasurable.mul hint.1 (μ := muM μ n n)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]; ring
  · rw [show G x * (ρ R x * φ x) = ρ R x * (G x * φ x) by ring, norm_mul]
    have := norm_nonneg (G x * φ x)
    nlinarith [hρ1 R x]
  · by_cases hx : IsUnit (of x)
    · refine tendsto_const_nhds.congr' ((hρlim x hx).mono fun R hR => ?_)
      show G x * φ x = G x * (ρ R x * φ x)
      rw [hR, one_mul]
    · simp [hG0 x hx]

end

end GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
