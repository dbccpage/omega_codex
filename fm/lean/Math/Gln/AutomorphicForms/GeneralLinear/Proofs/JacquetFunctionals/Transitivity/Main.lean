import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Transitivity.ConvergentRange

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : St_k2 → SmoothNormPolynomialGrowth → ExponentListShiftRules → St_flat → St_hint → LastColumnRestrictionBounds → St_Ndp → ArchimedeanRankinSelberg.JacquetIntegralConvergenceBound → St_tr1 := by
  intro k2 k3 lst flat hint rs ndp gk 𝕜 _ _ _ μ m c hμ hc hm hm1 x₁ X S hl hS F hF hcar
  obtain ⟨Fs, hHS, h0, hmem, hfl⟩ := flat 𝕜 (m + 1) (x₁ :: X) (vv (m + 1)) F hF
  have hmem' : ∀ s, Fs s ∈ NormalisedPrincipalSeries (x₁ :: auxiliaryItem₄ (n := m) X (s • vt m)) := fun s => shl_cons_eq (m := m) x₁ X s ▸ hmem s
  have hcar' : ∀ s, IsSupportedInCellOver S (Fs s) := fun s =>
    Car_of_eq_mul_torus_factor k2 S F (Fs s) hcar (fun t => ∏ i, mp (t i).val (s * vv (m + 1) i)) (fun y t o hy ho => hfl s y t o hy ho)
  have hA : Differentiable ℂ fun s => lam μ c (auxiliaryItem₄ (x₁ :: X) (s • vv (m + 1))) (Fs s) := hm1.hol (x₁ :: X) (vv _) Fs hHS.1 hmem
  have hB := jacquet_integral_holomorphic hint rs k2 lst μ hμ.1 c hm x₁ X S hS Fs hHS hmem' hcar'
  obtain ⟨D, hD⟩ := pw (n := m + 1) (x₁ :: X)
  have heq : ∀ s : ℂ, D < s.re → lam μ c (auxiliaryItem₄ (x₁ :: X) (s • vv (m + 1))) (Fs s) =
      ∫ x, lam μ c (auxiliaryItem₄ X (s • vt m)) (lastColumnRestriction (Fs s) x) * ek (-(c * sup 0 (uc x))) ∂(Measure.pi fun _ => μ) := by
    intro s hs
    have hp := hD s hs
    rw [shl_cons_eq] at hp ⊢
    exact big k3 gk ndp rs μ hμ.1 c hm hm1 x₁ _ (by simp [auxiliaryItem₄]) hp (Fs s) (hmem' s)
  have key := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := ((D + 1 : ℝ) : ℂ)) (hA.differentiableOn.analyticOnNhd isOpen_univ)
    (hB.differentiableOn.analyticOnNhd isOpen_univ)
    (Filter.mem_of_superset ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp : D < (((D + 1 : ℝ) : ℂ)).re)) heq)
  have k0 := congrFun key 0
  simp only [zero_smul] at k0
  rw [← hm1.nrm, ← hm.nrm, h0] at k0
  exact k0

end GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
