import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.GodementJacquetLevelOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralTestFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SpinorDefinitions GeneralLinearForms.EisensteinSums

theorem entire_eq_zero_of_halfPlane (G : ℂ → ℂ) (hG : Differentiable ℂ G) (K : ℝ) (h : ∀ t : ℂ, t.re < K → G t = 0) (s : ℂ) : G s = 0 := by
  have hA : AnalyticOnNhd ℂ G Set.univ := fun z _ => hG.analyticAt z
  have h0 : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ := fun z _ => analyticAt_const
  have hev : G =ᶠ[𝓝 (((K - 1 : ℝ)) : ℂ)] fun _ => (0 : ℂ) := by
    have ho : IsOpen {t : ℂ | t.re < K} := isOpen_lt continuous_re continuous_const
    filter_upwards [ho.mem_nhds (show (((K - 1 : ℝ)) : ℂ).re < K by simp)] with t ht using h t ht
  exact congrFun (hA.eq_of_eventuallyEq h0 hev) s

theorem main : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → ArchimedeanParameters.CompactSupportZetaEntireNonzero → ArchimedeanParameters.InfinitePlacesFunctionalEquation → EisensteinSums.RealGammaFactorsNoZerosFar → EisensteinSums.ExistsTestFunctionVanishingSingular → EisensteinSums.RealPlaceTestFunctionsExist := by
  intro heb hGAe hGAl helz htfs μ ι _ n L m hSD hmc hmb hGG hm1
  choose σ hσL hσR using fun i => helz (L i : Multiset CharacterEntry)
  obtain ⟨σ₁, hl⟩ := hGAl ℝ μ ι n L m hSD hmc hmb hGG
  obtain ⟨hent, hbump⟩ := hGAe ℝ μ ι n m hSD.1 hmc
  set T : ℝ := ∑ i, |σ i| with hT
  have hTi : ∀ i, σ i ≤ T := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |σ i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨β, hβc, _, hβ0⟩ := hbump hm1 ((T + 1 : ℝ) : ℂ)
  obtain ⟨Ψ, c, hc, hΨc, hΨd, hΨβ⟩ := htfs μ ι n β hSD.1 hβc
  refine ⟨Ψ, hΨc, hΨd, ?_⟩
  by_contra hcon
  push Not at hcon
  have hfar : ∀ t : ℂ, t.re < -(|σ₁| + T + 2) → (∏ i, GaussianGammaProductLeft ℝ (L i) t) * ArchimedeanZetaIntegral₃ μ (fun i => β i) m t = 0 := by
    intro t ht
    have hs1 : σ₁ ≤ |σ₁| := le_abs_self _
    have hs0 : 0 ≤ |σ₁| := abs_nonneg _
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => abs_nonneg _
    have e1 := hl Ψ hΨc (t + 2) (by simp; linarith)
    rw [hcon, mul_zero, hΨβ] at e1
    have hER : (∏ i, GaussianGammaProductRight ℝ (L i) (t + 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => hσR i _ (by have := hTi i; simp; linarith)
    have e2 : ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (β i)) (fun x => m x⁻¹) (1 - (t + 2) + 2) = 0 := by
      rcases mul_eq_zero.1 e1.symm with h | h
      · exact absurd h hER
      · exact (mul_eq_zero.1 h).resolve_left hc
    rw [hl β hβc t (by linarith)]
    have : (1 - (t + 2) + 2 : ℂ) = 1 - t := by ring
    rw [this] at e2
    rw [e2, mul_zero]
  have hdiff : Differentiable ℂ fun t => (∏ i, GaussianGammaProductLeft ℝ (L i) t) * ArchimedeanZetaIntegral₃ μ (fun i => β i) m t := by
    apply Differentiable.mul
    · exact Differentiable.fun_finsetProd fun i _ => (heb ℝ (L i)).1
    · exact hent _ hβc
  have hz := entire_eq_zero_of_halfPlane _ hdiff _ hfar ((T + 1 : ℝ) : ℂ)
  rcases mul_eq_zero.1 hz with h | h
  · exact (Finset.prod_ne_zero_iff.2 fun i _ => hσL i _ (by have := hTi i; simp; linarith)) h
  · exact hβ0 h

end GeneralLinearForms.Proofs₂.ZetaIntegralTestFunction
