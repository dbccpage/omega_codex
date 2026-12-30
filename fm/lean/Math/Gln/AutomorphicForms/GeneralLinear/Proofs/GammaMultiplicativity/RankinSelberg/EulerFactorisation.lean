import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.FiniteProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

theorem localZeta_eq_zero {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (f : GL (Fin m) (u.adicCompletion k) → ℂ)
    (h : ∀ x, f x = 0) : LocalTorusSeries u ϖ f = 0 := by
  have : f = fun _ => 0 := funext h
  rw [this]; simp [LocalTorusSeries, mK]

theorem main : ReductionTheory.ReductionTheoryDef3 → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → EisensteinSums.FourierCoefficientSlowlyIncreasing → EisensteinSums.FourierCoefficientKeepsSatake → SymmetricFunctions.PieriFunctionUniqueness → AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_dif → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef4 → ReductionTheory.St_eu1 → ReductionTheory.St_eu → SymmetricFunctions.LocalIwasawaDecomposition₃ → RankinSelbergIntegrals.PairLocalPieriSeries → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.WhittakerFactorisationAtPlace → GaugeIntegrableFarRight → WhittakerProductIntegrable → GlobalIntegralFactorisation₂ → St_side := by
  intro ho hc hp _ h5 _ hb hl hd hm _ h1 _ hi hloc hC hfac hL1 hw hfP k _ _ _ m c S₀ P ϖ a b e Φ Ξ χ W W' κ κ' r hm0 hdj hϖ hU mgΦ qΦ mgΞ qΞ hg hχ ht
    hoff F1 F2 hP
  obtain ⟨σ₀, hσ⟩ := hL1 k m (wH c Φ) r hg
  refine ⟨σ₀ + 1 / 2, fun s hs L hL => ?_⟩
  rw [rankinSelbergIntegral_eq_integral hm]
  have F1' := fp_up hm F1
  have zero : (∀ h, RankinSelbergIntegrand c Φ Ξ χ s h = 0) → ((∏ u ∈ P, LocalTorusSeries u (ϖ u) (lf u (W u) (W' u) (cu χ u) s)) = 0 ∨ RamifiedPartIntegral S₀ κ κ' s = 0) →
      ∫ h, RankinSelbergIntegrand c Φ Ξ χ s h ∂qm k m 0 = (∏ u ∈ P, LocalTorusSeries u (ϖ u) (lf u (W u) (W' u) (cu χ u) s)) * L * RamifiedPartIntegral S₀ κ κ' s := by
    intro z1 z2
    simp only [z1, integral_zero]
    rcases z2 with z2 | z2 <;> rw [z2] <;> simp
  by_cases hx : ∀ u ∈ P, ∃ x : GL (Fin m) (u.adicCompletion k), W u (up m.le_succ x) ≠ 0
  swap
  · push Not at hx
    obtain ⟨u, hu, h0⟩ := hx
    refine zero (fun h => ?_) (Or.inl (Finset.prod_eq_zero hu (localZeta_eq_zero _ _ _ fun x => ?_)))
    · unfold RankinSelbergIntegrand
      rw [F1'.1 h, Finset.prod_eq_zero hu (h0 _)]; simp
    · unfold lf; rw [h0]; simp
  by_cases hx' : ∀ u ∈ P, ∃ x, W' u x ≠ 0
  swap
  · push Not at hx'
    obtain ⟨u, hu, h0⟩ := hx'
    refine zero (fun h => ?_) (Or.inl (Finset.prod_eq_zero hu (localZeta_eq_zero _ _ _ fun x => ?_)))
    · unfold RankinSelbergIntegrand
      rw [F2.1 h, Finset.prod_eq_zero hu (h0 _)]; simp
    · unfold lf; rw [h0]; simp
  by_cases nzΦ : ∃ g, co c 0 Φ g ≠ 0
  swap
  · push Not at nzΦ
    refine zero (fun h => ?_) (Or.inr ?_)
    · unfold RankinSelbergIntegrand wH; rw [nzΦ]; simp
    · have : ∀ h, κ (up m.le_succ h) = 0 := fun h => kz hc F1' hx (fun g => nzΦ _) h
      unfold RamifiedPartIntegral; simp [this]
  by_cases nzΞ : ∃ g, co (-c) 0 Ξ g ≠ 0
  swap
  · push Not at nzΞ
    refine zero (fun h => ?_) (Or.inr ?_)
    · unfold RankinSelbergIntegrand; rw [nzΞ]; simp
    · have : ∀ h, κ' h = 0 := fun h => kz hc F2 hx' nzΞ h
      unfold RamifiedPartIntegral; simp [this]
  have hI := integrable_rankinSelbergIntegrand ho hm hl hC hw c Φ Ξ hχ s r hg mgΦ.1 qΦ mgΞ qΞ (hσ (s.re - 1 / 2) (by linarith))
  have eu := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.euP hc hm h1 (S₀ ∪ P) (RankinSelbergIntegrand c Φ Ξ χ s) (fun v => eulerFactorPolynomial (ten (a v) (b v)) (e v * qs v s)) L
    (continuous_rankinSelbergIntegrand ho hm hl hC c Φ Ξ hχ s hg mgΞ.1 qΞ).measurable (invZ_zero_FF ho hm hl hp hC c Φ Ξ hχ s mgΦ.1 qΦ mgΞ.1 qΞ) hI
    (fun v hv => by
      obtain ⟨sa, sb, a0, b0, he⟩ := hoff v hv
      obtain ⟨c', r1, r2⟩ := FF_unramified_factor_mul_eulerFactor ho hb hc hm hl hp hd hfac h5 hC hi hloc hm0 c (S₀ ∪ P) hU Φ Ξ hχ s mgΦ.1 qΦ mgΞ.1 qΞ v hv (ϖ v) (hϖ v)
        (a v) (b v) (e v) sa sb a0 b0 he nzΦ nzΞ
      exact ⟨ϖ v, c', hϖ v, r1, r2⟩) hL
  have sf := side_fac ho hb hc hm hl hp hC h1 hfP c S₀ P ϖ hϖ e Φ Ξ χ W W' κ κ' s hdj mgΦ.1 qΦ mgΞ.1 qΞ hg hχ ht
    (fun u hu => (hoff u hu).2.2.2.2) F1 F2 hP hx hx' hI
  unfold UnipotentCompactOffPlaces at sf
  rw [eu, sf]; ring

end GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
