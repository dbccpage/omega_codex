import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.ZetaIntegrals.DualIntegralFormula

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralFamilyHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals

open GeneralLinearForms.Proofs₂.IwasawaIntegralWithKernel

theorem main : ArchimedeanWhittaker.St_lam → ArchimedeanWhittaker.St_wf → JacquetFunctionals.St_hs → JacquetFunctionals.St_hint → JacquetFunctionals.SmoothNormPolynomialGrowth → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → ZetaMajorantFarRight → DualZetaMajorantFarLeft → IntegralHolomorphicUnderMajorant → ZetaIntegralsHolomorphicInFamily := by
  intro hlam hwf hhs hint _ _ hiw hR hL _ 𝕜 _ _ _ μ hμ n r hr ν hν β v F W' R hF hFi hW'
  have := hμ.1
  have : IsProbabilityMeasure ν := hν.1
  have := GeneralLinearForms.Proofs₂.RightTriangularIntegral.sfM μ r (n - r - 1)
  have h1 : (1 : 𝕜) ≠ 0 := one_ne_zero
  have hWT : ∀ z, IsWhittakerTypeWithGauges 1 (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) := fun z => (hwf 𝕜 μ n 1 hμ h1 (auxiliaryItem₄ β (z • v))).1 (F z) (hFi z)
  obtain ⟨c1, u1, r₁, B₁, M₁, g1⟩ := hW'
  have dW' : WTd (-1) r₁ B₁ M₁ W' := ⟨c1, u1, g1⟩
  obtain ⟨r₀, M₀, K, A, hA⟩ := (hwf 𝕜 μ n 1 hμ h1 β).2 (|R| * ‖v‖)
  choose Bp hBp using fun N => exists_pbk_on_ball (hiw 𝕜 n).1 F hF.1 (K N) R
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) R, WTd 1 r₀ (fun N => A N * Bp N) M₀ (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) := fun z hz =>
    ⟨(hWT z).1, (hWT z).2.1, fun g C' hC' hg =>
      hA (z • v) (by
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have : ‖z‖ < R := by simpa using hz
        exact this.le.trans (le_abs_self R)) (F z) (hFi z) Bp (fun N => hBp N z hz) g C' hC' hg⟩
  have hWd : ∀ x, Differentiable ℂ fun z => Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z) x := fun x => by
    have hx := (hhs 𝕜 n F F (fun _ => 0) hF hF (differentiable_const _)).2.2.2.1 x
    exact (hlam 𝕜 μ n 1 hμ h1).hol β v (fun z y => F z (y * x)) hx.1 fun z => ⟨hx.2 z, fun y t g hy => by
      simpa only [mul_assoc] using (hFi z).2 y t (g * x) hy⟩
  obtain ⟨σR, hR⟩ := hR 𝕜 μ hμ.1 n r hr ν hν r₀ r₁ (fun N => A N * Bp N) B₁ M₀ M₁
  obtain ⟨σL, hL⟩ := hL 𝕜 μ hμ.1 n r hr ν hν r₀ r₁ (fun N => A N * Bp N) B₁ M₀ M₁
  have b1 : HasEntriesBoundedBy 1 (1 : GL (Fin n) 𝕜) := ((hiw 𝕜 n).2.2.1 1 (hiw 𝕜 n).2.1).1
  have b1' : HasEntriesBoundedBy 1 (1 : GL (Fin r) 𝕜) := ((hiw 𝕜 r).2.2.1 1 (hiw 𝕜 r).2.1).1
  have hcl : MeasurableSet {o : GL (Fin r) 𝕜 | IsUnitaryGL o} := (hiw 𝕜 r).1.isClosed.measurableSet
  have hmp : ∀ (x : 𝕜) (c : ℂ), Differentiable ℂ fun s : ℂ => mp x (s - c) := fun x c => by unfold mp; fun_prop
  have hmp' : ∀ (x : 𝕜) (c : ℂ), Differentiable ℂ fun s : ℂ => mp x (-s - c) := fun x c => by unfold mp; fun_prop
  have T1 := two hint (ν.prod (Measure.pi fun _ => μ)) {p | IsUnitaryGL p.1} (measurable_fst hcl) (ae_prod_unitary_fst hν _)
    (fun z s => ze μ ν hr.le (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W' s)
    (fun z s p => inI (archZetaIntegrand hr.le (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W' s) p.1 p.2) (Metric.ball 0 R) Metric.isOpen_ball (max σR σL)
    (fun z _ s => measurable_inI_of_measurable _ (measurable_archZetaIntegrand₃ hr.le _ W' (hWT z).1 c1 s))
    (fun s p => differentiableOn_inI _ _ (fun x => by
      unfold archZetaIntegrand; exact (((hWd _).mul_const _).mul_const _).differentiableOn) p)
    (fun z p => by
      have := differentiableOn_inI (fun s => archZetaIntegrand hr.le (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W' s) Set.univ (fun x => by
        unfold archZetaIntegrand; exact ((hmp _ _).const_mul _).differentiableOn) p
      exact differentiableOn_univ.1 this)
    (fun a b ha => by
      obtain ⟨G, M, hG, hb⟩ := hR 1 a b (lt_of_le_of_lt (le_max_left _ _) ha)
      refine ⟨G, hG, fun z hz s h1 h2 p hp => ?_⟩
      have := hb _ W' (hd z hz) dW' 1 1 1 s le_rfl b1 b1' h1 h2 p hp
      simpa using this)
    (fun z s h => IN_eq μ ν _ h)
  have T2 := two hint ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))) {q | IsUnitaryGL q.1.1} ((measurable_fst.comp measurable_fst) hcl)
    (Measure.quasiMeasurePreserving_fst.ae (ae_prod_unitary_fst hν _))
    (fun z s => zd μ ν (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W' (-s))
    (fun z s q => inI (dualZetaUnipotentIntegrand (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W' (-s) q.2) q.1.1 q.1.2) (Metric.ball 0 R) Metric.isOpen_ball (max σR σL)
    (fun z _ s => measurable_inI_param (fun x => dualZetaUnipotentIntegrand (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W' (-s) x.2 x.1) (measurable_dualZetaUnipotentIntegrand _ W' (hWT z).1 c1 (-s)))
    (fun s q => differentiableOn_inI (fun z => dualZetaUnipotentIntegrand (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W' (-s) q.2) _ (fun x => by
      unfold dualZetaUnipotentIntegrand; exact (((hWd _).mul_const _).mul_const _).differentiableOn) q.1)
    (fun z q => by
      have := differentiableOn_inI (fun s => dualZetaUnipotentIntegrand (Wf μ 1 (auxiliaryItem₄ β (z • v)) (F z)) W' (-s) q.2) Set.univ (fun x => by
        unfold dualZetaUnipotentIntegrand; exact ((hmp' _ _).const_mul _).differentiableOn) q.1
      exact differentiableOn_univ.1 this)
    (fun a b ha => by
      obtain ⟨G, M, hG, hb⟩ := hL 1 (-b) (-a) (by have := le_max_right σR σL; linarith)
      refine ⟨G, hG, fun z hz s h1 h2 q hq => ?_⟩
      have := hb _ W' (hd z hz) dW' 1 1 1 (-s) le_rfl b1 b1' (by simpa using h2) (by simpa using h1) q hq
      simpa using this)
    (fun z s h => zd_eq μ ν _ W' (-s) h)
  refine ⟨max σR σL, fun s hs => ⟨T1.1 s hs, T2.1 s hs⟩, fun z hz => ⟨T1.2.1 z hz, ?_⟩, fun a b ha => ?_⟩
  · have := (T2.2.1 z hz).comp (s := {s : ℂ | s.re < -max σR σL}) (f := fun s : ℂ => -s) differentiable_neg.differentiableOn
      (fun s hs => by
        have hs' : s.re < -max σR σL := hs
        show max σR σL < (-s).re
        rw [neg_re]; linarith)
    simpa [Function.comp_def] using this
  · obtain ⟨C1, hC1⟩ := T1.2.2 a b ha
    obtain ⟨C2, hC2⟩ := T2.2.2 a b ha
    exact ⟨max C1 C2, fun z hz s h1 h2 => ⟨(hC1 z hz s h1 h2).trans (le_max_left _ _), (hC2 z hz s h1 h2).trans (le_max_right _ _)⟩⟩

end GeneralLinearForms.Proofs₂.ZetaIntegralFamilyHolomorphy
