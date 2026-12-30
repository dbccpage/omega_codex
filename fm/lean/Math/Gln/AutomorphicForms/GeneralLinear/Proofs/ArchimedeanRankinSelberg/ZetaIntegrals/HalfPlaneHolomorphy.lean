import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.ZetaIntegrals.HalfPlaneIntegrands
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.WeakFunctionalEquation.RightDifferentiability
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Integrability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralHalfPlaneHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem main : JacquetFunctionals.St_hint → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → ZetaMajorantFarRight → DualZetaMajorantFarLeft → IntegralHolomorphicUnderMajorant → WhittakerBlockIntegrable → ZetaIntegralsHolomorphicFarOut := by
  intro hint _ hiw hmjR hmjL _ hyi 𝕜 _ _ _ μ hμ n r hr ν hν W W' hW hW'
  have := hν.1
  have := RightTriangularIntegral.sfM μ r (n - r - 1)
  obtain ⟨r₀, B₀, M₀, hW0⟩ := hW.2.2
  obtain ⟨r₁, B₁, M₁, hW1⟩ := hW'.2.2
  have dW : WTd 1 r₀ B₀ M₀ W := ⟨hW.1, hW.2.1, hW0⟩
  have dW' : WTd (-1) r₁ B₁ M₁ W' := ⟨hW'.1, hW'.2.1, hW1⟩
  obtain ⟨σR, hR⟩ := hmjR 𝕜 μ hμ n r hr ν hν r₀ r₁ B₀ B₁ M₀ M₁
  obtain ⟨σL, hL⟩ := hmjL 𝕜 μ hμ n r hr ν hν r₀ r₁ B₀ B₁ M₀ M₁
  have hcl : IsClosed {o : GL (Fin r) 𝕜 | IsUnitaryGL o} := (hiw 𝕜 r).1.isClosed
  set σ := max σR σL
  obtain ⟨L1, L2, L3, L4⟩ := EntryBoundMonotonicity.pack hint (ν.prod (Measure.pi fun _ : Fin r => μ)) (fun q => IsUnitaryGL q.1) (measurable_fst hcl.measurableSet)
    (Measure.quasiMeasurePreserving_fst.ae hν.2.1) (TranslatedZetaIntegrand hr.le W W') (measurable_TL hr.le W W' hW.1 hW'.1) (differentiable_TL hr.le W W') (continuous_TL hr.le W W' hW.1 hW'.1) (TL_eq_unit_mul_of_re_eq hr.le W W')
    (fun a _ => σ < a) (fun R a b ha => by
      obtain ⟨G, M, hG, h⟩ := hR R a b ((le_max_left _ _).trans_lt ha)
      exact ⟨G, M, hG, fun p B s => h W W' dW dW' p.1 p.2 B s⟩)
  obtain ⟨R1, R2, R3, R4⟩ := EntryBoundMonotonicity.pack hint ((ν.prod (Measure.pi fun _ : Fin r => μ)).prod (muM μ r (n - r - 1))) (fun q => IsUnitaryGL q.1.1) ((measurable_fst.comp measurable_fst) hcl.measurableSet)
    (IwasawaIntegralHolomorphy.ae_prod_prod_unitary_fst_fst μ ν hν) (TranslatedDualZetaIntegrand W W') (measurable_halfPlaneIntegrand W W' hW.1 hW'.1) (differentiable_halfPlaneIntegrand W W') (continuous_halfPlaneIntegrand W W' hW.1 hW'.1) (halfPlaneIntegrand_eq_unimodular_mul_of_re_eq W W')
    (fun _ b => b < -σ) (fun R a b hb => by
      obtain ⟨G, M, hG, h⟩ := hL R a b (hb.trans_le (neg_le_neg (le_max_right _ _)))
      exact ⟨G, M, hG, fun p B s => h W W' dW dW' p.1 p.2 B s⟩)
  have zeq : ∀ y z (s : ℂ), σ < s.re → ze μ ν hr.le (fun g => W (g * y)) (fun h => W' (h * z)) s = ∫ q, TranslatedZetaIntegrand hr.le W W' (y, z) s q ∂(ν.prod (Measure.pi fun _ : Fin r => μ)) := fun y z s hs => by
    rw [integral_prod _ (L1 (y, z) s hs)]; rfl
  have zdq : ∀ y z (s : ℂ), s.re < -σ → zd μ ν (fun g => W (g * y)) (fun h => W' (h * z)) s = ∫ q, TranslatedDualZetaIntegrand W W' (y, z) s q ∂((ν.prod (Measure.pi fun _ : Fin r => μ)).prod (muM μ r (n - r - 1))) := fun y z s hs => by
    rw [integral_prod _ (R1 (y, z) s hs), integral_prod _ (R1 (y, z) s hs).integral_prod_left]
    unfold zd UnipotentQuotientIntegral₄
    simp only [inI_int μ W W' (y, z)]
  refine ⟨σ, fun y z => ⟨fun s₀ hs₀ => ?_, fun s₀ hs₀ => ?_⟩, fun y z s => ⟨fun hs => L1 (y, z) s hs, fun hs => ⟨fun x => hyi 𝕜 μ hμ n r hr W hW x y, ?_⟩⟩, ?_, ?_⟩
  · have hs : σ < s₀.re := hs₀
    refine DifferentiableAt.differentiableWithinAt ((L2 (y, z) s₀ ((s₀.re - σ) / 2) (by linarith) (by show σ < _; linarith)).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with s h using zeq y z s h
  · have hs : s₀.re < -σ := hs₀
    refine DifferentiableAt.differentiableWithinAt ((R2 (y, z) s₀ ((-σ - s₀.re) / 2) (by linarith) (by show _ < -σ; linarith)).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hs] with s h using zdq y z s h
  · have := (R1 (y, z) s hs).integral_prod_left
    unfold INi
    simp only [inI_int μ W W' (y, z)]
    exact this
  · intro a b R ha
    obtain ⟨C1, h1⟩ := L3 a b R ha
    obtain ⟨C2, h2⟩ := R3 (-b) (-a) R (by show -a < -σ; linarith)
    refine ⟨max C1 C2, fun y z s hy hz h3 h4 => ⟨?_, ?_⟩⟩
    · rw [zeq y z s (ha.trans_le h3)]; exact (h1 (y, z) s hy hz h3 h4).trans (le_max_left _ _)
    · rw [zdq y z (-s) (by rw [neg_re]; linarith)]
      exact (h2 (y, z) (-s) hy hz (by rw [neg_re]; linarith) (by rw [neg_re]; linarith)).trans (le_max_right _ _)
  · intro a y₀ z₀ ha δ hδ
    filter_upwards [L4 a (y₀, z₀) ha δ hδ, R4 (-a) (y₀, z₀) (by show -a < -σ; linarith) δ hδ] with p h1 h2 s hs
    have e1 : σ < s.re := by rw [hs]; exact ha
    have e2 : (-s).re < -σ := by rw [neg_re]; linarith
    rw [zeq _ _ s e1, zeq _ _ s e1, zdq _ _ _ e2, zdq _ _ _ e2]
    exact ⟨h1 s hs, h2 (-s) (by rw [neg_re, hs])⟩

end GeneralLinearForms.Proofs₂.ZetaIntegralHalfPlaneHolomorphy
