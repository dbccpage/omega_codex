import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.EulerProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.Data
import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.FourierTransformRelation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyGodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.GodementJacquetMeasurability GeneralLinearForms.Proofs₂.GodementJacquetConvergence GeneralLinearForms.Proofs₂.GodementJacquetComparison
open GeneralLinearForms.Proofs₂.GodementJacquetFunctionalEquation GeneralLinearForms.Proofs₂.GodementJacquetDeepTwist₂ GeneralLinearForms.Proofs₂.PoissonZetaStripBound
open GeneralLinearForms.ArchimedeanModels (tE RDe)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_dif → GodementJacquet.AdicCompletionProperMeasure → MatrixZetaIntegrals.St_T → LocalZetaFunction.DeeplyRamifiedTwistTransform → LocalZetaFunction.SchwartzBruhatProductMajorant → LocalZetaFunction.SchwartzBruhatProductContinuous → LocalZetaFunction.AuxiliaryIntegralProperty → LocalZetaFunction.TransformOfTestFunctionIsTest → ArchimedeanModels.GlobalGodementJacquetContinuation → ArchimedeanModels.AdelicFourierTransformOfProduct → ArchimedeanModels.GlobalZetaIntegralFactorisation → ArchimedeanModels.DualZetaIntegralFactorisation → CayleyRelation.GodementJacquetTestFunction := by
  intro hbas hdif hlcF hT hdpT hsbM hsbC hintg hfvT hgzB hftC hgjR0 hgjL0 k _ _ _ n M₀ T M a φ hn hEx vec
  have hMd := vec.lev.1
  choose μ' hμ' using fun u : Pl k => (hlcF k u).2.1
  obtain ⟨D, hD⟩ := hdif k
  choose ω hω using vec.cen
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 ((eventually_norm_pow_mul_lt (hbas k) M₀ T hEx M fun l => ‖pv l D.val‖).and (eventually_norm_pow_mul_lt (hbas k) M₀ T hEx M fun _ => 1))
  refine ⟨max j₁ 1, fun j hj χ hχ => ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
  obtain ⟨ha, hb⟩ := hj₁ j (le_trans (le_max_left _ _) hj)
  obtain ⟨N, a', χ', hDp, hch, hN⟩ := hT k M₀ j T χ hEx (by omega) hχ
  have hTl : ∀ l ∈ T, ‖pv l M.val‖ ≤ 1 := fun l _ => hMd.2.1 l
  have hND : ∀ l ∈ T, ‖pv l (N * D).val‖ < ‖pv l M.val‖ := fun l hl => by
    rw [Units.val_mul, map_mul, norm_mul, hN l hl, norm_pow]; exact ha l hl
  have hN1 : ∀ l ∈ T, ‖pv l N.val‖ < ‖pv l M.val‖ := fun l hl => by
    have := hb l hl
    rw [mul_one] at this
    rw [hN l hl, norm_pow]; exact this
  have hdp := fun l (hl : l ∈ T) => by
    haveI := hμ' l
    exact hdpT k l n (μ' l) T N a' D M χ' hl hDp hD ((hND l hl).trans_le (hTl l hl)) ((hN1 l hl).trans_le (hTl l hl)) (hND l hl).le
  have tw : UnitaryTwistSeveralPlaces ∅ T M N μ' n χ' (DeepCharacters.dc χ) (DeepCharacters.dc χ) :=
    ⟨hDp.ch, ⟨Finset.disjoint_empty_left T, exNe M₀ T hEx⟩, fun u hu => absurd hu (Finset.notMem_empty u), tr0 (hbas k) T N a' χ' hDp, fun u hu => hch u fun hh => hu (Finset.mem_union_right _ hh), fun l hl => ⟨(hN1 l hl).le, hTl l hl⟩, fun l hl => (hdp l hl).1, fun l hl => (hdp l hl).2⟩
  obtain ⟨c₁, d, hc₁, hdinf, hdP, -, hΦ⟩ := hftC k n D T μ' hD hμ'
  obtain ⟨κ, hκ, hR⟩ := hgjR0 k n μ' T M N χ' (DeepCharacters.dc χ) (DeepCharacters.dc χ) hn tw
  obtain ⟨cL, b₁, hL⟩ := hgjL0 k n μ' T M N χ' (DeepCharacters.dc χ) (DeepCharacters.dc χ) ω d hn hμ' tw hdinf hdP
  have he1 : ∀ u ∉ T, ‖(DeepCharacters.dc χ u : ℂ)‖ = 1 := fun u hu => chn tw.ch (hch u hu)
  refine ⟨he1, μ', κ, b₁, c₁ * cL, hκ, fun b hbs hbc => ?_⟩
  obtain ⟨Z, bZ, hZ⟩ := core hintg hsbM hsbC hfvT hgzB μ' hμ' T M N χ' (DeepCharacters.dc χ) (DeepCharacters.dc χ) hn tw c₁ d hdinf hdP hΦ κ hR ω cL b₁ hL a φ vec (fun z y => (hω z).2 y) b hbs hbc
  refine ⟨Z, bZ, fun s hs => ⟨fun L hL' => (hZ s hs).1 L hL', fun L' hL' => ?_⟩⟩
  rw [(hZ s hs).2 L' hL']
  ring

end GeneralLinearForms.Proofs₂.CayleyGodementJacquet
