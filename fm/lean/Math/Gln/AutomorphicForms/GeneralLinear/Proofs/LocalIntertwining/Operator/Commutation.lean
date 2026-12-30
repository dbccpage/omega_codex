import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.WhittakerFunctions
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningCommutation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 →
    IntertwinerMapsPrincipalSeries → St_Nu → IntertwinerWhittakerTestVector → LocalZetaFunction.WhittakerFunctionalExists → LocalZetaFunction.WhittakerFunctionalUniqueLinear → IntertwinerWhittakerCoefficient := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwl _ _ hNi hNu hNt _ _ k _ _ v n c μ _ hM hc
  obtain ⟨d, hd⟩ := hNt k v n c μ hM hc
  refine ⟨d, fun A C a b t F hn h0 ht hF g => ?_⟩
  have key : ∀ (t : v.adicCompletion k) (F : GL (Fin n) (v.adicCompletion k) → ℂ), t ≠ 0 → IsInducedOfLevel v (A ++ a :: b :: C) t F → ∀ y,
      PrincipalSeriesWhittakerFunction v c (NormalisedIntertwiningOperator v μ A.length (a / b) fun x => F (x * y)) 1 = PrincipalSeriesWhittakerFunction v c (NormalisedIntertwiningOperator v μ A.length (a / b) F) y := by
    intro t F ht hF y
    have h1 := hNi k v n μ A C a b t F hM hn h0 ht hF
    rw [h1.2.1 y, ((hwl k v n c _ t _ hc ht h1.1).2.2.2.2.1 y).2 1, one_mul]
  obtain ⟨m, hm⟩ := hNu k v n c (A ++ a :: b :: C) (fun G => PrincipalSeriesWhittakerFunction v c (NormalisedIntertwiningOperator v μ A.length (a / b) G) 1) hc hn h0
    (fun t F F' z ht hF hF' => by
      have h1 := hNi k v n μ A C a b t F hM hn h0 ht hF
      have h2 := hNi k v n μ A C a b t F' hM hn h0 ht hF'
      show PrincipalSeriesWhittakerFunction v c (NormalisedIntertwiningOperator v μ A.length (a / b) (z • F + F')) 1 = _
      rw [h1.2.2 z F' hF', ((hwl k v n c _ t _ hc ht h1.1).2.2.2.2.2.1 _ z h2.1).2]
      rfl)
    (fun t F y ht hF hy => by
      have h1 := hNi k v n μ A C a b t F hM hn h0 ht hF
      show PrincipalSeriesWhittakerFunction v c (NormalisedIntertwiningOperator v μ A.length (a / b) fun x => F (x * y)) 1 = _
      rw [key t F ht hF y]
      have := (hwl k v n c _ t _ hc ht h1.1).2.1 y 1 hy
      rw [mul_one] at this
      exact this)
  obtain ⟨t₀, F₀, ht₀, hF₀, hne, hval⟩ := hd A C a b hn h0
  have hmK : m = (a / b) ^ d * (1 - b / ((q v : ℂ) * a)) := by
    have := hm t₀ F₀ ht₀ hF₀
    rw [hval] at this
    exact (mul_right_cancel₀ hne this).symm
  obtain ⟨⟨t', ht', _, hI⟩, htr⟩ := (hwl k v n c _ t F hc ht hF).2.2.2.2.1 g
  have := hm t' _ ht' hI
  rw [key t F ht hF g, htr 1, one_mul, hmK] at this
  exact this

end GeneralLinearForms.Proofs₂.LocalIntertwiningCommutation
