import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedFirstRow

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstRowAllCharacters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : St_row → RamifiedFirstRowMonomialFactor → FirstRowFactorAnyCharacter := by
  intro hrow hrowX k _ _ v μ _ ϖ t x m t' hLab hx ht' hlt
  by_cases h1 : x.1 = 1
  · filter_upwards [hrow k v μ m x.2 t' hx ht' hlt] with R ⟨C, a, hC, h⟩
    refine ⟨C, a, hC, fun f hL hf => ?_⟩
    have e : characterInvGammaFactor v (1 : CharactersOfLevelTrivialAt v ϖ t) x = invGammaLaurentSeries (q v) x.2 := by unfold characterInvGammaFactor; rw [if_pos h1]
    rw [e]
    refine h f hL fun r τ g => ?_
    rw [hf r τ g, h1]
    simp [cx]
  · filter_upwards [hrowX k v μ ϖ t x.1 m x.2 t' hLab h1 hx ht' hlt] with R ⟨C, a, hC, h⟩
    refine ⟨C, a, hC, fun f hL hf => ?_⟩
    have e : characterInvGammaFactor v (1 : CharactersOfLevelTrivialAt v ϖ t) x = 1 := by unfold characterInvGammaFactor; rw [if_neg h1]
    rw [e, mul_one]
    exact h f hL hf

end GeneralLinearForms.Proofs₂.FirstRowAllCharacters
