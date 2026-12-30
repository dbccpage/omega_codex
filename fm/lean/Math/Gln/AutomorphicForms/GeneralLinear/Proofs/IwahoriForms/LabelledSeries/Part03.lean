import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriLabelledSeriesThird
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : LocalCharactersFiniteUnitary → FiniteOrderCharacterGlobalises → LocalCharactersFromHeckeCharacters := by
  intro hf hg k _ _ _ v ϖ t hL
  obtain ⟨hfin, -⟩ := hf k v ϖ t hL
  refine ⟨hfin, fun ξ => ?_⟩
  haveI := hfin
  have hN : 0 < orderOf ξ := orderOf_pos ξ
  refine hg k v ξ.1 (orderOf ξ) t hN ?_ hL.2.1 ξ.2.2
  have := pow_orderOf_eq_one ξ
  exact congrArg Subtype.val this

end GeneralLinearForms.Proofs₂.IwahoriLabelledSeriesThird
