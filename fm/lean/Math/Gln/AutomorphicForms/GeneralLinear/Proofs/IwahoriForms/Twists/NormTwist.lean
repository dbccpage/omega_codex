import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriNormTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : NumberFieldPlaces.St_q1 → TwistPreservesRank := by
  intro hq k _ _ f f' θ hTw
  haveI := (hq k).2.1
  obtain ⟨u, a, e, h1, -, h2⟩ := hTw.exists
  rw [← h2.1, Multiset.card_map, h1.1]

end GeneralLinearForms.Proofs₂.IwahoriNormTwist
