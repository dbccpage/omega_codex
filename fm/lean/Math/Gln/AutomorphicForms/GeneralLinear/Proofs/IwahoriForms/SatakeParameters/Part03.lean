import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriSatakeThird
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : NumberFieldPlaces.St_q1 → SatakeUniqueness.SatakeParametersUnique₂ → RationalZetaIntegralClassInvariance := by
  intro hq hsatU k _ _ _ v f g o hS hG
  haveI := (hq k).2.1
  obtain ⟨w, a, h1, h2⟩ := hS.exists
  have hn : f.n = g.n := by rw [← h1.1, h2.1]
  obtain ⟨n, pos, φf, hf⟩ := f
  obtain ⟨n', pos', φg, hg⟩ := g
  simp only at hn
  subst hn
  intro μ _
  obtain ⟨P, Q, hP, hQ, ho, hall⟩ := hG μ
  refine ⟨P, Q, hP, hQ, ho, fun φ hφ => hall φ ?_⟩
  obtain ⟨hc, hSg, hM⟩ := hφ
  refine ⟨hc, ?_, hM⟩
  filter_upwards [hS, hSg] with u ⟨a, x1, x2⟩ ⟨a', x3, x4⟩
  have : a = a' := hsatU k ⟨n, pos', φg, hg⟩ u a a' x2 x3
  exact ⟨a, x1, this ▸ x4⟩

end GeneralLinearForms.Proofs₂.IwahoriSatakeThird
