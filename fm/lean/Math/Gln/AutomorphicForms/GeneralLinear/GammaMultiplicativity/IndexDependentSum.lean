import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdeleClassTwists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries

def TorusPointIndexedSumSplit : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n A : ℕ) (βd : List ℂ) (z : Fin A → ℝ) (G : ℕ → ℂ → ℤ), βd.length + A = n →
  ∑ j : Fin n, G j.val (bj v βd z j) = ∑ j : Fin βd.length, G j.val βd[j] + ∑ j : Fin A, G (βd.length + j.val) (((q v) ^ (-z j) : ℝ) : ℂ)

end GeneralLinearForms.GammaMultiplicativity
