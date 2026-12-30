import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ScalarTranslation
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriConjugateClass
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : SatakeUniqueness.SatakeParametersUnique₂ → ConjugateIsCuspForm → ConjugateSatakeParameters → ConjugationMapsClassToClass := by
  intro hsatU hbarF hbarS k _ _ n pos φ₀ φ₁ h₀ h₁ φ hpar hCl
  obtain ⟨hc, hS, M, hMd, hLev⟩ := hCl
  refine ⟨hbarF k n φ hc, ?_, M, hMd, fun y g hy => congrArg (starRingEnd ℂ) (hLev y g hy)⟩
  filter_upwards [hpar, hS] with u ⟨a, x1, x2⟩ ⟨a', x3, x4⟩
  have : a = a' := hsatU k ⟨n, pos, φ₀, h₀⟩ u a a' x1 x3
  exact ⟨_, x2, (hbarS k u n φ).1 a (this ▸ x4)⟩

end GeneralLinearForms.Proofs₂.IwahoriConjugateClass
