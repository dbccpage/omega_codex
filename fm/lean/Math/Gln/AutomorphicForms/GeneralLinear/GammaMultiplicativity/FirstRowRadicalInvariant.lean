import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FirstRowUnfolding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms

def FirstRowOperatorRadicalInvariant : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) (t : v.adicCompletion k), t ≠ 0 → ‖t‖ < 1 →
  ∀ᶠ R : ℝ in atTop, ∃ c₁ : ℂ, c₁ ≠ 0 ∧ ∀ f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ, HasLevelAlong v (MonoidHom.id _) t f →
    (∀ (x : Blk (m + 1) 1 → v.adicCompletion k) g, f (uni x * g) = f g) →
    ∀ e : ℤ, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (m + 1) R)) f 1 = c₁ * ∫ p, FirstRowUnfoldedIntegrand v m R f e p ∂(μ.prod (muM μ m m))

end GeneralLinearForms.GammaMultiplicativity
