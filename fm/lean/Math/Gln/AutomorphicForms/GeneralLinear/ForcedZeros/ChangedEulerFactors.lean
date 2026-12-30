import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Statement
import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ForcedZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

variable {k : Type} [Field k] [NumberField k]
def ModifiedEulerFactor (v : Pl k) (z : ℂ) (γ : Sys k) : Pl k → ℂ → ℂ := fun w Y => if w = v then 1 - z * Y else eulerFactorPolynomial (γ w) Y
def ConjugateFormRay : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (c : k) (f : Form k) α, ClassHasWhittakerRay v c f α →
  ∃ g : Form k, g.n = f.n ∧ (∀ w a, Sat w f.φ a → Sat w g.φ (a.map conj)) ∧ ClassHasWhittakerRay v (-c) g (conj α)

end GeneralLinearForms.ForcedZeros
