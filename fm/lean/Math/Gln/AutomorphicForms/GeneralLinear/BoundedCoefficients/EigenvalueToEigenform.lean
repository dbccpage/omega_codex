import Gln.AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.BoundedCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

def UEigenvalueOnEigenform : Prop := ∀ (k : Type) [Field k] [NumberField k] (f : Form k) (v : Pl k) (i : ℕ) (c : ℂ), IsUOperatorEigenfunction v i f.φ c → ∃ g : Form k, g.n = f.n ∧ Eigen g ∧ IsUOperatorEigenfunction v i g.φ c

end GeneralLinearForms.BoundedCoefficients
