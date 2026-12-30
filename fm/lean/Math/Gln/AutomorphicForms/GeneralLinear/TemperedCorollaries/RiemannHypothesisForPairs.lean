import Gln.AutomorphicForms.GeneralLinear.Background.TemperednessCorollaries
import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.TemperedCorollaries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

def RiemannHypothesisForPairs : Prop := ∀ (k : Type) [Field k] [NumberField k], (∀ S : Finset (Pl k), ProductsExactOff S) → (∀ (f : Form k) v a, Sat v f.φ a → ∀ z ∈ a, ‖z‖ = 1) → RiemannHypothesisCuspForms k → RiemannHypothesisForPairs₂ k
def SphericalComplexParameterBound : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (τ : K →+* ℂ) (f : Form K) (l : Multiset ℂ), Eigen f → UnitaryFixed.IsUnitaryFixedAt τ f → RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → ∀ z ∈ l, |z.re| < 1 / 2
def St_Cor : Prop := LastCor

end GeneralLinearForms.TemperedCorollaries
