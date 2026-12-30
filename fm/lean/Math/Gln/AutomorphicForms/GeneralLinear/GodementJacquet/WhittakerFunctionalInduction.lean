import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.BigBruhatCell

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def WhittakerFunctionalPartialInductionStep : Prop := ∀ (n l : ℕ) c T F, Bd c → 0 < l → l < n → Bump l F → Inv (SmoothRealPrincipalSeries n c) (l + 1) T →
  (∀ f ∈ SmoothRealPrincipalSeries n c, ∀ f' ∈ SmoothRealPrincipalSeries n c, ∀ a : ℂ, osc l F (T (a • f + f')) = a • osc l F (T f) + osc l F (T f')) ∧
  (∀ f y g, osc l F (T fun x => f (x * y)) g = osc l F (T f) (g * y)) ∧
  (∃ r M, ∀ N, ∃ A, ∀ f ∈ SmoothRealPrincipalSeries n c, HasUniformModerateGrowth₂ r (osc l F (T f)) ∧ ∀ B, HasOrthogonalDerivativeBound (N + M) f B → HasDerivativeGrowthBound r N (A * B) (osc l F (T f))) ∧
  ∀ f ∈ SmoothRealPrincipalSeries n c, Eqz l (osc l F (T f))

end GeneralLinearForms.GodementJacquet
