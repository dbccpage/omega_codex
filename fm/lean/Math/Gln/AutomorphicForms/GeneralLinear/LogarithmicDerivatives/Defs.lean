import Gln.AutomorphicForms.GeneralLinear.Background.PairContinuationPole
import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions
import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders

open Filter Complex Set Metric
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.LogDerivativeDefs
open GeneralLinearForms.DirichletMeans

def nl (H : ℂ → ℂ) (u : ℝ) (m : ℕ) (s : ℂ) : ℂ := m / (s - 1 - u * I) - logDeriv H s
def Ser {ι : Type} (Q : ι → ℝ) (f : ι → ℂ) (F : ℂ → ℂ) : Prop := ∀ s : ℂ, 1 < s.re → HasSum (fun p => f p * (Q p : ℂ) ^ (-s)) (F s)

end GeneralLinearForms.LogDerivativeDefs
