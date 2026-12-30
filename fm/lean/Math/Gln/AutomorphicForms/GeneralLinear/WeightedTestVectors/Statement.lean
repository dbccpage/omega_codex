import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions
import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders
import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.WeightedTestVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

def WeightedArchimedeanTestVectors : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m n : ℕ) (X : Dat k k) (h : m < n) (V : Submodule ℂ (AdelicBoundedContinuous k n))
  (φ : AdelicBoundedContinuous k n) (ε : ℝ), 0 < m → 0 < ε → IsClosed (V : Set (AdelicBoundedContinuous k n)) → (∀ w ∈ V, IsInvariantRationalUnipotentFromRow n w ∧ ∀ y, RightTranslationOperator₂ (jE y) w ∈ V) → φ ∈ V → IsSmoothVector₃ φ →
  ∃ v, IsSmoothTestVectorFamily X h.le V φ ε v ∧ ∀ ρ : (Fin m → EE k) → ℂ, ContDiff ℝ ∞ ρ → ∃ w ∈ V, IsSmoothVector₃ w ∧ ∀ p < m, ∀ (g : GL (Fin m) (EE k)) y,
    glInfiniteComponent y = 1 → co X.c p w (X.j h.le (jE g) * y) = ρ (lastRow₄ g) * co X.c p (v (lastRow₄ g)) (X.j h.le (jE g) * y)

end GeneralLinearForms.WeightedTestVectors
