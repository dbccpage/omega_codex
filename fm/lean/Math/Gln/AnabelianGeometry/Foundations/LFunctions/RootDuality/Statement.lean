import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def TraceClassFunctionApproximation : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (K : Type) [Field K] (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK K →* (EllAdicAlgClosure l)ˣ), GaloisRepHypotheses p j W s →
  ∀ k : ℕ, ∃ (N : Subgroup (HE.GK K)) (_ : N.Normal) (_ : Fintype (HE.GK K ⧸ N)),
    IsOpen (N : Set (HE.GK K)) ∧
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) ∧
    IsPGroup l (HE.GK K ⧸ N) ∧
    ∃ φ : HE.GK K ⧸ N → PadicAlgCl l, (∀ a b, φ (b * a * b⁻¹) = φ a) ∧
      ∀ g, ‖y0 j W s g - φ (QuotientGroup.mk g)‖ ≤ ‖(l : PadicAlgCl l)‖ ^ k

def UnitHasPowerNearOne : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (b : PadicAlgCl l), ‖b‖ = 1 → ∃ r : ℕ, 0 < r ∧ ‖b ^ r - 1‖ < 1

end FunctionFieldLFunctionRoots
end G
end PadicSections
