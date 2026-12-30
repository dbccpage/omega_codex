import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

namespace PadicSections
namespace G
namespace HR

def deckSurjectionBijective : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n →
  ∀ (k₁ k₂ : Type) [Field k₁] [IsAlgClosed k₁] [Field k₂] [IsAlgClosed k₂],
    (l : k₁) ≠ 0 → (l : k₂) ≠ 0 → PadicSections.V.IsAlgebraicOverFiniteField k₂ →
  ∀ (a : Fin n → Option k₁) (a' : Fin n → Option k₂), PtNorm a → PtNorm a' →
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F],
    Nonempty (MarkedLineGaloisGroup l a' ≃ₜ* F) →
  ∀ f : MarkedLineGaloisGroup l a →* F, Continuous f → Function.Surjective f → Function.Bijective f

end HR
end G
end PadicSections
