import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.GaloisCoverDefs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

def StableSeparableCoverFiniteGalois : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (N : Subfield (Cl K)) (hN : constantExtensionSubfield p K ≤ N) (T : Set (Cl K)), T.Finite →
    (∀ t ∈ T, IsSeparable K t) →
    N = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T) →
    (∀ s : GK K, ∀ z ∈ N, s z ∈ N) →
    letI := characterCoverAlgebra hN
    FiniteDimensional (constantExtensionSubfield p K) N ∧ IsGalois (constantExtensionSubfield p K) N ∧
      ∀ τ : N ≃ₐ[constantExtensionSubfield p K] N, ∃ s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), ∀ z : N, ((τ z : N) : Cl K) = s (z : Cl K)

end FunctionFieldLFunctionRoots
end G
end PadicSections
