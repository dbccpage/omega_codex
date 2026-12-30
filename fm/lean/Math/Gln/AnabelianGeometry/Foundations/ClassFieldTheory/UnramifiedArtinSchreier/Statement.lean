import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartDescent.Statements
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def ArtinSchreierClassesConstClosure : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  (∃ x0 : B.HPlace ka K, x0.deg = 1) →
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    ∃ V : AddSubgroup (constantExtensionSubfield p K), (V : Set (constantExtensionSubfield p K)).Finite ∧
      Nat.card (B.Pic0Tors (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) p) ≤ Nat.card V ∧
      (∀ a ∈ V, ∀ z : constantExtensionSubfield p K, z ^ p - z = a → a = 0) ∧
      ∀ a ∈ V, ∀ P : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K), ∃ b : constantExtensionSubfield p K, a - (b ^ p - b) ∈ P.1

end FunctionFieldLFunctionRoots
end G
end PadicSections
