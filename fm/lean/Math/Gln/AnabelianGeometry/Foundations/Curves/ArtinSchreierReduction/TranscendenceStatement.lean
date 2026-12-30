import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def TranscendenceAndConstantTransfer : Prop :=
  (∀ (p : ℕ), 1 < p → ∀ (K Y : Type) [Field K] [Field Y] [Algebra K Y] (M : ℕ) (c : K) (z y : Y),
    IsFunField K Y → y ^ p - y = z ^ (2 * M) + algebraMap K Y c * z ^ M →
    (∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) → Transcendental K z) ∧
  ∀ (k L Y₀ : Type) [Field k] [Field L] [Field Y₀] [Algebra L Y₀] (e : k ≃+* L) (z₀ y₀ : Y₀),
    letI : Algebra k Y₀ := ((algebraMap L Y₀).comp e.toRingHom).toAlgebra
    (Transcendental L z₀ → Transcendental k z₀) ∧
    ((∀ a : Y₀, a ∈ IntermediateField.adjoin L ({z₀, y₀} : Set Y₀)) →
      ∀ a : Y₀, a ∈ IntermediateField.adjoin k ({z₀, y₀} : Set Y₀))

end G
end PadicSections
