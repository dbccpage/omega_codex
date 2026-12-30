import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def ArtinSchreierDegreeGenus : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (M : ℕ), 0 < M → ¬ p ∣ M →
  ∀ (t : K) (Y : Type) [Field Y] [Algebra K Y] (z y : Y), Transcendental K z →
    y ^ p - y = z ^ (2 * M) + algebraMap K Y t * z ^ M →
    (∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) →
    IsFunField K Y ∧ Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = p ∧
      IsGenus K Y (((p - 1) * (2 * M - 1) / 2 : ℕ) : ℤ)

end G
end PadicSections
