import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def ArtinSchreierPlaces : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (f : k[X]),
    0 < f.natDegree → ¬ p ∣ f.natDegree →
  ∀ (Y : Type) [Field Y] [Algebra k Y] (z y : Y), Transcendental k z →
    y ^ p - y = aeval z f →
    (∀ a : Y, a ∈ IntermediateField.adjoin k ({z, y} : Set Y)) →
    (∀ a b : k, b ^ p - b = f.eval a → ∃! V : B.HPlace k Y,
        V.1.valuation (z - algebraMap k Y a) < 1 ∧ V.1.valuation (y - algebraMap k Y b) < 1) ∧
    (∀ V : B.HPlace k Y, z ∈ V.1 → ∃ a b : k, b ^ p - b = f.eval a ∧
        V.1.valuation (z - algebraMap k Y a) < 1 ∧ V.1.valuation (y - algebraMap k Y b) < 1) ∧
    (∃! V : B.HPlace k Y, z ∉ V.1)

end G
end PadicSections
