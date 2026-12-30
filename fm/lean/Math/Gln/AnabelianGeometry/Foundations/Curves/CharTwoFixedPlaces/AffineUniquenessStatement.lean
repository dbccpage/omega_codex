import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

def KloostermanAffinePlaceUnique : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (N : ℕ), Odd N → ∀ c : k, c ≠ 0 →
  ∀ (Y : Type) [Field Y] [Algebra k Y] (z y : Y), Transcendental k z →
    y ^ 2 + y = z ^ N + (algebraMap k Y c / z) ^ N →
    (∀ a : Y, a ∈ IntermediateField.adjoin k ({z, y} : Set Y)) →
    ∀ a b : k, a ≠ 0 → b ^ 2 + b = a ^ N + (c / a) ^ N → ∀ V W : B.HPlace k Y,
      V.1.valuation (z - algebraMap k Y a) < 1 → V.1.valuation (y - algebraMap k Y b) < 1 →
      W.1.valuation (z - algebraMap k Y a) < 1 → W.1.valuation (y - algebraMap k Y b) < 1 → V = W

end G
end PadicSections
