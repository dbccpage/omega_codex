import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGoodReduction.FibreStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def KloostermanCurveDegreeGenus : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 2] (a : K), a ≠ 0 →
  ∀ (Y : Type) [Field Y] [Algebra K Y] (z y : Y), Transcendental K z →
    y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21 →
    (∀ b : Y, b ∈ IntermediateField.adjoin K ({z, y} : Set Y)) →
    IsFunField K Y ∧ Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = 2 ∧
      IsGenus K Y (21 : ℤ)

end G
end PadicSections
