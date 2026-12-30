import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.OddCharacteristicHypothesis

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

def SaCoreField (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  IsAlgClosed k ∧ CharP k p ∧ PadicSections.G.PicHyp k F ∧ IsFunField k F

def ReducedPolesTransfer (p l n : ℕ) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F'),
    p.Prime → p ≠ 2 → l.Prime → l ≠ p → (∃ a : ℕ, n = l ^ a) → p < n →
    SaCoreField p k F → SaCoreField p k' F' → TIn p l n be mp →
    ∀ (y : F) (Z B₀ : HDiv k F), IsDivOf k F y (Z - B₀) → 0 ≤ Z →
      (∀ V, Z V = 0 ∨ B₀ V = 0) → (∀ V, B₀ V = 0 ∨ B₀ V = 1) → B₀ ≠ 0 →
      ∃ c c' : k, c ≠ c' ∧ ∃ D : HDiv k F,
        IsDivOf k F ((y - algebraMap k F c) / (y - algebraMap k F c')) D ∧ divisorEquivOfPlaceEquiv be D ∈ Prin k' F'

end G
end PadicSections

end
