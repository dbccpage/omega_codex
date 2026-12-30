import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Statements

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def DegreeOnePlaceDiscrete : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] (FL : Type u) [Field FL] [Algebra L FL],
    IsFunField L FL → ∀ P : HPlace L FL, P.deg = 1 →
      ∃ t : FL, IsUnif P t ∧ ∀ f : FL, f ≠ 0 → ∃ k : ℤ, P.1.valuation f = P.1.valuation t ^ k

def ExistsSinglePoleFunction : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] (FL : Type u) [Field FL] [Algebra L FL],
    IsFunField L FL → ∀ P : HPlace L FL, P.deg = 1 →
      ∃ x : FL, (∀ V : HPlace L FL, V ≠ P → x ∈ V.1) ∧ x ∉ P.1

def RegularEverywhereConstant : Prop :=
  ∀ (L : Type u) [Field L] (FL : Type u) [Field FL] [Algebra L FL], IsFunField L FL →
    ∀ f : FL, (∀ V : HPlace L FL, f ∈ V.1) → f ∈ Set.range (algebraMap L FL)

def AlgebraicOverTranscendental : Prop :=
  ∀ (L : Type u) [Field L] (FL : Type u) [Field FL] [Algebra L FL], IsFunField L FL →
    ∀ x : FL, Transcendental L x → Algebra.IsAlgebraic (IntermediateField.adjoin L {x}) FL

end V
end PadicSections
