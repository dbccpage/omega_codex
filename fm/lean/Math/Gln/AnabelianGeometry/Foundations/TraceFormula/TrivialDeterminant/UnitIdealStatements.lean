import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def RegularFunctionsSeparatePlaces : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (S : HDiv k F) (V0 : HPlace k F), S V0 ≠ 0 → ∀ P P' : HPlace k F, S P = 0 → S P' = 0 →
      P ≠ P' → ∃ y ∈ regularOffSubalgebra S, P'.1.valuation y < 1 ∧ ¬ P.1.valuation y < 1

def MaximalIdealCentredAtPlace : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ S : HDiv k F, S ≠ 0 → ∀ m : Ideal (regularOffSubalgebra S).toSubring, m.IsMaximal →
      ∃ P : HPlace k F, S P = 0 ∧ ∀ r ∈ m, P.1.valuation (r : F) < 1

end G
end PadicSections
