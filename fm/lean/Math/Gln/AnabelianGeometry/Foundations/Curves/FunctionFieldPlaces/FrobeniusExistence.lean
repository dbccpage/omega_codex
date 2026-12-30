import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusElementExistence₂

def Stmt : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka Dd : Type) [Field ka] [Finite ka] [CharP ka p] [Field Dd]
    [Algebra ka Dd], B.IsFunField ka Dd → ∀ s : ValuationSubring Dd, s ≠ ⊤ →
      ∃ w : ValuationSubring (HE.Cl Dd), w ≠ ⊤ ∧ HE.below w = s ∧ ∃ g, HE.FrobAt g w

end FrobeniusElementExistence₂
end G
end PadicSections
