import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

def FrobeniusExistsAtValuationRing : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → p.Prime → ∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ →
      ∃ g : HE.GK K, ∃ n, HE.Fr p g s n

end G
end PadicSections

end
