import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace HR

def constantAutLiftsToTower : Prop :=
  ∀ (k' : Type) [Field k'] [IsAlgClosed k'] (l n : ℕ) (a : Fin n → Option k') (si : k' ≃+* k'),
    (∀ i, Option.map si (a i) = a i) →
    ∃ ph : MarkedLineTower l a ≃+* MarkedLineTower l a, FixesLineCoordinate l a ph ∧ ∀ c : k', ph (cM l a c) = cM l a (si c)

end HR
end G
end PadicSections
