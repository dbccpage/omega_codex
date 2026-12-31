import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G
namespace LevelZeroFiniteness

open FrattiniFrame LabelledGroupData

def Fin0Leaf : Prop :=
  ∀ F : Fam, FamHyp F ∧ F.p.Prime → (Nonempty F.I → Finite F.Q) ∧ ∀ j s : ℕ, ∃ N R : ℕ, ∀ o : MarkedFamilyMember F, o.s = s →
    Finite (objectDatum F j o).Gp ∧ Nat.card (objectDatum F j o).Gp ≤ N ∧ ∀ H, (objectDatum F j o).rk H ≤ R

end LevelZeroFiniteness
end G
end PadicSections
