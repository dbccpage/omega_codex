import Mathlib

namespace PadicSections
namespace G

def NotUnionOfLargeIndexSubgroups : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (d : ℕ) (H : Fin d → Subgroup G),
    (∀ i, d < (H i).index) → ∃ g : G, ∀ i, g ∉ H i

end G
end PadicSections
