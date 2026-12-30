import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameRelation.Reduction

noncomputable section

namespace PadicSections
namespace G

def ConstantCharacterHasKummerGenerator : Prop :=
  ∀ (p : ℕ) (E : Type) [Field E] (ψ : HE.GK E → HE.Cl E),
    (∀ g h, IsTrivialOnConstants p g → IsTrivialOnConstants p h → ψ (g * h) = ψ g * ψ h) →
    (∀ g, IsTrivialOnConstants p g → ψ g ≠ 0) →
    (∀ g, IsTrivialOnConstants p g → ψ g ∈ HE.kSet (K := E) p) →
    (∃ N : Subgroup (HE.GK E), IsOpen (N : Set (HE.GK E)) ∧ ∀ g ∈ N, ψ g = 1) →
    ∃ v : HE.Cl E, v ≠ 0 ∧ ∀ g, IsTrivialOnConstants p g → g v = ψ g * v

end G
end PadicSections
