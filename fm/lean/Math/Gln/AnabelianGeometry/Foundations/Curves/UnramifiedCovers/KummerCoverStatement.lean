import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Statement

namespace PadicSections
namespace G
namespace KummerCoverUnramified

open B V K UnramifiedGaloisCover

def KummerExtensionIsUnramified : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'], IsFunField k F → FiniteDimensional F F' →
    IsGalois F F' → ∀ n : ℕ, 1 ≤ n → (n : k) ≠ 0 → ∀ S : Finset F',
    IntermediateField.adjoin F (S : Set F') = ⊤ →
    (∀ r ∈ S, ∃ (f : F) (D : HDiv k F), f ≠ 0 ∧ IsDivOf k F f (n • D) ∧
      r ^ n = algebraMap F F' f) →
    Nonempty (UnramifiedGaloisCover₂ k F F')

end KummerCoverUnramified
end G
end PadicSections
