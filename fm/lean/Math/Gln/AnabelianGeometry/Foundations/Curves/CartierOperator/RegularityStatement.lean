import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def ComponentRegularIffOrderBound : Prop :=
  ∀ (p l a : ℕ) (k F E₁ E : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field E₁] [Algebra k E₁] [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E]
    [Algebra E₁ E] [IsScalarTower k E₁ E], p.Prime → p ≠ 2 → l.Prime → l ≠ p → p < l ^ a →
    IsFunField k F → IsFunField k E₁ → IsFunField k E →
    ∀ c : KummerCyclicCover (k := k) (F := E₁) l E, Algebra.adjoin F {c.f} = ⊤ →
    ∀ f : F, c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f →
    Module.finrank F E₁ = l ^ (a - 1) →
    ∀ A B D : HDiv k F, IsReducedPair A B → IsDivOf k F f (A - B + ((l ^ a : ℕ) : ℤ) • D) →
    ∀ Df : HDiv k F, IsDivOf k F f Df →
    ∀ (θ : KaehlerDifferential k F) (Z : HDiv k F), FormDivIs θ Z →
    ∀ j : ℕ, j < l ^ a → ∀ g : F, g ≠ 0 →
      (c.y ^ j • pull E (pull E₁ (g • θ)) ∈ holo k E ↔
        ∀ V : HPlace k F, 0 ≤ ((l ^ a : ℕ) : ℤ) * (PadicSections.V.PlaceOrder₂ V g + Z V) + (j : ℤ) * Df V +
          (((l ^ a : ℕ) : ℤ) - 1))

end G
end PadicSections

end
