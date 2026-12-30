import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.ChoiceOfNetReduction

namespace PadicSections
namespace G

open PadicSections.B

variable (k F : Type) [Field k] [Field F] [Algebra k F]

def TangentReducesToDualPoint (p : ℕ) : Prop := ∀ (y g : F) (Z B0 W : HDiv k F) (δ : Derivation k F F),
  NetChoiceHypotheses k F p y Z B0 → IsGoodNetChoice y g B0 W → δ y = 1 →
  ∀ x t, IsTangentMember y g (B0 + W) x t → ∃ μ : F, ∀ i : Fin 3,
    x.1.valuation (μ * (![-(g - y * δ g), -(δ g), 1] : Fin 3 → F) i - algebraMap k F (t i)) < 1

end G
end PadicSections
