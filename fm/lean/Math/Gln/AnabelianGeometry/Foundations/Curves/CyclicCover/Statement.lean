import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

def BSplitA_PullHolo : Prop := ∀ (p l : ℕ) (k F E : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
  p.Prime → l.Prime → l ≠ p → IsFunField k F → IsFunField k E → ∀ c : KummerCyclicCover (k := k) (F := F) l E,
  ∀ η : KaehlerDifferential k F, (pull E η ∈ holo k E ↔ η ∈ holo k F)

def BSplitA_Eigen : Prop := ∀ (p l : ℕ) (k F E : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
  p.Prime → l.Prime → l ≠ p → IsFunField k F → IsFunField k E → ∀ c : KummerCyclicCover (k := k) (F := F) l E,
  ∀ ω ∈ holo k E, ∃ θ : KaehlerDifferential k F, pull E θ ∈ holo k E ∧ ω - pull E θ ∈ c.newForms

def BSplitA_Indep : Prop := ∀ (p l : ℕ) (k F E : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
  p.Prime → l.Prime → l ≠ p → IsFunField k F → IsFunField k E → ∀ c : KummerCyclicCover (k := k) (F := F) l E,
  ∀ θ : KaehlerDifferential k F, pull E θ ∈ c.newForms → θ = 0

end G
end PadicSections
