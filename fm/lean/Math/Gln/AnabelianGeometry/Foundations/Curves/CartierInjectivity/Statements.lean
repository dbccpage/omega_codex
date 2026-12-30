import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PRank.Cartier
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

def CartierKernelSquares : Prop := ∀ (l : ℕ) (k F E : Type) [Field k] [IsAlgClosed k] [CharP k 2]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
  l.Prime → l ≠ 2 → IsFunField k F → IsFunField k E → Module.finrank F E = l →
  ∀ CE : KaehlerDifferential k E →+ KaehlerDifferential k E, IsCartier 2 CE →
  ∀ t : F, dd (k := k) t ≠ 0 →
    ∀ ω, CE ω = 0 ↔ ∃ w : E, ω = w ^ 2 • pull E (dd (k := k) t)

def SquareMulFormNeZero : Prop := ∀ (l : ℕ) (k F E : Type) [Field k] [IsAlgClosed k] [CharP k 2]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
  l.Prime → l ≠ 2 → IsFunField k F → IsFunField k E → Module.finrank F E = l →
  ∀ t : F, dd (k := k) t ≠ 0 → ∀ w : E, w ≠ 0 → w ^ 2 • pull E (dd (k := k) t) ≠ 0

def FormNeZeroOfDivisor : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ (t : F) (Z : HDiv k F), FormDivIs (dd (k := k) t) Z → dd (k := k) t ≠ 0

def KummerPowerBasisCoordinates : Prop := ∀ (l : ℕ) (k F E : Type) [Field k] [IsAlgClosed k] [CharP k 2]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
  l.Prime → l ≠ 2 → IsFunField k F → IsFunField k E → ∀ c : KummerCyclicCover (k := k) (F := F) l E,
  ∀ w : E, ∃ u : ℕ → F, w = ∑ j ∈ Finset.range l, algebraMap F E (u j) * c.y ^ j

def NewFormIffZeroComponent : Prop := ∀ (l : ℕ) (k F E : Type) [Field k] [IsAlgClosed k] [CharP k 2]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
  l.Prime → l ≠ 2 → IsFunField k F → IsFunField k E → ∀ c : KummerCyclicCover (k := k) (F := F) l E,
  ∀ t : F, dd (k := k) t ≠ 0 → ∀ (r : ℕ → ℕ) (G : ℕ → F), (∀ j < l, r j < l) →
    Set.InjOn r (Finset.range l : Set ℕ) →
    ((∑ j ∈ Finset.range l, c.y ^ r j • pull E (G j • dd (k := k) t)) ∈ c.newForms ↔
      ∀ j < l, r j = 0 → G j = 0)

def RegularFormComponents : Prop := ∀ (l : ℕ) (k F E : Type) [Field k] [IsAlgClosed k] [CharP k 2]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
  l.Prime → l ≠ 2 → IsFunField k F → IsFunField k E → ∀ c : KummerCyclicCover (k := k) (F := F) l E,
  ∀ t : F, ∀ (r : ℕ → ℕ) (G : ℕ → F), (∀ j < l, r j < l) →
    Set.InjOn r (Finset.range l : Set ℕ) →
    (∑ j ∈ Finset.range l, c.y ^ r j • pull E (G j • dd (k := k) t)) ∈ holo k E →
    ∀ j < l, c.y ^ r j • pull E (G j • dd (k := k) t) ∈ holo k E

def ComponentRegularOfOrder : Prop := ∀ (l : ℕ) (k F E : Type) [Field k] [IsAlgClosed k] [CharP k 2]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
  l.Prime → l ≠ 2 → IsFunField k F → IsFunField k E → ∀ c : KummerCyclicCover (k := k) (F := F) l E,
  ∀ (t : F) (BB Df : HDiv k F), FormDivIs (dd (k := k) t) (2 • BB) → IsDivOf k F c.f Df →
  ∀ i : ℕ, i < l → ∀ g : F, g ≠ 0 →
    (∀ V : HPlace k F, 0 ≤ (l : ℤ) * (PadicSections.V.PlaceOrder₂ V g + 2 * BB V) + i * Df V + ((l : ℤ) - 1)) →
    c.y ^ i • pull E (g • dd (k := k) t) ∈ holo k E

def OrderOfRegularComponent : Prop := ∀ (l : ℕ) (k F E : Type) [Field k] [IsAlgClosed k] [CharP k 2]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
  l.Prime → l ≠ 2 → IsFunField k F → IsFunField k E → ∀ c : KummerCyclicCover (k := k) (F := F) l E,
  ∀ (t : F) (BB Df : HDiv k F), FormDivIs (dd (k := k) t) (2 • BB) → IsDivOf k F c.f Df →
  ∀ i : ℕ, i < l → ∀ g : F, g ≠ 0 →
    c.y ^ i • pull E (g • dd (k := k) t) ∈ holo k E →
    ∀ V : HPlace k F, 0 ≤ (l : ℤ) * (PadicSections.V.PlaceOrder₂ V g + 2 * BB V) + i * Df V + ((l : ℤ) - 1)

def OrdinarityReduction : Prop := ∀ (l : ℕ) (k F E : Type) [Field k] [IsAlgClosed k] [CharP k 2]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
  l.Prime → l ≠ 2 → IsFunField k F → IsFunField k E → ∀ c : KummerCyclicCover (k := k) (F := F) l E,
  ∀ (BB Df : HDiv k F), IsDivOf k F c.f Df →
    (Ord l BB Df ↔ ∀ j : ℕ, 0 < j → j < l → LSp (BB + divisorMapRh l ((j : ℤ) • Df)) = ⊥) ∧
    ∀ (D : HDiv k F) (w : F), w ≠ 0 → (w ∈ LSp D ↔ ∀ V : HPlace k F, -D V ≤ PadicSections.V.PlaceOrder₂ V w)

end G
end PadicSections
