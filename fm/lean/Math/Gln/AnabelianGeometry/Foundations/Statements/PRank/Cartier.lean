import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

def PicTorsionCardEqCartierFixed : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F], p.Prime → IsFunField k F →
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier p C →
    (picTors k F p).Finite ∧ (cFix k F C (holo k F)).Finite ∧
      Nat.card (picTors k F p) = Nat.card (cFix k F C (holo k F))

def CartierFixedCardIffInjective : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F], p.Prime → IsFunField k F →
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier p C →
  ∀ W : Submodule k (KaehlerDifferential k F), W ≤ holo k F → FiniteDimensional k W →
    (∀ ω ∈ W, C ω ∈ W) →
      (Nat.card (cFix k F C W) = p ^ Module.finrank k W ↔ Set.InjOn C W)

def CartierNewFormsSplitting : Prop := ∀ (p l : ℕ) (k F E : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
  p.Prime → l.Prime → l ≠ p → IsFunField k F → IsFunField k E → ∀ c : KummerCyclicCover (k := k) (F := F) l E,
  ∀ (CF : KaehlerDifferential k F →+ KaehlerDifferential k F)
    (CE : KaehlerDifferential k E →+ KaehlerDifferential k E), IsCartier p CF → IsCartier p CE →
  (∀ η, CE (pull E η) = pull E (CF η)) → ∀ gF gE : ℕ, IsGenus k F gF → IsGenus k E gE →
    (∀ ω ∈ c.newHolo, CE ω ∈ c.newHolo) ∧ FiniteDimensional k c.newHolo ∧
      Module.finrank k c.newHolo + gF = gE ∧
      Nat.card (cFix k E CE (holo k E)) =
        Nat.card (cFix k F CF (holo k F)) * Nat.card (cFix k E CE c.newHolo)

def CartierInjectiveCriterionCharTwo : Prop := ∀ (l : ℕ) (k F E : Type) [Field k] [IsAlgClosed k] [CharP k 2]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E],
  l.Prime → l ≠ 2 → IsFunField k F → IsFunField k E → ∀ c : KummerCyclicCover (k := k) (F := F) l E,
  ∀ CE : KaehlerDifferential k E →+ KaehlerDifferential k E, IsCartier 2 CE →
  ∀ (t : F) (BB Df : HDiv k F), FormDivIs (dd (k := k) t) (2 • BB) → IsDivOf k F c.f Df →
    (Set.InjOn CE c.newHolo ↔ Ord l BB Df)

def PartnerCoversCharTwo : Prop := ∀ (l : ℕ) (k F E k' F' E' : Type) [Field k] [IsAlgClosed k] [CharP k 2]
  [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
  [Field k'] [IsAlgClosed k'] [CharP k' 2]
  [Field F'] [Algebra k' F'] [Field E'] [Algebra k' E'] [Algebra F' E'] [IsScalarTower k' F' E'],
  l.Prime → l ≠ 2 → IsFunField k F → IsFunField k E → IsFunField k' F' → IsFunField k' E' →
  ∀ (c : KummerCyclicCover (k := k) (F := F) l E) (c' : KummerCyclicCover (k := k') (F := F') l E'),
  ∀ (CF : KaehlerDifferential k F →+ KaehlerDifferential k F)
    (CE : KaehlerDifferential k E →+ KaehlerDifferential k E)
    (CF' : KaehlerDifferential k' F' →+ KaehlerDifferential k' F')
    (CE' : KaehlerDifferential k' E' →+ KaehlerDifferential k' E'),
  IsCartier 2 CF → IsCartier 2 CE → IsCartier 2 CF' → IsCartier 2 CE' →
  (∀ η, CE (pull E η) = pull E (CF η)) → (∀ η, CE' (pull E' η) = pull E' (CF' η)) →
  ∀ gF gE : ℕ, IsGenus k F gF → IsGenus k E gE → IsGenus k' F' gF → IsGenus k' E' gE →
  Nat.card (picTors k F 2) = Nat.card (picTors k' F' 2) →
  Nat.card (picTors k E 2) = Nat.card (picTors k' E' 2) →
  ∀ (t : F) (BB Df : HDiv k F) (t' : F') (BB' Df' : HDiv k' F'),
    FormDivIs (dd (k := k) t) (2 • BB) → IsDivOf k F c.f Df →
    FormDivIs (dd (k := k') t') (2 • BB') → IsDivOf k' F' c'.f Df' →
    (Ord l BB Df ↔ Ord l BB' Df')

end G
end PadicSections
