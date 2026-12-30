import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement

namespace ProPGrothendieck.SurfaceActionLimitTower.C
def allTowerExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), FullTowerForms p k Q a b
def SmoothPlacesExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ), p ≠ 2 → 2 ≤ g → ∃ (k Q : Type) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k) (_ : Group Q) (_ : TopologicalSpace Q)
  (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q) (a b : Fin g → (⊤ : Subgroup Q)),
    ¬ ForAllFormFamilies p k Q a b fun s _ o t _ _ => o ⊆ s → (t '' (s ∩ o)).Countable
end ProPGrothendieck.SurfaceActionLimitTower.C
