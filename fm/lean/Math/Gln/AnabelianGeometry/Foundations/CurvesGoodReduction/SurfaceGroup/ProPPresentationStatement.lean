import Mathlib
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Defs

namespace PadicSections
namespace V

def SurfaceQuotientGenerators {Γ P : Type} [Group Γ] [Group P] {g : ℕ} (q : Γ →* P) (α β : Fin g → Γ) :
    Fin g × Bool → P :=
  fun ib => if ib.2 then q (α ib.1) else q (β ib.1)

def ProPSurfaceGroupPresentation₂ : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (g : ℕ) (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] (α β : Fin g → Γ),
    AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll α β (Fin.elim0 : Fin 0 → Γ) →
  ∀ (P : Type) [Group P] [TopologicalSpace P] (q : Γ →* P), IsProP p P → Continuous q →
    Function.Surjective q →
    (∀ γ : Γ, q γ = 1 ↔ ∀ U : Subgroup Γ, U.Normal → IsOpen (U : Set Γ) →
      (∃ a : ℕ, U.index = p ^ a) → γ ∈ U) →
    IsPresented p P (SurfaceQuotientGenerators q α β) {surfaceWord g}

end V
end PadicSections
