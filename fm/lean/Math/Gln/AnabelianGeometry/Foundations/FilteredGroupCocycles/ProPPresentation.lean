import Mathlib

universe u

namespace PadicSections

structure IsProP (p : ℕ) (F : Type u) [Group F] [TopologicalSpace F] : Prop where
  grp : IsTopologicalGroup F
  compact : CompactSpace F
  t2 : T2Space F
  td : TotallyDisconnectedSpace F
  pgroup : ∀ (U : Subgroup F) [U.Normal], IsOpen (U : Set F) → IsPGroup p (F ⧸ U)

structure IsPresented (p : ℕ) {ι : Type} (F : Type u) [Group F] [TopologicalSpace F]
    (x : ι → F) (R : Set (FreeGroup ι)) : Prop where
  prop : IsProP p F
  dense : Dense ((Subgroup.closure (Set.range x) : Subgroup F) : Set F)
  rel : ∀ r ∈ R, FreeGroup.lift x r = 1
  univ : ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q → ∀ q : ι → Q,
    (∀ r ∈ R, FreeGroup.lift q r = 1) →
    ∃ φ : F →* Q, IsOpen (φ.ker : Set F) ∧ ∀ i, φ (x i) = q i

def surfaceWord (g : ℕ) : FreeGroup (Fin g × Bool) :=
  (List.ofFn fun i : Fin g => FreeGroup.of (i, true) * FreeGroup.of (i, false) *
    (FreeGroup.of (i, true))⁻¹ * (FreeGroup.of (i, false))⁻¹).prod

end PadicSections
