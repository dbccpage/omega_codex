/-
Symmetry restriction on a three-element carrier.

`G` starts as `{id, swap₀₁}`. A new relation `R` with `R(0,1)` and not `R(1,0)`
is preserved by `id` and dropped by `swap₀₁`. The stabilizer is a proper
subcollection. This is the pattern `Gₙ₊₁ = Gₙ ∩ Stab(R)`, strict when some
automorphism fails to preserve the new structure.

AuthorityEffect: None.
Init-only. Not part of the AlephMonster lake build.
The filtration does not select the Monster.
-/

namespace SymmetryRefinement

def rel : Fin 3 → Fin 3 → Bool
  | 0, 1 => true
  | _, _ => false

def idMap : Fin 3 → Fin 3 := id

def swap01 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 2

def preserves (g : Fin 3 → Fin 3) : Prop :=
  ∀ i j : Fin 3, rel i j = rel (g i) (g j)

theorem id_preserves : preserves idMap := by
  intro i j
  rfl

theorem swap01_drops : ¬ preserves swap01 := by
  intro h
  have hEq : rel 0 1 = rel (swap01 0) (swap01 1) := h 0 1
  have hL : rel 0 1 = true := by decide
  have hR : rel (swap01 0) (swap01 1) = false := by decide
  rw [hL, hR] at hEq
  cases hEq

theorem restriction_is_strict : preserves idMap ∧ ¬ preserves swap01 :=
  ⟨id_preserves, swap01_drops⟩

end SymmetryRefinement
