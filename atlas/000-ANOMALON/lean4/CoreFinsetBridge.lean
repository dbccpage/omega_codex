import Acquisition
import MonotoneAcquisition

set_option autoImplicit false

/-!
# The two monotone-acquisition developments are one

AuthorityEffect: None.

`Acquisition.lean` states obstruction duality for `BitSet n := Fin n → Bool`
without Mathlib. `MonotoneAcquisition.lean` states it for `Finset U`. This file
gives the order isomorphism `toSet e : BitSet n ≃ Finset U` for an enumeration
`e : Fin n ≃ U`, carries the definitions used by the two theorems below across it, and then reads off the
`Finset` duality and blocker theorems from the core ones for every finite `U`.
The core file is therefore the owner of those theorems. Only `feasible_iff_hits_obstructions`
and `blocker_involution` are derived here; the other theorems of the `Finset` file are not.
-/

namespace CoreFinsetBridge

open AnomalonV000

variable {U : Type*} [Fintype U] [DecidableEq U] {n : ℕ}

/-- The subset of `U` named by a bit vector, along an enumeration of `U`. -/
def toSet (e : Fin n ≃ U) : Core.BitSet n ≃ Finset U where
  toFun A := Finset.univ.filter fun u => A (e.symm u) = true
  invFun S := fun i => decide (e i ∈ S)
  left_inv A := by funext i; simp
  right_inv S := by ext u; simp

variable (e : Fin n ≃ U)

@[simp] theorem mem_toSet (A : Core.BitSet n) (u : U) :
    u ∈ toSet e A ↔ A (e.symm u) = true := by simp [toSet]

theorem subset_iff (A B : Core.BitSet n) :
    Core.BitSet.subset A B ↔ toSet e A ⊆ toSet e B := by
  constructor
  · intro h u hu
    exact (mem_toSet e B u).2 (h _ ((mem_toSet e A u).1 hu))
  · intro h i hi
    have : e i ∈ toSet e B := h ((mem_toSet e A (e i)).2 (by simpa using hi))
    simpa using this

theorem ssubset_iff (A B : Core.BitSet n) :
    Core.BitSet.ssubset A B ↔ ProperSubset (toSet e A) (toSet e B) :=
  and_congr (subset_iff e A B) (not_congr (toSet e).injective.eq_iff.symm)

theorem intersects_iff (A B : Core.BitSet n) :
    Core.BitSet.intersects A B ↔ Intersects (toSet e A) (toSet e B) := by
  constructor
  · rintro ⟨i, hA, hB⟩
    exact ⟨e i, by simpa using hA, by simpa using hB⟩
  · rintro ⟨u, hA, hB⟩
    exact ⟨e.symm u, (mem_toSet e A u).1 hA, (mem_toSet e B u).1 hB⟩

theorem toSet_compl (A : Core.BitSet n) :
    toSet e (Core.BitSet.compl A) = Finset.univ \ toSet e A := by
  ext u; simp [Core.BitSet.compl]

/-- Pull a predicate on `Finset U` back to bit vectors. -/
def pull (F : Finset U → Prop) : Core.BitSet n → Prop := fun A => F (toSet e A)

theorem forall_iff (P : Finset U → Prop) : (∀ S, P S) ↔ ∀ A, P (toSet e A) :=
  (toSet e).surjective.forall

theorem upwardClosed_iff (F : Finset U → Prop) :
    Acquisition.UpwardClosed (pull e F) ↔ UpwardClosed F := by
  unfold UpwardClosed Acquisition.UpwardClosed pull
  constructor
  · intro h A B hAB hA
    have := h ((toSet e).symm A) ((toSet e).symm B) ((subset_iff e _ _).2 (by simpa using hAB))
      (by simpa using hA)
    simpa using this
  · intro h A B hAB hA
    exact h _ _ ((subset_iff e _ _).1 hAB) hA

theorem maximalInfeasible_iff (F : Finset U → Prop) (M : Core.BitSet n) :
    Acquisition.MaximalInfeasible (pull e F) M ↔ MaximalInfeasible F (toSet e M) := by
  unfold MaximalInfeasible Acquisition.MaximalInfeasible
  refine and_congr Iff.rfl ?_
  rw [forall_iff e]
  exact forall_congr' fun N => imp_congr (ssubset_iff e M N) Iff.rfl

theorem obstructions_iff (F : Finset U → Prop) (E : Core.BitSet n) :
    Acquisition.Obstructions (pull e F) E ↔ Obstructions F (toSet e E) := by
  unfold Obstructions Acquisition.Obstructions
  rw [(toSet e).surjective.exists]
  refine exists_congr fun M => and_congr (maximalInfeasible_iff e F M) ?_
  rw [← toSet_compl, (toSet e).injective.eq_iff]

theorem hits_iff (H : Finset U → Prop) (B : Core.BitSet n) :
    Acquisition.Hits (pull e H) B ↔ Hits H (toSet e B) := by
  unfold Hits Acquisition.Hits
  constructor
  · intro h S hS
    obtain ⟨E, rfl⟩ := (toSet e).surjective S
    exact (intersects_iff e B E).1 (h E hS)
  · intro h E hE
    exact (intersects_iff e B E).2 (h _ hE)

theorem isClutter_iff (H : Finset U → Prop) :
    Acquisition.IsClutter (pull e H) ↔ IsClutter H := by
  unfold IsClutter Acquisition.IsClutter
  constructor
  · intro h S T hS hT hST
    obtain ⟨A, rfl⟩ := (toSet e).surjective S
    obtain ⟨B, rfl⟩ := (toSet e).surjective T
    exact congrArg _ (h hS hT ((subset_iff e A B).2 hST))
  · intro h A B hA hB hAB
    exact (toSet e).injective (h hA hB ((subset_iff e A B).1 hAB))

theorem blocker_iff (H : Finset U → Prop) (T : Core.BitSet n) :
    Acquisition.Blocker (pull e H) T ↔ Blocker H (toSet e T) := by
  unfold Blocker Acquisition.Blocker
  refine and_congr (hits_iff e H T) ?_
  rw [forall_iff e]
  exact forall_congr' fun S => imp_congr (ssubset_iff e S T) (not_congr (hits_iff e H S))

theorem pull_blocker (H : Finset U → Prop) :
    Acquisition.Blocker (pull e H) = pull e (Blocker H) :=
  funext fun T => propext (blocker_iff e H T)

theorem pull_obstructions (F : Finset U → Prop) :
    Acquisition.Obstructions (pull e F) = pull e (Obstructions F) :=
  funext fun T => propext (obstructions_iff e F T)

/-- The `Finset` duality theorem, obtained from the core one for every finite `U`. -/
theorem feasible_iff_hits_obstructions_from_core
    (F : Finset U → Prop) (hUp : UpwardClosed F) (B : Finset U) :
    F B ↔ Hits (Obstructions F) B := by
  let e := (Fintype.equivFin U).symm
  obtain ⟨A, rfl⟩ := (toSet e).surjective B
  have h := Acquisition.feasible_iff_hits_obstructions (pull e F)
    ((upwardClosed_iff e F).2 hUp) A
  rw [pull_obstructions, hits_iff] at h
  exact h

/-- The `Finset` blocker involution, obtained from the core one for every finite `U`. -/
theorem blocker_involution_from_core
    (H : Finset U → Prop) (hH : IsClutter H) (E : Finset U) :
    Blocker (Blocker H) E ↔ H E := by
  let e := (Fintype.equivFin U).symm
  obtain ⟨A, rfl⟩ := (toSet e).surjective E
  have h := Acquisition.blocker_involution (pull e H) ((isClutter_iff e H).2 hH) A
  rw [pull_blocker, blocker_iff] at h
  exact h

/-! ## Same statements -/

example : @feasible_iff_hits_obstructions_from_core = @feasible_iff_hits_obstructions := rfl
example : @blocker_involution_from_core = @blocker_involution := rfl

end CoreFinsetBridge

#print axioms CoreFinsetBridge.feasible_iff_hits_obstructions_from_core
#print axioms CoreFinsetBridge.blocker_involution_from_core
