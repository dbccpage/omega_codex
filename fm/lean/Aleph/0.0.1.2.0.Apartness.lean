/-!
# Apartness interface

This file defines the apartness interface `IsApart` and records that inequality
on `Bool` meets its three fields.

AuthorityEffect: None.

Terms: `bool_ne_isApart` holds on decidable equality of `Bool`.

DAG section: `aleph:sec_3A`.

Restates `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` lines
1589-1593 (`SN.IsApart`) and the inequality witness at lines 2194-2199,
specialized to `Bool`.
-/

namespace Aleph.Apartness

structure IsApart {X : Type} (r : X → X → Prop) : Prop where
  irrefl : ∀ x, ¬ r x x
  symm : ∀ x y, r x y → r y x
  cotrans : ∀ x y, r x y → ∀ z, r x z ∨ r z y

theorem bool_ne_isApart : IsApart (fun x y : Bool => x ≠ y) where
  irrefl := fun _ h => h rfl
  symm := fun _ _ h => Ne.symm h
  cotrans := fun x y hxy z => by
    by_cases hxz : x = z
    · right
      intro hzy
      exact hxy (hxz.trans hzy)
    · left
      exact hxz

/-- Under positive apartness, non-apartness is an equivalence relation.
Transitivity spends cotransitivity. -/
theorem IsApart.not_apart_equivalence {X : Type} {r : X → X → Prop} (h : IsApart r) :
    Equivalence (fun x y => ¬ r x y) where
  refl := h.irrefl
  symm hxy hyx := hxy (h.symm _ _ hyx)
  trans hxy hyz hxz := (h.cotrans _ _ hxz _).elim hxy hyz

/-- Minimal three-point irreflexive, symmetric, non-cotransitive relation
(one undirected edge `0 — 1`, isolated point `2`). -/
def triEdge3 (x y : Fin 3) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

theorem triEdge3_irrefl : ∀ x : Fin 3, ¬ triEdge3 x x := by
  unfold triEdge3; decide

theorem triEdge3_symm : ∀ x y : Fin 3, triEdge3 x y → triEdge3 y x := by
  unfold triEdge3; decide

theorem triEdge3_not_isApart : ¬ IsApart triEdge3 := by
  intro h
  rcases h.cotrans 0 1 (Or.inl ⟨rfl, rfl⟩) 2 with h02 | h21
  · rcases h02 with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · rcases h21 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

theorem bool_false_apart_true : (fun x y : Bool => x ≠ y) false true := by
  decide

#print axioms bool_ne_isApart
#print axioms IsApart.not_apart_equivalence
#print axioms triEdge3_irrefl
#print axioms triEdge3_symm
#print axioms triEdge3_not_isApart
#print axioms bool_false_apart_true

end Aleph.Apartness
