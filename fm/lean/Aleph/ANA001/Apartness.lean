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

namespace Aleph.ANA001.Apartness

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

theorem bool_false_apart_true : (fun x y : Bool => x ≠ y) false true := by
  decide

end Aleph.ANA001.Apartness
