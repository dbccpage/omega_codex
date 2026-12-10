/-!
# Directed cut

This file defines the directed cut `D2` and the symmetric link `S2` on `Bool`.
A map that preserves and reflects the cut is the identity. Negation preserves the link.

AuthorityEffect: None.

Terms: `irrefl_witness_ne` holds on `hirr`. `no_witness_on_subsingleton` holds
on `hirr` and `hsub`. `oriented_rigid` holds on `h`. `swap_invariant_classifier_agrees`
holds on `hinv`.

DAG section: `aleph:sec_3A`.

Restates `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` lines
7456-7496 (`SN.CarrierBoundary`).
-/

namespace Aleph.ANA001.CarrierCut

theorem irrefl_witness_ne {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    {a b : α} (hab : r a b) : a ≠ b := by
  intro h
  subst h
  exact hirr a hab

theorem no_witness_on_subsingleton {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    (hsub : ∀ x y : α, x = y) (a b : α) : ¬ r a b := by
  intro hab
  have h : a = b := hsub a b
  subst h
  exact hirr a hab

def D2 (x y : Bool) : Prop := x = false ∧ y = true

theorem oriented_rigid (g : Bool → Bool)
    (h : ∀ x y, D2 x y ↔ D2 (g x) (g y)) : ∀ x, g x = x := by
  have hft : D2 (g false) (g true) := (h false true).mp ⟨rfl, rfl⟩
  intro x
  cases x with
  | false => exact hft.1
  | true => exact hft.2

def S2 (x y : Bool) : Prop := x ≠ y

theorem swap_is_S2_automorphism : ∀ x y, S2 x y ↔ S2 (!x) (!y) := by
  intro x y
  cases x <;> cases y <;> simp [S2]

theorem swap_invariant_classifier_agrees (f : Bool → Bool)
    (hinv : ∀ x, f (!x) = f x) : f false = f true :=
  (hinv false).symm

theorem d2_irrefl (x : Bool) : ¬ D2 x x := by
  intro h
  cases x with
  | false => exact Bool.noConfusion h.2
  | true => exact Bool.noConfusion h.1

end Aleph.ANA001.CarrierCut
