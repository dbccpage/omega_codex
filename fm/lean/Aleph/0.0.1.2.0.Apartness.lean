import Aleph.«0.0.0.0.2.Relation»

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

set_option autoImplicit false

namespace Aleph.Apartness

universe u v

structure IsApart {X : Type u} (r : X → X → Prop) : Prop where
  irrefl : ∀ x, ¬ r x x
  symm : ∀ x y, r x y → r y x
  cotrans : ∀ x y, r x y → ∀ z, r x z ∨ r z y

/-- Inequality on any type with decidable equality is a positive apartness. -/
theorem decidableEq_ne_isApart {X : Type u} [DecidableEq X] :
    IsApart (fun x y : X => x ≠ y) where
  irrefl := fun _ h => h rfl
  symm := fun _ _ h => Ne.symm h
  cotrans := fun x y hxy z => by
    by_cases hxz : x = z
    · right
      intro hzy
      exact hxy (hxz.trans hzy)
    · left
      exact hxz

theorem bool_ne_isApart : IsApart (fun x y : Bool => x ≠ y) :=
  decidableEq_ne_isApart

/-- Bishop–Heyting tightness: negated apartness implies equality. -/
def IsTight {X : Type u} (r : X → X → Prop) : Prop :=
  ∀ x y, ¬ r x y → x = y

/-- Inequality on any decidable-equality type is tight (constructively). -/
theorem decidableEq_ne_tight {X : Type u} [DecidableEq X] :
    IsTight (fun x y : X => x ≠ y) := by
  intro x y hne
  by_cases h : x = y
  · exact h
  · exact False.elim (hne h)

/-- Pullback of an apartness along a map `f : X → Y`. -/
def IsApart.pullback {X : Type u} {Y : Type v} {r : Y → Y → Prop}
    (hr : IsApart r) (f : X → Y) : IsApart (fun x y => r (f x) (f y)) where
  irrefl x := hr.irrefl (f x)
  symm x y h := hr.symm (f x) (f y) h
  cotrans x y h z := hr.cotrans (f x) (f y) h (f z)

/-- Strong extensionality: `f` reflects apartness back to the source. -/
def StronglyExtensional {X : Type u} {Y : Type v}
    (rx : X → X → Prop) (ry : Y → Y → Prop) (f : X → Y) : Prop :=
  ∀ x₁ x₂, ry (f x₁) (f x₂) → rx x₁ x₂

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

/-- Indistinguishability: the negation of apartness.  A negative
notion by construction — its laws must be earned from the positive
ones. -/
def Indist {X : Type u} (r : X → X → Prop) (x y : X) : Prop := ¬ r x y

/-- Reflexivity of indistinguishability is exactly irreflexivity of
the apartness. -/
theorem indist_refl {X : Type u} {r : X → X → Prop} (h : IsApart r) :
    ∀ x, Indist r x x := h.irrefl

/-- Symmetry of indistinguishability from symmetry of apartness. -/
theorem indist_symm {X : Type u} {r : X → X → Prop} (h : IsApart r)
    {x y : X} (hxy : Indist r x y) : Indist r y x :=
  fun hyx => hxy (h.symm y x hyx)

/-- Transitivity of indistinguishability: the cotransitivity law,
spent exactly here.  A difference between the endpoints would split
against the midpoint. -/
theorem indist_trans {X : Type u} {r : X → X → Prop} (h : IsApart r)
    {x y z : X} (hxy : Indist r x y) (hyz : Indist r y z) :
    Indist r x z :=
  fun hxz =>
    match h.cotrans x z hxz y with
    | Or.inl hxy' => hxy hxy'
    | Or.inr hyz' => hyz hyz'

/-- **Indistinguishability under positive apartness is an
equivalence.** -/
theorem indist_equivalence {X : Type u} {r : X → X → Prop}
    (h : IsApart r) :
    (∀ x, Indist r x x) ∧
    (∀ x y, Indist r x y → Indist r y x) ∧
    (∀ x y z, Indist r x y → Indist r y z → Indist r x z) :=
  ⟨indist_refl h,
   fun _ _ => indist_symm h,
   fun _ _ _ => indist_trans h⟩

/-- One directed edge on `{0,1,2}`, with `2` unused. -/
def edge3 : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 1

theorem edge3_irrefl : Aleph.Relation.Irrefl edge3 := by
  intro x hx
  exact absurd (hx.1.symm.trans hx.2) (by decide)

theorem edge3_witness : edge3 0 1 := ⟨rfl, rfl⟩

theorem edge3_not_cotrans : ¬ (∀ x y, edge3 x y → ∀ z, edge3 x z ∨ edge3 z y) := by
  intro h
  cases h 0 1 edge3_witness 2 with
  | inl hl => exact absurd hl.2 (by decide)
  | inr hr => exact absurd hr.1 (by decide)

/-- The same edge and its reverse. The third point is still unresolved. -/
def edge3Sym : Fin 3 → Fin 3 → Prop := (fun x y => edge3 x y ∨ edge3 y x)

theorem edge3Sym_irrefl : Aleph.Relation.Irrefl edge3Sym := by
  intro x hx
  exact edge3_irrefl x (hx.elim id id)

theorem edge3Sym_symm : ∀ x y, edge3Sym x y → edge3Sym y x := by
  intro _ _ h
  cases h with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl h

theorem edge3Sym_not_cotrans : ¬ (∀ x y, edge3Sym x y → ∀ z, edge3Sym x z ∨ edge3Sym z y) := by
  intro h
  cases h 0 1 (Or.inl edge3_witness) 2 with
  | inl hl =>
      cases hl with
      | inl hl => exact absurd hl.2 (by decide)
      | inr hl => exact absurd hl.1 (by decide)
  | inr hr =>
      cases hr with
      | inl hr => exact absurd hr.1 (by decide)
      | inr hr => exact absurd hr.1 (by decide)

/-- The missing comparisons do not identify `2` with either end. -/
theorem bystander_unresolved :
    edge3 0 1 ∧ ¬ edge3 0 2 ∧ ¬ edge3 2 1 ∧
      (0 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 1 := by
  refine ⟨edge3_witness, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd h.2 (by decide)
  · intro h
    exact absurd h.1 (by decide)
  · decide
  · decide

/-- Indistinguishability for the pulled-back inequality apartness equals the kernel of `f`. -/
theorem pullback_ne_indist_iff_eq {X : Type u} {Y : Type v} [DecidableEq Y]
    (f : X → Y) (x y : X) :
    Indist (fun a b => f a ≠ f b) x y ↔ f x = f y := by
  constructor
  · exact decidableEq_ne_tight (f x) (f y)
  · intro heq hne
    exact hne heq

/-- Strong extensionality contrapositively preserves indistinguishability. -/
theorem stronglyExtensional_preserves_indist {X : Type u} {Y : Type v}
    {rx : X → X → Prop} {ry : Y → Y → Prop} {f : X → Y}
    (hse : StronglyExtensional rx ry f) {x₁ x₂ : X} (h : Indist rx x₁ x₂) :
    Indist ry (f x₁) (f x₂) :=
  fun hry => h (hse x₁ x₂ hry)

end Aleph.Apartness

/-! ## Public theorem axiom census -/

#print axioms Aleph.Apartness.IsApart.not_apart_equivalence
#print axioms Aleph.Apartness.bool_false_apart_true
#print axioms Aleph.Apartness.bool_ne_isApart
#print axioms Aleph.Apartness.bystander_unresolved
#print axioms Aleph.Apartness.decidableEq_ne_isApart
#print axioms Aleph.Apartness.decidableEq_ne_tight
#print axioms Aleph.Apartness.IsApart.pullback
#print axioms Aleph.Apartness.pullback_ne_indist_iff_eq
#print axioms Aleph.Apartness.stronglyExtensional_preserves_indist
#print axioms Aleph.Apartness.triEdge3_irrefl
#print axioms Aleph.Apartness.triEdge3_not_isApart
#print axioms Aleph.Apartness.triEdge3_symm
#print axioms Aleph.Apartness.edge3Sym_irrefl
#print axioms Aleph.Apartness.edge3Sym_not_cotrans
#print axioms Aleph.Apartness.edge3Sym_symm
#print axioms Aleph.Apartness.edge3_irrefl
#print axioms Aleph.Apartness.edge3_not_cotrans
#print axioms Aleph.Apartness.edge3_witness
#print axioms Aleph.Apartness.indist_equivalence
#print axioms Aleph.Apartness.indist_refl
#print axioms Aleph.Apartness.indist_symm
#print axioms Aleph.Apartness.indist_trans
