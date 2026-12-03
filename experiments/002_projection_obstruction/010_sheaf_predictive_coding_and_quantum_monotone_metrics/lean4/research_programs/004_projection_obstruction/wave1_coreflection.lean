/-
  WAVE1-A — Core_C as a coreflection (OBS-PROG D1).

  For C-invariant S:
      Sub S R  ↔  Sub S (core M R)
  and on invariants, core is a projection (RelEq (core M S) S).

  Existing PCC A2/A4/A5 are recovered as corollaries (not deleted upstream).
  Companion: core does not preserve binary joins (pointwise Or).

  AuthorityEffect: None. Mathlib-free.
-/
import «004_pcc_context_core»

namespace Wave1

open PCC

universe u v

variable {C : Type u} {X : Type v}

/-! ## Coreflection form -/

/-- **D1 (Galois / coreflection form).** When `S` is `C`-invariant,
containment in `R` is equivalent to containment in `core M R`.

- → is PCC A4 `sub_core_of_invariant`.
- ← uses A2 `core_sub` (counit): `core M R ⊆ R`. -/
theorem core_galois_invariant (M : MAction C X)
    {R S : X → X → Prop} (hInv : Invariant M S) :
    Sub S R ↔ Sub S (core M R) := by
  constructor
  · exact sub_core_of_invariant M hInv
  · intro hSR
    exact fun x y hs => core_sub M R x y (hSR x y hs)

/-- **D1 (projection on invariants).** If `S` is invariant, then
`core M S` agrees with `S` pointwise (PCC `core_fixed_iff`). -/
theorem core_projects_invariant (M : MAction C X)
    {S : X → X → Prop} (hInv : Invariant M S) :
    RelEq (core M S) S :=
  (core_fixed_iff M S).mpr hInv

/-- Corollaries recorded so the packet cites a single organizing theorem. -/
theorem core_sub_of_galois (M : MAction C X) (R : X → X → Prop) :
    Sub (core M R) R :=
  core_sub M R

theorem sub_core_of_invariant_of_galois (M : MAction C X)
    {R S : X → X → Prop} (hInv : Invariant M S) (hSR : Sub S R) :
    Sub S (core M R) :=
  (core_galois_invariant M hInv).mp hSR

theorem core_mono_of_galois (M : MAction C X) {R R' : X → X → Prop}
    (h : Sub R R') : Sub (core M R) (core M R') :=
  core_mono M h

theorem core_idem_of_galois (M : MAction C X) (R : X → X → Prop) :
    RelEq (core M (core M R)) (core M R) :=
  core_idem M R

/-! ## Join counterexample (companion negative) -/

/-- Pointwise join of relations (not transitive closure of equivalences). -/
def joinRel (R S : X → X → Prop) : X → X → Prop :=
  fun x y => R x y ∨ S x y

/-- Swap map on `Fin 2`. -/
def swap2 : Fin 2 → Fin 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0

/-- XOR monoid on `Bool` acting by conditional swap on `Fin 2`. -/
def flipM : MAction Bool (Fin 2) where
  one := false
  mul a b := xor a b
  one_mul := by intro c; cases c <;> rfl
  mul_one := by intro c; cases c <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  act b x := if b then swap2 x else x
  act_one := fun _ => rfl
  act_mul := by
    intro c d x
    match c, d, x with
    | false, false, _ => rfl
    | false, true, ⟨0, _⟩ => rfl
    | false, true, ⟨1, _⟩ => rfl
    | true, false, ⟨0, _⟩ => rfl
    | true, false, ⟨1, _⟩ => rfl
    | true, true, ⟨0, _⟩ => rfl
    | true, true, ⟨1, _⟩ => rfl

/-- R relates only the ordered pair (0,1). -/
def R01 : Fin 2 → Fin 2 → Prop := fun x y => x = 0 ∧ y = 1

/-- S relates only the ordered pair (1,0). -/
def S10 : Fin 2 → Fin 2 → Prop := fun x y => x = 1 ∧ y = 0

/-- **D1 companion.** `core` does **not** preserve binary (pointwise) joins:
`core (R ∨ S)` can relate a pair that neither `core R` nor `core S` relates.

This is join-failure in the **relation lattice**, distinct from
`GeneralNoGo.no_greatest_of_three` (join of *equivalences* leaving a constraint
via transitive closure). -/
theorem core_not_preserve_join :
    ¬ (∀ (R S : Fin 2 → Fin 2 → Prop) (x y : Fin 2),
        core flipM (joinRel R S) x y →
          core flipM R x y ∨ core flipM S x y) := by
  intro h
  have hcore : core flipM (joinRel R01 S10) 0 1 := by
    intro c
    cases c with
    | false =>
      exact Or.inl ⟨rfl, rfl⟩
    | true =>
      -- swap2 0 = 1, swap2 1 = 0
      change R01 (swap2 0) (swap2 1) ∨ S10 (swap2 0) (swap2 1)
      exact Or.inr ⟨rfl, rfl⟩
  have hdis := h R01 S10 0 1 hcore
  match hdis with
  | Or.inl hR =>
    have hbad := hR true
    -- hbad : R01 (swap2 0) (swap2 1)
    change R01 (swap2 0) (swap2 1) at hbad
    simp [R01, swap2] at hbad
  | Or.inr hS =>
    have hbad := hS false
    simp [S10, flipM] at hbad

end Wave1
