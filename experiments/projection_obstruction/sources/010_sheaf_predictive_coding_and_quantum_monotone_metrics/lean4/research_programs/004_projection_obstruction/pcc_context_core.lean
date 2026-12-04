/-
  PCC packet — Setting A: contextual congruence core.

  Packet: PCC-20260730 (Projection–Congruence Core Theorem). Frozen statements:
  research/proof_packets/pcc_projection_congruence_core/001_frozen_formal_statements.md

  Contents (frozen labels):
    A1  `core_equivalence`         — Core_C(R) is an equivalence relation.
    A2  `core_sub`                 — Core_C(R) ⊆ R (identity context).
    A3  `core_invariant`           — Core_C(R) is C-invariant.
    A4  `sub_core_of_invariant`    — greatest-core theorem.
    A5  `core_mono`, `core_sub` (deflationary), `core_idem`,
        `core_fixed_iff`           — interior operator; fixed points = invariant
                                     equivalences (proved without needing
                                     `Equivalence R`, which only strengthens A5).
    A6  `core_top`, `core_top_eq`  — total-collapse / no-genesis boundary.

  Mathlib-free: every proof elaborates against the Lean 4 core library only.

  AuthorityEffect: None. No definition or theorem in this packet mints,
  transfers, or authorizes anything. The no-genesis boundary A6 is a boundary
  theorem: it does NOT derive Structure from Primitive Difference and does NOT
  explain why anything exists.
-/

namespace PCC

universe u v

/--
A monoid together with a left action on a carrier `X`, bundled as one
structure so the packet stays Mathlib-free. `one`/`mul` carry the full monoid
laws; `act` satisfies the two action laws. Theorems below use only the fields
they need (most need only `act_one` and `act_mul`), which is recorded in the
crosswalk; carrying the full monoid interface keeps the setting exactly the
frozen one ("let a monoid C act on X"), never weaker.
-/
structure MAction (C : Type u) (X : Type v) where
  one : C
  mul : C → C → C
  one_mul : ∀ c, mul one c = c
  mul_one : ∀ c, mul c one = c
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  act : C → X → X
  act_one : ∀ x, act one x = x
  act_mul : ∀ c d x, act (mul c d) x = act c (act d x)

variable {C : Type u} {X : Type v}

/-- Contextual congruence core:
`core M R x y ↔ ∀ c, R (c • x) (c • y)`. -/
def core (M : MAction C X) (R : X → X → Prop) : X → X → Prop :=
  fun x y => ∀ c : C, R (M.act c x) (M.act c y)

/-- `C`-invariance of a relation: forward closure under every context. -/
def Invariant (M : MAction C X) (S : X → X → Prop) : Prop :=
  ∀ c x y, S x y → S (M.act c x) (M.act c y)

/-- Relation inclusion `R ⊆ S`, pointwise. -/
def Sub (R S : X → X → Prop) : Prop :=
  ∀ x y, R x y → S x y

/-- Pointwise relation equality (the packet's notion of `R = S`). -/
def RelEq (R S : X → X → Prop) : Prop :=
  ∀ x y, R x y ↔ S x y

theorem Sub.refl (R : X → X → Prop) : Sub R R := fun _ _ h => h

theorem RelEq.symm' {R S : X → X → Prop} (h : RelEq R S) : RelEq S R :=
  fun x y => (h x y).symm

theorem RelEq.trans' {R S T : X → X → Prop} (h₁ : RelEq R S) (h₂ : RelEq S T) :
    RelEq R T :=
  fun x y => (h₁ x y).trans (h₂ x y)

/-- **A1.** The core of an equivalence relation is an equivalence relation. -/
theorem core_equivalence (M : MAction C X) {R : X → X → Prop}
    (hR : Equivalence R) : Equivalence (core M R) :=
  ⟨fun _ c => hR.refl _,
   fun h c => hR.symm (h c),
   fun h₁ h₂ c => hR.trans (h₁ c) (h₂ c)⟩

/-- **A2 (deflationary).** `core M R ⊆ R`, by instantiating the identity
context. This is the only place `act_one` is needed. -/
theorem core_sub (M : MAction C X) (R : X → X → Prop) :
    Sub (core M R) R := by
  intro x y h
  have h1 := h M.one
  rw [M.act_one, M.act_one] at h1
  exact h1

/-- **A3.** The core is `C`-invariant. This is the only place `act_mul` is
needed. -/
theorem core_invariant (M : MAction C X) (R : X → X → Prop) :
    Invariant M (core M R) := by
  intro c x y h d
  rw [← M.act_mul, ← M.act_mul]
  exact h (M.mul d c)

/-- **A4 (greatest core).** Every `C`-invariant relation contained in `R` is
contained in `core M R`. -/
theorem sub_core_of_invariant (M : MAction C X) {R S : X → X → Prop}
    (hInv : Invariant M S) (hSR : Sub S R) : Sub S (core M R) :=
  fun x y h c => hSR _ _ (hInv c x y h)

/-- **A5 (monotone).** -/
theorem core_mono (M : MAction C X) {R R' : X → X → Prop}
    (h : Sub R R') : Sub (core M R) (core M R') :=
  fun _ _ hc c => h _ _ (hc c)

/-- **A5 (idempotent).** `core M (core M R) = core M R` pointwise. -/
theorem core_idem (M : MAction C X) (R : X → X → Prop) :
    RelEq (core M (core M R)) (core M R) :=
  fun x y =>
    ⟨fun h => core_sub M (core M R) x y h,
     fun h =>
       sub_core_of_invariant M (core_invariant M R) (Sub.refl (core M R)) x y h⟩

/-- **A5 (fixed points).** `core M R = R` pointwise iff `R` is `C`-invariant.
Proved for an arbitrary relation `R`; a fortiori for equivalence relations,
which by A1 the operator preserves — together with monotonicity, deflation and
idempotence this is exactly the interior-operator statement on the lattice of
equivalence relations. -/
theorem core_fixed_iff (M : MAction C X) (R : X → X → Prop) :
    RelEq (core M R) R ↔ Invariant M R := by
  constructor
  · intro hEq c x y hxy
    exact (hEq _ _).mp (core_invariant M R c x y ((hEq x y).mpr hxy))
  · intro hInv x y
    exact ⟨fun h => core_sub M R x y h,
           fun h => sub_core_of_invariant M hInv (Sub.refl R) x y h⟩

/-- The total relation on `X`. -/
def topRel : X → X → Prop := fun _ _ => True

/-- **A6 (total collapse).** `core M ⊤ = ⊤`: every pair stays related under
every context. Exact consequence, at exactly this scope: actions alone cannot
refine a representation that protects no nonconstant observation. This is a
no-genesis boundary, NOT an explanation of why anything exists, and NOT a
derivation of Structure from Primitive Difference. -/
theorem core_top (M : MAction C X) (x y : X) : core M (topRel) x y :=
  fun _ => True.intro

/-- **A6**, stated as pointwise equality. -/
theorem core_top_eq (M : MAction C X) :
    RelEq (core M (topRel : X → X → Prop)) topRel :=
  fun x y => ⟨fun _ => True.intro, fun _ => core_top M x y⟩

end PCC
