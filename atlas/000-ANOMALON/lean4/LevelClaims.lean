/-!
# Level claims that need no Mathlib

AuthorityEffect: None.

Proved here, for the claims in `../levels`: CODA-01 (a witnessed irreflexive pair is
distinct), CODA-02 (a factor on the realized image exists and is unique exactly when the
query is constant on observation fibres), CODA-03 (a collision blocks factors through the
observation and its coarsenings), CODA-04 (exhaustion and ties), CODA-07 (a commuting
square carries one query factor), CODA-08 (the Boolean triangle, its solution counts, and
the parity criterion for a cycle of any length), CODA-11 (a conjunction of evidence and
grant), and the induction behind CODA-24 with a counterexample when its hypothesis is
dropped.

Terms: Lean core only. `image_factor_iff` uses `Classical.choice` to pick representatives.
Nothing here says that any program enforces a policy.
-/

set_option autoImplicit false

namespace AnomalonV000.LevelClaims

universe u v w

/-! ## CODA-01 -/

theorem witnessed_distinct {X : Type u} {D : X → X → Prop} (irr : ∀ x, ¬ D x x)
    {a b : X} (h : D a b) : a ≠ b := by
  intro e
  subst e
  exact irr a h

theorem detector_pair_distinct {X : Type u} {V : Type v} (δ : X → X → V) (zero : V)
    (diag : ∀ x, δ x x = zero) {a b : X} (h : δ a b ≠ zero) : a ≠ b :=
  witnessed_distinct (D := fun x y => δ x y ≠ zero) (fun x k => k (diag x)) h

/-! ## CODA-02 -/

def Image {X : Type u} {P : Type v} (p : X → P) := {z : P // ∃ x, p x = z}

def imagePoint {X : Type u} {P : Type v} (p : X → P) (x : X) : Image p := ⟨p x, x, rfl⟩

theorem image_factor_iff {X : Type u} {P : Type v} {Y : Type w} (p : X → P) (q : X → Y) :
    (∃ f : Image p → Y, (∀ x, f (imagePoint p x) = q x) ∧
        ∀ g : Image p → Y, (∀ x, g (imagePoint p x) = q x) → g = f) ↔
      ∀ x y, p x = p y → q x = q y := by
  constructor
  · rintro ⟨f, hf, _⟩ x y e
    have k : imagePoint p x = imagePoint p y := Subtype.ext e
    rw [← hf x, ← hf y, k]
  · intro h
    have spec : ∀ x, q (Classical.choose (imagePoint p x).property) = q x := fun x =>
      h _ _ (Classical.choose_spec (imagePoint p x).property)
    refine ⟨fun z => q (Classical.choose z.property), spec, fun g hg => ?_⟩
    funext z
    have k : imagePoint p (Classical.choose z.property) = z :=
      Subtype.ext (Classical.choose_spec z.property)
    have hg' := hg (Classical.choose z.property)
    rw [k] at hg'
    exact hg'

/-! ## CODA-03 -/

theorem collision_no_factor {X : Type u} {P : Type v} {Y : Type w} (p : X → P) (q : X → Y)
    {x y : X} (same : p x = p y) (diff : q x ≠ q y) :
    ¬ ∃ f : P → Y, ∀ z, f (p z) = q z := by
  rintro ⟨f, hf⟩
  exact diff (by rw [← hf x, ← hf y, same])

theorem collision_no_factor_coarsened {X : Type u} {P : Type v} {Y : Type w} {C : Type u}
    (p : X → P) (q : X → Y) (c : P → C) {x y : X} (same : p x = p y) (diff : q x ≠ q y) :
    ¬ ∃ f : C → Y, ∀ z, f (c (p z)) = q z :=
  collision_no_factor (fun z => c (p z)) q (congrArg c same) diff

theorem factoring_observation_separates {X : Type u} {P : Type v} {Y : Type w}
    (p' : X → P) (q : X → Y) (f : P → Y) (hf : ∀ z, f (p' z) = q z)
    {x y : X} (diff : q x ≠ q y) : p' x ≠ p' y :=
  fun same => collision_no_factor p' q same diff ⟨f, hf⟩

/-- Separating one exhibited pair can leave another collision. -/
theorem one_pair_separated_another_left :
    ∃ (p q : Fin 4 → Fin 4), p 0 ≠ p 1 ∧ q 0 ≠ q 1 ∧ p 2 = p 3 ∧ q 2 ≠ q 3 :=
  ⟨fun x => if x = 0 then 0 else 1, id, by decide, by decide, by decide, by decide⟩

/-! ## CODA-04 -/

def Exhausted {A : Type u} (menu works : A → Prop) : Prop := ∀ a, menu a → ¬ works a

theorem working_member_refutes {A : Type u} {menu works : A → Prop} {a : A}
    (m : menu a) (h : works a) : ¬ Exhausted menu works := fun e => e a m h

theorem exhausted_submenu {A : Type u} {B M works : A → Prop} (sub : ∀ a, B a → M a)
    (e : Exhausted M works) : Exhausted B works := fun a h => e a (sub a h)

theorem submenu_converse_fails :
    Exhausted (fun b : Bool => b = false) (fun b => b = true) ∧
      ¬ Exhausted (fun _ : Bool => True) (fun b => b = true) :=
  ⟨fun _ h k => Bool.noConfusion (h.symm.trans k), fun e => e true trivial rfl⟩

/-- Equal cost carries the least-cost property. No order law is used. -/
theorem tied_minimum {A : Type u} {V : Type v} (le : V → V → Prop) (cost : A → V)
    (menu : A → Prop) {a b : A} (same : cost a = cost b)
    (least : ∀ x, menu x → le (cost a) (cost x)) : ∀ x, menu x → le (cost b) (cost x) :=
  fun x m => same ▸ least x m

/-! ## CODA-07 -/

theorem transport_factor {X : Type u} {X' : Type u} {P : Type v} {P' : Type v} {Y : Type w}
    (p : X → P) (p' : X' → P') (F : X → X') (f : P → P') (q' : X' → Y) (qbar : P' → Y)
    (square : ∀ x, p' (F x) = f (p x)) (spec : ∀ y, q' y = qbar (p' y)) (x : X) :
    q' (F x) = qbar (f (p x)) := by
  rw [spec, square]

/-! ## CODA-08 -/

theorem triangle_no_global_section :
    ¬ ∃ a b c : Bool, (a ^^ b) = false ∧ (b ^^ c) = false ∧ (c ^^ a) = true := by decide

theorem triangle_each_edge_satisfiable :
    (∃ a b : Bool, (a ^^ b) = false) ∧ (∃ b c : Bool, (b ^^ c) = false) ∧
      (∃ c a : Bool, (c ^^ a) = true) := by decide

/-- An edge equation between two distinct vertices has a solution for either right-hand side. -/
theorem edge_satisfiable (r : Bool) : ∃ a b : Bool, (a ^^ b) = r :=
  ⟨false, r, Bool.false_xor r⟩

def bools : List Bool := [false, true]

/-- One edge equation has two solutions on its own two variables. -/
theorem solutions_on_the_edge (r : Bool) :
    ((bools.flatMap fun a => bools.map fun b => (a, b)).filter
      fun t => (t.1 ^^ t.2) == r).length = 2 := by
  cases r <;> decide

/-- The same equation has four solutions among assignments to all three vertices. -/
theorem solutions_on_three_vertices (r : Bool) :
    ((bools.flatMap fun a => bools.flatMap fun b => bools.map fun c => (a, b, c)).filter
      fun t => (t.1 ^^ t.2.1) == r).length = 4 := by
  cases r <;> decide

def parity (b : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => parity b n ^^ b n

theorem path_value (b s : Nat → Bool) (n : Nat) (h : ∀ i, i < n → (s i ^^ s (i + 1)) = b i) :
    s n = (s 0 ^^ parity b n) := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self n)
    have hi := ih fun i k => h i (Nat.lt_succ_of_lt k)
    show s (n + 1) = (s 0 ^^ (parity b n ^^ b n))
    rw [← hn, hi]
    cases s 0 <;> cases parity b n <;> cases s (n + 1) <;> rfl

/-- A cycle `s 0, …, s n = s 0` with edge equations `s i + s (i+1) = b i` over F2 has a
solution exactly when the right-hand sides have even parity. -/
theorem cycle_solvable_iff (b : Nat → Bool) (n : Nat) :
    (∃ s : Nat → Bool, s n = s 0 ∧ ∀ i, i < n → (s i ^^ s (i + 1)) = b i) ↔
      parity b n = false := by
  constructor
  · rintro ⟨s, closed, h⟩
    have k := path_value b s n h
    rw [closed] at k
    revert k
    cases s 0 <;> cases parity b n <;> simp
  · intro even
    refine ⟨parity b, even, fun i _ => ?_⟩
    show (parity b i ^^ (parity b i ^^ b i)) = b i
    cases parity b i <;> cases b i <;> rfl

/-! ## CODA-11 -/

def Standing (evidence grant : Prop) : Prop := evidence ∧ grant

theorem standing_requires_grant {E G : Prop} (h : Standing E G) : G := h.2

theorem evidence_alone_insufficient : ∃ E G : Prop, E ∧ ¬ Standing E G :=
  ⟨True, False, trivial, fun h => h.2⟩

/-- In the model, neither evidence nor grant implies the other. -/
theorem evidence_grant_independent :
    (¬ ∀ E G : Prop, E → G) ∧ ¬ ∀ E G : Prop, G → E :=
  ⟨fun h => h True False trivial, fun h => h False True trivial⟩

/-! ## CODA-24 -/

theorem closed_under_iteration {A : Type u} (E : A → Prop) (step : A → A)
    (closed : ∀ x, E x → E (step x)) (n : Nat) (x : A) (h : E x) : E (Nat.repeat step n x) := by
  induction n with
  | zero => exact h
  | succ n ih => exact closed _ ih

theorem closure_hypothesis_needed :
    ∃ (E : Bool → Prop) (step : Bool → Bool) (x : Bool), E x ∧ ¬ E (Nat.repeat step 1 x) :=
  ⟨fun b => b = false, not, false, rfl, fun h => Bool.noConfusion h⟩

end AnomalonV000.LevelClaims

#print axioms AnomalonV000.LevelClaims.witnessed_distinct
#print axioms AnomalonV000.LevelClaims.detector_pair_distinct
#print axioms AnomalonV000.LevelClaims.image_factor_iff
#print axioms AnomalonV000.LevelClaims.collision_no_factor
#print axioms AnomalonV000.LevelClaims.collision_no_factor_coarsened
#print axioms AnomalonV000.LevelClaims.factoring_observation_separates
#print axioms AnomalonV000.LevelClaims.one_pair_separated_another_left
#print axioms AnomalonV000.LevelClaims.working_member_refutes
#print axioms AnomalonV000.LevelClaims.exhausted_submenu
#print axioms AnomalonV000.LevelClaims.submenu_converse_fails
#print axioms AnomalonV000.LevelClaims.tied_minimum
#print axioms AnomalonV000.LevelClaims.transport_factor
#print axioms AnomalonV000.LevelClaims.triangle_no_global_section
#print axioms AnomalonV000.LevelClaims.triangle_each_edge_satisfiable
#print axioms AnomalonV000.LevelClaims.edge_satisfiable
#print axioms AnomalonV000.LevelClaims.solutions_on_the_edge
#print axioms AnomalonV000.LevelClaims.solutions_on_three_vertices
#print axioms AnomalonV000.LevelClaims.cycle_solvable_iff
#print axioms AnomalonV000.LevelClaims.standing_requires_grant
#print axioms AnomalonV000.LevelClaims.evidence_alone_insufficient
#print axioms AnomalonV000.LevelClaims.evidence_grant_independent
#print axioms AnomalonV000.LevelClaims.closed_under_iteration
#print axioms AnomalonV000.LevelClaims.closure_hypothesis_needed
