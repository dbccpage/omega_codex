import Aleph.«1.1.0.0.127.OmegaHandoff»
import Aleph.«1.1.0.0.168.Succession»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/OmegaPaths.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# One agreed edge, two readings of a composite

Companion to OmegaOne, omega_codex at 04dd962fe2e1b9772f60f4526ba4059346f6fe87.
The formation rule for the local endpoint type uses two names on agreed sheets.
The path grammar, its empty path, and concatenation come from the repository.
Edges here are propositions on pairs, so a parallel pair has at most one edge proof.
The history reading retains the sequence of vertices. The endpoint reading retains
only reachability at the specified endpoints.
-/
set_option autoImplicit false
namespace WitnessedDifference.OmegaPaths

open WitnessedDifference (FinitePath)
open WitnessedDifference.OmegaHandoff (Sheet Matches accepts edge_iff)
open Aleph.Unpointed (Unpointed)

def IsEnd (p : Nat × Nat) (n : Nat) : Prop := n = p.1 ∨ n = p.2
abbrev EndOf (p : Nat × Nat) := {n : Nat // IsEnd p n}

theorem sheets_agree_on_end_type {p q : Nat × Nat} (h : Matches p q) (n : Nat) :
    IsEnd p n ↔ IsEnd q n := by
  unfold IsEnd
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
  · rw [ha, hb, or_comm]

def first (p : Nat × Nat) : EndOf p := ⟨p.1, Or.inl rfl⟩
def second (p : Nat × Nat) : EndOf p := ⟨p.2, Or.inr rfl⟩

theorem distinct_ends {p : Nat × Nat} (apart : p.1 ≠ p.2) : first p ≠ second p :=
  fun h => apart (congrArg Subtype.val h)

universe u
structure CategoryOn (X : Type) where
  Hom : X → X → Sort u
  id : (x : X) → Hom x x
  comp : {x y z : X} → Hom x y → Hom y z → Hom x z
  left_id : ∀ {x y : X} (f : Hom x y), comp (id x) f = f
  right_id : ∀ {x y : X} (f : Hom x y), comp f (id y) = f
  assoc : ∀ {x y z t : X} (f : Hom x y) (g : Hom y z) (h : Hom z t),
    comp (comp f g) h = comp f (comp g h)

variable {X : Type} {R : X → X → Prop}

private theorem append_idle {x y : X} (p : FinitePath R x y) :
    p.append (.nil y) = p := by
  induction p with
  | nil => rfl
  | cons step tail ih => exact congrArg (FinitePath.cons step) ih

def historyCategory (R : X → X → Prop) : CategoryOn.{1} X where
  Hom := FinitePath R
  id := FinitePath.nil
  comp := FinitePath.append
  left_id _ := rfl
  right_id := append_idle
  assoc := FinitePath.append_assoc

def endpointCategory (R : X → X → Prop) : CategoryOn.{0} X where
  Hom x y := Nonempty (FinitePath R x y)
  id x := ⟨.nil x⟩
  comp := fun ⟨p⟩ ⟨q⟩ => ⟨p.append q⟩
  left_id _ := rfl
  right_id _ := rfl
  assoc _ _ _ := rfl

theorem forget {x y : X} (p : FinitePath R x y) : (endpointCategory R).Hom x y := ⟨p⟩

theorem forget_id (x : X) : forget (R := R) (.nil x) = (endpointCategory R).id x := rfl

theorem forget_comp {x y z : X} (p : FinitePath R x y) (q : FinitePath R y z) :
    forget (p.append q) = (endpointCategory R).comp (forget p) (forget q) := rfl

def single {x y : X} (edge : R x y) : FinitePath R x y := .cons edge (.nil y)

section FreeCategory
variable {Y : Type} (C : CategoryOn Y) (obj : X → Y)
    (edgeMap : ∀ {x y : X}, R x y → C.Hom (obj x) (obj y))

/-- Extend a reading of each generating edge to all finite paths. -/
def extend : {x y : X} → FinitePath R x y → C.Hom (obj x) (obj y)
  | _, _, .nil x => C.id (obj x)
  | _, _, .cons step tail => C.comp (edgeMap step) (extend tail)

theorem extend_id (x : X) :
    extend C obj edgeMap (.nil x) = C.id (obj x) := rfl

theorem extend_single {x y : X} (s : R x y) :
    extend C obj edgeMap (single s) = edgeMap s := C.right_id _

theorem extend_comp {x y z : X} (p : FinitePath R x y) (q : FinitePath R y z) :
    extend C obj edgeMap (p.append q) =
      C.comp (extend C obj edgeMap p) (extend C obj edgeMap q) := by
  induction p with
  | nil x => exact (C.left_id _).symm
  | cons step tail ih =>
    change C.comp (edgeMap step) (extend C obj edgeMap (tail.append q)) =
      C.comp (C.comp (edgeMap step) (extend C obj edgeMap tail)) (extend C obj edgeMap q)
    rw [ih, C.assoc]

/-- Any reading preserving identities and composition and agreeing on the edges
agrees pointwise on every path. -/
theorem extend_unique
    (readPath : ∀ {x y : X}, FinitePath R x y → C.Hom (obj x) (obj y))
    (readId : ∀ x : X, readPath (FinitePath.nil x) = C.id (obj x))
    (readEdge : ∀ {x y : X} (s : R x y), readPath (single s) = edgeMap s)
    (readComp : ∀ {x y z : X} (p : FinitePath R x y) (q : FinitePath R y z),
      readPath (p.append q) = C.comp (readPath p) (readPath q))
    {x y : X} (p : FinitePath R x y) : readPath p = extend C obj edgeMap p := by
  induction p with
  | nil x => exact readId x
  | cons step tail ih =>
    calc
      readPath (.cons step tail) = readPath ((single step).append tail) := rfl
      _ = C.comp (readPath (single step)) (readPath tail) := readComp _ _
      _ = C.comp (edgeMap step) (extend C obj edgeMap tail) := by rw [readEdge, ih]
      _ = extend C obj edgeMap (.cons step tail) := rfl
end FreeCategory

section EndpointReading
variable {Y : Type} (C : CategoryOn Y) (obj : Bool → Y)
    (out : C.Hom (obj false) (obj true)) (back : C.Hom (obj true) (obj false))

/-- Coordinates for the two recorded names; exchanging names exchanges the two
round-trip equations. There is a single arrow per ordered pair in the endpoint reading. -/
private def entry : (i j : Bool) → C.Hom (obj i) (obj j)
  | false, false => C.id (obj false)
  | false, true => out
  | true, false => back
  | true, true => C.id (obj true)

/-- A composition-preserving endpoint reading exists precisely when the two
generating arrows undo each other on both sides. The arbitrary target is C. -/
theorem endpoint_reading_iff :
    (∃ E : (i j : Bool) → C.Hom (obj i) (obj j),
      (∀ i, E i i = C.id (obj i)) ∧ E false true = out ∧ E true false = back ∧
      ∀ i j k, C.comp (E i j) (E j k) = E i k) ↔
    C.comp out back = C.id (obj false) ∧ C.comp back out = C.id (obj true) := by
  constructor
  · rintro ⟨E, hid, ho, hb, hc⟩
    constructor
    · calc
        C.comp out back = C.comp (E false true) (E true false) := by rw [ho, hb]
        _ = E false false := hc _ _ _
        _ = C.id _ := hid _
    · calc
        C.comp back out = C.comp (E true false) (E false true) := by rw [ho, hb]
        _ = E true true := hc _ _ _
        _ = C.id _ := hid _
  · rintro ⟨h₀, h₁⟩
    refine ⟨entry C obj out back, ?_, rfl, rfl, ?_⟩
    · intro i
      cases i <;> rfl
    · intro i j k
      cases i <;> cases j <;> cases k <;>
        first | exact C.left_id _ | exact C.right_id _ | exact h₀ | exact h₁

end EndpointReading

def roundTrip {a b : X} (out : R a b) (back : R b a) : FinitePath R a a :=
  .cons out (.cons back (.nil a))

/-- Only a forward and a return edge are used. Both path readings have the same objects. -/
theorem roundTrip_readings {a b : X} (out : R a b) (back : R b a) :
    roundTrip out back ≠ FinitePath.nil a ∧
    forget (roundTrip out back) = forget (R := R) (.nil a) := by
  constructor
  · intro h
    cases h
  · rfl

def partnerStep (S : Unpointed) (a b : S.H) : Prop := S.ends.swap a = b

theorem unpointed_roundTrip (S : Unpointed) (x : S.H) :
    let out : partnerStep S x (S.ends.swap x) := rfl
    let back : partnerStep S (S.ends.swap x) x := S.ends.invol x
    roundTrip out back ≠ FinitePath.nil x ∧
      forget (roundTrip out back) = forget (R := partnerStep S) (.nil x) :=
  roundTrip_readings _ _

/-- The edge reading of OmegaOne treats the two recorded names symmetrically. -/
def Along (p : Nat × Nat) (x y : EndOf p) : Prop :=
  (x = first p ∧ y = second p) ∨ (x = second p ∧ y = first p)

theorem forward (p : Nat × Nat) : Along p (first p) (second p) := Or.inl ⟨rfl, rfl⟩
theorem backward (p : Nat × Nat) : Along p (second p) (first p) := Or.inr ⟨rfl, rfl⟩

/-- Every accepted edge licenses two distinct local endpoint terms and the test.
Swapping their order on the second sheet preserves all endpoint membership judgments.
Coverage of any wider carrier is unused. -/
theorem accepted_edge_test (l r : Sheet) (h : accepts .edge l r = true) :
    ∃ p q : Nat × Nat, l.edge = some p ∧ r.edge = some q ∧
      (∀ n, IsEnd p n ↔ IsEnd q n) ∧ first p ≠ second p ∧
      roundTrip (forward p) (backward p) ≠ FinitePath.nil (first p) ∧
      forget (roundTrip (forward p) (backward p)) =
        forget (R := Along p) (.nil (first p)) := by
  obtain ⟨_, p, q, hl, hr, hp, _, same⟩ := (edge_iff l r).mp h
  exact ⟨p, q, hl, hr, sheets_agree_on_end_type same, distinct_ends hp,
    roundTrip_readings (forward p) (backward p)⟩

#print axioms sheets_agree_on_end_type
#print axioms historyCategory
#print axioms endpointCategory
#print axioms extend_comp
#print axioms extend_unique
#print axioms endpoint_reading_iff
#print axioms forget_comp
#print axioms roundTrip_readings
#print axioms unpointed_roundTrip
#print axioms accepted_edge_test

end WitnessedDifference.OmegaPaths
