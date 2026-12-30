import Init
import «000_FoundationalDistinction»

/-!
# 005 — Structural acquisition

Recovered from:

* `foundations_v3.1.md` FL020 (obstruction does not imply invention),
  F240 (two-evaluation inexpressibility certificate).
* `foundations_v3.md` F366 (reachable protection is not universal
  preservation).
* `foundations_v4.md` FL327 (obstruction removal is not monotone in
  executable capability under cost).

Uses the generative machinery of `000_FoundationalDistinction`
(`Generated2`, `Closed2`, `generated2_subset_closed`).

Status: PROVED.

AuthorityEffect: None.
-/

namespace Anomalon.Recovered

/-! ## FL020 — obstruction does not imply invention -/

inductive Three where
  | z | o | t
  deriving DecidableEq, Repr

def gThree : Three → Three := fun v => match v with
  | .z => .o | .o => .o | .t => .t

def seed0 (v : Three) : Prop := v = .z

def inv01 (v : Three) : Prop := v = .z ∨ v = .o

def fl020Ops : List (Three → Three → Three) :=
  [fun u _ => gThree u, fun _ _ => .z, fun _ _ => .o]

theorem inv01_closed : Closed2 fl020Ops inv01 := by
  intro op hop u v hu hv
  simp only [fl020Ops, List.mem_cons, List.not_mem_nil] at hop
  rcases hop with rfl | rfl | rfl | h
  · cases u with
    | z => exact Or.inr rfl
    | o => exact Or.inr rfl
    | t => rcases hu with hc | hc <;> exact Three.noConfusion hc
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact h.elim

theorem seeds0_inv01 (v : Three) (h : seed0 v) : inv01 v := Or.inl h

/-- **FL020**: `gThree` breaks the invariant `{z}` (it maps `z` outside),
yet the target `t` is still not generated from `{z}` — breaking a
blocking invariant does not make the target reachable; the closed
invariant `inv01` still excludes it.  An invention remains required. -/
theorem fl020_invention_still_needed :
    ¬ Generated2 seed0 fl020Ops .t := by
  intro hgen
  have hI : inv01 .t :=
    generated2_subset_closed seeds0_inv01 inv01_closed _ hgen
  rcases hI with hc | hc <;> exact Three.noConfusion hc

/-! ## F366 — reachable protection is not universal preservation -/

inductive Four where
  | a | b | c | d
  deriving DecidableEq, Repr

def gFour : Four → Four := fun v => match v with
  | .a => .b | .b => .b | .c => .d | .d => .d

def protected4 (v : Four) : Prop := v = .a ∨ v = .b ∨ v = .c

def seed4 (v : Four) : Prop := v = .a

def f366Ops : List (Four → Four → Four) := [fun u _ => gFour u]

theorem f366_reaches_target_within_protected :
    Generated2 seed4 f366Ops .b ∧ protected4 .b := by
  have hseed : seed4 .a := rfl
  exact ⟨Generated2.step2 (List.Mem.head [])
    (Generated2.seed hseed) (Generated2.seed hseed),
   Or.inr (Or.inl rfl)⟩

/-- **F366**: the closure of `{a}` under `gFour` stays inside the
protected set and reaches the target `b`, yet `gFour` does not preserve
the protected set universally (`gFour c = d ∉ P`) — filtering candidate
generators by universal preservation deletes valid solutions. -/
theorem f366_not_universally_preserved :
    ¬ ∀ v, protected4 v → protected4 (gFour v) := by
  intro h
  rcases h .c (Or.inr (Or.inr rfl)) with hc | hc | hc <;>
    exact Four.noConfusion hc

/-! ## FL327 — acquisition is not monotone in executable capability -/

/-- **FL327**: with budget `2` the demand is directly executable at cost
`1`; acquiring a new interface at cost `2` leaves `0`, and the direct
execution (total `3`) no longer fits — structural acquisition is not
immediate executable improvement, and must be evaluated over an explicit
resource horizon. -/
theorem fl327_acquisition_not_monotone :
    (1 ≤ 2) ∧ (¬ (2 + 1 ≤ 2)) := by
  decide

/-! ## F240 — a two-evaluation inexpressibility certificate -/

def bAnd (f g : Bool → Bool) : Bool → Bool := fun x => f x && g x

def bOr (f g : Bool → Bool) : Bool → Bool := fun x => f x || g x

def bFalse : Bool → Bool := fun _ => false

def bTrue : Bool → Bool := fun _ => true

def bId : Bool → Bool := fun x => x

def bOps : List ((Bool → Bool) → (Bool → Bool) → (Bool → Bool)) :=
  [bAnd, bOr, fun _ _ => bFalse, fun _ _ => bTrue]

def bSeed (f : Bool → Bool) : Prop :=
  f = bFalse ∨ f = bTrue ∨ f = bId

/-- The monotonicity invariant: `f false ≤ f true`. -/
def monotone1 (f : Bool → Bool) : Prop :=
  f false = false ∨ f true = true

theorem bOps_closed : Closed2 bOps monotone1 := by
  intro op hop u v hu hv
  simp only [bOps, List.mem_cons, List.not_mem_nil] at hop
  rcases hop with rfl | rfl | rfl | rfl | h
  · rcases hu with h1 | h1 <;> rcases hv with h2 | h2 <;>
      simp [bAnd, monotone1, h1, h2]
  · rcases hu with h1 | h1 <;> rcases hv with h2 | h2 <;>
      simp [bOr, monotone1, h1, h2]
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact h.elim

theorem bSeeds_monotone (f : Bool → Bool) (h : bSeed f) : monotone1 f := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **F240 (n = 1 instance)**: negation is not generated from the
constants, identity and pointwise AND/OR — certified by the two
evaluations `(f false, f true)`: every generated function is monotone in
one variable, `not` is not.  Two evaluations certify inexpressibility
over `2^(2^n)` functions without enumeration. -/
theorem f240_negation_not_generated :
    ¬ Generated2 bSeed bOps (fun x => !x) := by
  intro hgen
  have hI : monotone1 (fun x => !x) :=
    generated2_subset_closed bSeeds_monotone bOps_closed _ hgen
  rcases hI with hc | hc <;> exact Bool.noConfusion hc

end Anomalon.Recovered

#print axioms Anomalon.Recovered.fl020_invention_still_needed
#print axioms Anomalon.Recovered.f366_reaches_target_within_protected
#print axioms Anomalon.Recovered.f366_not_universally_preserved
#print axioms Anomalon.Recovered.f240_negation_not_generated
