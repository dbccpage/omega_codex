/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeBase.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Base discharge: three orbits and one explored state

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `lean4/H3V7N5QF/Basic.lean`, `lean4/H3V7N5QF/Cost.lean`,
`code/xry/orbits.py`, `code/xry/explore.py`, `code/xry/cost.py`.

Live and not restated here: `WitnessedDifference.H3AccountBase`
(`answer_table_zero`, `answer_table_one`, `loop_cost_equals_rounds`) and the
six-term census `checks_g10::h3_close_base_second::base_orbit_census_matches_pin`.
This file is the three-orbit table plus one concrete explored state.
Core Lean only.

The carrier below is self-contained. It is not a port of the source files.
`Reach` only appends a fresh atom: `a`, `b`, and `nTerms` stay fixed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeBase

inductive Orbit where
  | givenA
  | givenB
  | looped
  deriving DecidableEq, Repr

/-- Explored-round cost on the three named orbits. The two anchors cost 0.
The loop costs 1. -/
def costOf : Orbit → Nat
  | .givenA => 0
  | .givenB => 0
  | .looped => 1

def answersAt (c : Nat) : List Orbit :=
  ([.givenA, .givenB, .looped].filter fun o => decide (costOf o = c))

theorem answer_table_zero : answersAt 0 = [.givenA, .givenB] := by
  decide

theorem answer_table_one : answersAt 1 = [.looped] := by
  decide

/-- The loop's cost is the one explored round on this orbit. -/
theorem loop_cost_equals_rounds : costOf .looped = 1 := rfl

/-- One concrete explored state, separate from the three orbits.
`terms` and `assertions` are counts. `destroyed` is the number of destroyed givens.
`round` is the explored round from the arb-only anchor (size 3). -/
structure Explored where
  terms : Nat
  assertions : Nat
  destroyed : Nat
  round : Nat
  deriving DecidableEq, Repr

/-- Size of the arb-only anchor: two terms and one assertion. -/
def anchorSize : Nat := 3

/-- Terms + assertions − anchor size + 2 · destroyed givens. -/
def costOfExplored (s : Explored) : Nat :=
  s.terms + s.assertions - anchorSize + 2 * s.destroyed

/-- Both directions on the two named terms, nothing destroyed, one explored round. -/
def exploredBoth : Explored := ⟨2, 2, 0, 1⟩

/-- Lower bound on this one explored state.
Task: reach the both-directions state from the arb-only anchor.
Comparison class: this one recorded state, not the six-term census.
Cost measure: explored rounds, set beside terms + assertions − anchor size + 2 · destroyed givens.
-/
theorem explored_cost_equals_round : costOfExplored exploredBoth = exploredBoth.round := rfl

/-- No term is related to itself. -/
def Legal (R : Bool → Bool → Prop) : Prop := ∀ x, ¬ R x x

/-- A legal asserting that holds of `a` and `b` has those two names apart. -/
theorem given_distinct {R : Bool → Bool → Prop} (h : Legal R) {a b : Bool}
    (hab : R a b) : a ≠ b := by
  intro eq
  exact h a (eq.symm ▸ hab)

/-- What is asserted after each name `x` is replaced by `q x`. -/
def Image (q : Bool → Bool) (R : Bool → Bool → Prop) : Bool → Bool → Prop :=
  fun x' y' => ∃ x y, q x = x' ∧ q y = y' ∧ R x y

/-- An image has some loop exactly when `q` sends both ends of an asserted pair together. -/
theorem image_loop_iff (q : Bool → Bool) (R : Bool → Bool → Prop) :
    (∃ w, Image q R w w) ↔ ∃ x y, R x y ∧ q x = q y := by
  constructor
  · intro h
    rcases h with ⟨w, x, y, hx, hy, hR⟩
    exact ⟨x, y, hR, Eq.trans hx (Eq.symm hy)⟩
  · intro h
    rcases h with ⟨x, y, hR, hq⟩
    exact ⟨q x, x, y, rfl, Eq.symm hq, hR⟩

/-- Replace `v` by `u`. Every other name stays. -/
def merge (u v x : Bool) : Bool := if x = v then u else x

/-- On a legal asserting, `merge u v` loops exactly when `R u v` or `R v u`.
Case split on the two Bool names. -/
theorem identification_obstructed_iff {R : Bool → Bool → Prop} (hL : Legal R) (u v : Bool) :
    (∃ w, Image (merge u v) R w w) ↔ (R u v ∨ R v u) := by
  constructor
  · intro hloop
    rcases (image_loop_iff (merge u v) R).1 hloop with ⟨x, y, hR, hq⟩
    cases x <;> cases y
    · exact False.elim (hL false hR)
    · cases u <;> cases v
      · cases hq
      · exact Or.inl hR
      · exact Or.inr hR
      · cases hq
    · cases u <;> cases v
      · cases hq
      · exact Or.inr hR
      · exact Or.inl hR
      · cases hq
    · exact False.elim (hL true hR)
  · intro hdir
    have hsame : merge u v u = merge u v v := by
      cases u <;> cases v <;> rfl
    cases hdir with
    | inl huv =>
      exact (image_loop_iff (merge u v) R).2 ⟨u, v, huv, hsame⟩
    | inr hvu =>
      exact (image_loop_iff (merge u v) R).2 ⟨v, u, hvu, Eq.symm hsame⟩

/-- Finite carrier: two named terms, a term count, and a list of asserted pairs. -/
structure St where
  a : Nat
  b : Nat
  nTerms : Nat
  atoms : List (Nat × Nat)

def size (s : St) : Nat := s.nTerms + s.atoms.length

/-- `0` when `(x, y)` is asserted, `1` when it is absent. -/
def miss (s : St) (x y : Nat) : Nat :=
  if (x, y) ∈ s.atoms then 0 else 1

def lostA (s : St) : Nat :=
  if s.a = s.b then 2 else miss s s.a s.b

def lostB (s : St) : Nat :=
  if s.a = s.b then 3 else miss s s.a s.b + miss s s.b s.a

def costA (s : St) : Nat := size s + 2 * lostA s

def costB (s : St) : Nat := size s + 2 * lostB s

/-- Arb only: terms `0` and `1`, two terms, atom `(0, 1)`. -/
def givenA : St where
  a := 0
  b := 1
  nTerms := 2
  atoms := [(0, 1)]

/-- Arb and bra: the same terms, atoms `(0, 1)` and `(1, 0)`. -/
def givenB : St where
  a := 0
  b := 1
  nTerms := 2
  atoms := [(0, 1), (1, 0)]

theorem costA_givenA : costA givenA = 3 := by decide

theorem costB_givenB : costB givenB = 4 := by decide

theorem lostA_givenA : lostA givenA = 0 := by decide

theorem lostB_givenB : lostB givenB = 0 := by decide

theorem miss_of_mem {s : St} {x y : Nat} (h : (x, y) ∈ s.atoms) : miss s x y = 0 := by
  unfold miss
  rw [if_pos h]

/-- Append one atom. `a`, `b`, and `nTerms` stay as they were. -/
def appendAtom (s : St) (x y : Nat) : St where
  a := s.a
  b := s.b
  nTerms := s.nTerms
  atoms := s.atoms ++ [(x, y)]

theorem appendAtom_length (s : St) (x y : Nat) :
    (appendAtom s x y).atoms.length = s.atoms.length + 1 := by
  unfold appendAtom
  rw [List.length_append, List.length_singleton]

/-- `Reach s t n`: `n` fresh atoms appended to `s`, yielding `t`.
Each step requires the pair to be absent and lengthens `atoms` by 1.
`a`, `b`, and `nTerms` are unchanged. -/
inductive Reach : St → St → Nat → Prop where
  | zero (s : St) : Reach s s 0
  | addAtom {s t : St} {n x y : Nat} (prev : Reach s t n) (fresh : (x, y) ∉ t.atoms) :
      Reach s (appendAtom t x y) (n + 1)

theorem reach_anchor {s t : St} {n : Nat} (h : Reach s t n) :
    t.a = s.a ∧ t.b = s.b ∧ t.nTerms = s.nTerms ∧
      t.atoms.length = s.atoms.length + n ∧
      (∀ p, p ∈ s.atoms → p ∈ t.atoms) := by
  induction h with
  | zero =>
    exact ⟨rfl, rfl, rfl, rfl, fun _ hp => hp⟩
  | addAtom prev _ ih =>
    rcases ih with ⟨ha, hb, hn, hlen, hsub⟩
    refine ⟨ha, hb, hn, ?_, ?_⟩
    · rw [appendAtom_length, hlen]
      exact Nat.add_assoc _ _ _
    · intro p hp
      exact List.mem_append_left _ (hsub p hp)

/-- Lower bound for the arb-only anchor.
Task: from `givenA`, append fresh atoms, with `a`, `b`, and `nTerms` held fixed.
Comparison class: states `Reach givenA t n`. This inductive only adds atoms.
It is not the source step relation and not the six-term census.
Cost measure: `costA t = size t + 2 * lostA t`, set beside `n + 3`.
Along this inductive `lostA` stays 0 and `size` grows by `n`. -/
theorem fewest_changes_lower_A {t : St} {n : Nat} (h : Reach givenA t n) :
    costA t ≤ n + 3 := by
  rcases reach_anchor h with ⟨ha, hb, hn, hlen, hsub⟩
  have hab0 : (0, 1) ∈ givenA.atoms := List.Mem.head []
  have hpair : (t.a, t.b) ∈ t.atoms := by
    rw [ha, hb]
    exact hsub (0, 1) hab0
  have hne : t.a ≠ t.b := by
    rw [ha, hb]
    decide
  have hlost : lostA t = 0 := by
    unfold lostA
    rw [if_neg hne]
    exact miss_of_mem hpair
  have hn2 : t.nTerms = 2 := by
    rw [hn]
    rfl
  have hlen1 : t.atoms.length = n + 1 := by
    have h1 : givenA.atoms.length = 1 := by decide
    rw [hlen, h1]
    omega
  unfold costA size
  rw [hlost, hn2, hlen1]
  omega

/-- Lower bound for the anchor that has both directions.
Task: from `givenB`, append fresh atoms, with `a`, `b`, and `nTerms` held fixed.
Comparison class: states `Reach givenB t n`. This inductive only adds atoms.
It is not the source step relation and not the six-term census.
Cost measure: `costB t = size t + 2 * lostB t`, set beside `n + 4`.
Along this inductive `lostB` stays 0 and `size` grows by `n`. -/
theorem fewest_changes_lower_B {t : St} {n : Nat} (h : Reach givenB t n) :
    costB t ≤ n + 4 := by
  rcases reach_anchor h with ⟨ha, hb, hn, hlen, hsub⟩
  have hab0 : (0, 1) ∈ givenB.atoms := List.Mem.head [(1, 0)]
  have hba0 : (1, 0) ∈ givenB.atoms := List.Mem.tail (0, 1) (List.Mem.head [])
  have hab : (t.a, t.b) ∈ t.atoms := by
    rw [ha, hb]
    exact hsub (0, 1) hab0
  have hba : (t.b, t.a) ∈ t.atoms := by
    rw [ha, hb]
    exact hsub (1, 0) hba0
  have hne : t.a ≠ t.b := by
    rw [ha, hb]
    decide
  have hlost : lostB t = 0 := by
    unfold lostB
    rw [if_neg hne, miss_of_mem hab, miss_of_mem hba]
  have hn2 : t.nTerms = 2 := by
    rw [hn]
    rfl
  have hlen2 : t.atoms.length = 2 + n := by
    have h2 : givenB.atoms.length = 2 := by decide
    rw [hlen, h2]
  unfold costB size
  rw [hlost, hn2, hlen2]
  omega

section GivenNames

local instance : OfNat Bool 0 where
  ofNat := false

local instance : OfNat Bool 1 where
  ofNat := true

/-- Bool reading of the single `givenA` atom `(0, 1)`. -/
def arbOnly (x y : Bool) : Prop := x = 0 ∧ y = 1

/-- `merge 0 1` sends both names to `0`. The image of the `givenA` atom is `(0, 0)`. -/
theorem identify_given_loops :
    merge 0 1 0 = 0 ∧ merge 0 1 1 = 0 ∧
      (merge 0 1 0, merge 0 1 1) = (0, 0) ∧
        Image (merge 0 1) arbOnly 0 0 := by
  exact ⟨rfl, rfl, rfl, ⟨0, 1, rfl, rfl, ⟨rfl, rfl⟩⟩⟩

end GivenNames

end WitnessedDifference.H3DischargeBase
