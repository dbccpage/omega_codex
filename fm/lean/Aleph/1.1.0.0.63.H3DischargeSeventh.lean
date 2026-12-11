/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeSeventh.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
Seventh discharge on counted states.

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `lean4/Seventh/State.lean`, `lean4/Seventh/Step.lean`,
`lean4/Seventh/Compare.lean`, `lean4/Seventh/Rename.lean`,
`lean4/Seventh/Cost.lean`, `paper/seventh/claim_ledger.md`,
`code/seventh/cost.py`.

Task: reach `n` terms and `m` assertions from `(0, 0)`, and add `n` terms
and `m` assertions from a state that already has a term.
Comparison class: add a term, or add an assertion when a term is already there.
Cost measure: the number of those changes.
On a target with `m = 0` or `0 < n`, that number from `(0, 0)` is `n + m`.
From a state that already has a term, the added terms plus the added
assertions are that number.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeSeventh

abbrev State := Nat × Nat

def size (s : State) : Nat := s.1 + s.2

def empty : State := (0, 0)

theorem empty_size : size empty = 0 := rfl

theorem state_size (n m : Nat) : size (n, m) = n + m := rfl

inductive Step : State → State → Prop where
  | addTerm (n m : Nat) : Step (n, m) (n + 1, m)
  | addAssertion (n m : Nat) (hn : 0 < n) : Step (n, m) (n, m + 1)

theorem size_step {s t : State} (h : Step s t) : size t = size s + 1 := by
  cases h with
  | addTerm n m => exact Nat.add_right_comm n 1 m
  | addAssertion n m _ => exact Nat.add_assoc n m 1

theorem first_change_adds_term {t : State} (h : Step empty t) : t = (1, 0) := by
  cases h
  case addTerm => rfl
  case addAssertion hn => exact False.elim (Nat.not_lt_zero 0 hn)

inductive Reach : State → State → Nat → Prop where
  | zero (s : State) : Reach s s 0
  | step {s t u : State} {k : Nat} : Reach s t k → Step t u → Reach s u (k + 1)

theorem size_reach {s t : State} {k : Nat} (h : Reach s t k) : size t = size s + k := by
  induction h with
  | zero => rfl
  | step _ st ih =>
    rw [size_step st, ih]
    omega

theorem Reach.trans {s t u : State} {a b : Nat} (h1 : Reach s t a) (h2 : Reach t u b) :
    Reach s u (a + b) := by
  induction h2 with
  | zero => exact h1
  | step _ st ih => exact Reach.step ih st

theorem add_eq_zero {a b : Nat} (h : a + b = 0) : a = 0 ∧ b = 0 := by
  cases a with
  | zero =>
    cases b with
    | zero => exact And.intro rfl rfl
    | succ b =>
      exact False.elim (Nat.succ_ne_zero b ((Nat.zero_add (Nat.succ b)).symm.trans h))
  | succ a =>
    exact False.elim
      (Nat.succ_ne_zero (a + b) ((Nat.add_right_comm a 1 b).symm.trans h))

theorem reach_empty_iff {s : State} {k : Nat} :
    Reach s empty k ↔ s = empty ∧ k = 0 := by
  constructor
  · intro h
    have hz : size s + k = 0 := (size_reach h).symm
    have hk := add_eq_zero hz
    have hp := add_eq_zero hk.1
    exact And.intro (Prod.ext hp.1 hp.2) hk.2
  · intro h
    have hs : s = empty := h.1
    have hk : k = 0 := h.2
    cases hs
    cases hk
    exact Reach.zero empty

theorem reach_add_terms_at (n m a : Nat) : Reach (n, m) (n + a, m) a := by
  induction a with
  | zero => exact Reach.zero (n, m)
  | succ a ih => exact Reach.step ih (Step.addTerm (n + a) m)

theorem reach_add_asserts (n m b : Nat) (hn : 0 < n) : Reach (n, m) (n, m + b) b := by
  induction b with
  | zero => exact Reach.zero (n, m)
  | succ b ih => exact Reach.step ih (Step.addAssertion n (m + b) hn)

theorem pos_add_right {n a : Nat} (h : 0 < n) : 0 < n + a :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right n a)

theorem length_eq_gap {s t : State} {k gap : Nat} (h : Reach s t k)
    (hg : size t = size s + gap) : k = gap := by
  have hs := size_reach h
  have hsame : size s + gap = size s + k := by rw [← hg, hs]
  exact (Nat.add_left_cancel hsame).symm

theorem added_gap (n0 m0 a b : Nat) :
    size (n0 + a, m0 + b) = size (n0, m0) + (a + b) := by
  show (n0 + a) + (m0 + b) = (n0 + m0) + (a + b)
  omega

theorem reach_from_empty (n m : Nat) (h : m = 0 ∨ 0 < n) : Reach empty (n, m) (n + m) := by
  cases h with
  | inl hm =>
    cases hm
    have hr := reach_add_terms_at 0 0 n
    rw [Nat.zero_add] at hr
    exact hr
  | inr hn =>
    have hterms := reach_add_terms_at 0 0 n
    rw [Nat.zero_add] at hterms
    have hasserts := reach_add_asserts n 0 m hn
    rw [Nat.zero_add] at hasserts
    exact Reach.trans hterms hasserts

theorem fewest_changes7_has_term (n0 m0 n m : Nat) (h0 : 0 < n0) :
    Reach (n0, m0) (n0 + n, m0 + m) (n + m) ∧
      ∀ k, Reach (n0, m0) (n0 + n, m0 + m) k → k = n + m := by
  have hterms := reach_add_terms_at n0 m0 n
  have hasserts := reach_add_asserts (n0 + n) m0 m (pos_add_right h0)
  have hreach := Reach.trans hterms hasserts
  exact And.intro hreach (fun k hk => length_eq_gap hk (added_gap n0 m0 n m))

theorem fewest_from_empty (n m : Nat) (h : m = 0 ∨ 0 < n) :
    Reach empty (n, m) (n + m) ∧ ∀ k, Reach empty (n, m) k → k = n + m := by
  have hreach := reach_from_empty n m h
  have hgap : size (n, m) = size empty + (n + m) := (Nat.zero_add (n + m)).symm
  exact And.intro hreach (fun k hk => length_eq_gap hk hgap)

theorem fewest_changes7 (n m : Nat) (h : m = 0 ∨ 0 < n) :
    (Reach empty (n, m) (n + m) ∧ ∀ k, Reach empty (n, m) k → k = n + m) ∧
      ∀ n0 m0, 0 < n0 →
        Reach (n0, m0) (n0 + n, m0 + m) (n + m) ∧
          ∀ k, Reach (n0, m0) (n0 + n, m0 + m) k → k = n + m :=
  And.intro (fewest_from_empty n m h) (fun n0 m0 h0 => fewest_changes7_has_term n0 m0 n m h0)

theorem zero_terms_only_empty {t : State} {k : Nat} (h : Reach empty t k) (hn : t.1 = 0) :
    t.2 = 0 := by
  induction h with
  | zero => rfl
  | step _ st _ih =>
    cases st with
    | addTerm n _m => exact False.elim (Nat.succ_ne_zero n hn)
    | addAssertion n _m hpos => exact False.elim (Nat.not_lt_zero 0 (hn ▸ hpos))

theorem no_asserts_from_empty (m : Nat) (hm : 0 < m) (k : Nat) : ¬ Reach empty (0, m) k := by
  intro h
  have hz : m = 0 := zero_terms_only_empty h rfl
  exact False.elim (Nat.not_lt_zero 0 (hz ▸ hm))

inductive TermName where
  | c0
  | c1
  deriving DecidableEq

def swapName : TermName → TermName
  | .c0 => .c1
  | .c1 => .c0

structure Named2 where
  n : Nat
  m : Nat
  t0 : TermName
  t1 : TermName

def namedSize (s : Named2) : Nat := s.n + s.m

def swapNamed (s : Named2) : Named2 :=
  { s with t0 := swapName s.t0, t1 := swapName s.t1 }

def twoState : Named2 := { n := 2, m := 4, t0 := .c0, t1 := .c1 }

theorem rename :
    (swapNamed twoState).n = 2 ∧
      (swapNamed twoState).t0 = TermName.c1 ∧
        (swapNamed twoState).t1 = TermName.c0 ∧
          namedSize (swapNamed twoState) = namedSize twoState ∧
            namedSize twoState = twoState.n + twoState.m := by
  decide

/-- Sixth cost from `arb` with `bra` absent, names on one term.
`lost = 2 - min(loop, 1)` and the given size is 3, so the length is
`n + m + 2 * lost - 3`. The potential is `n + m + 2 * lost`. -/
def sixthLoopCost (n m loop : Nat) : Nat :=
  n + m + 2 * (2 - min loop 1) - 3

def sixthPotential (n m loop : Nat) : Nat :=
  n + m + 2 * (2 - min loop 1)

theorem compare_one_term :
    size (1, 0) = 1 ∧
      sixthLoopCost 1 0 0 = 2 ∧
        sixthPotential 1 0 0 = 5 ∧
          size (1, 0) ≠ sixthLoopCost 1 0 0 ∧
            size (1, 0) ≠ sixthPotential 1 0 0 := by
  decide

end WitnessedDifference.H3DischargeSeventh
