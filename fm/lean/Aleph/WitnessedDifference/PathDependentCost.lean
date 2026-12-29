/-!
# Path-dependent cost: additive costs, exactness, and where order can be priced

Core-only reconstruction of the legacy repository `19L57G1` (revision
`217130a61a1c591d42f746f7508ffa27b6f7b03b`), from these paths:
`research/path_dependent_cost/lean/PathDependentCost/Cochain.lean`,
`textbook/path_lab/11_local_agreement_and_global_values.md`,
`textbook/path_lab/costs_lean.py`,
`research/reach_additivity/lean/ReachAdditivity/Additive.lean`.

Layer: formal distinction. It states which costs over a one-item-at-a-time action are
additive, which are exact (a difference of a state functional), and gives small decided
countermodels where an additive cost is not exact. It is not a performed witnessing, makes
no claim about any real process, and has no physics reading.

Carried, with the theorems:
- additive costs are exactly edge weightings: the empty route is free
  (`additive_empty_zero`), an additive cost is the edge sum of its single-move restriction
  (`additive_eq_edgeSum`), every edge sum is additive (`edgeSum_additive`);
- exact costs agree on equal-endpoint routes (`exact_agrees_on_routes`), so two such routes
  with different totals refute exactness for every state functional (`not_exact_of_routes`);
- directed closed walks are stationary when the order is transitive, antisymmetric and
  every move is non-decreasing (`closed_walk_stationary`; reflexivity is not used);
- the commit-span countermodel on `Nat x Bool` (`span_square_commutes`, `span_early`,
  `span_late`, `span_prices_order`, `span_additive`, `span_not_exact`, `span_reads_state`,
  `unit_count_blind`);
- a minimal local passage machine (budget and license writes): the state-change count is
  closed on every commuting square (`writes_closed`), not exact (`writes_not_exact`), and
  the budget return loop is closed at cost 2 and no chain of adjacent commuting swaps
  joins it to any history of cost 0, the empty one included (`cannot_erase_loop`, by the
  cost invariant `cell_cost`; `cell_length` and `nonempty_not_erased` are the separate, general
  length fact that holds for every nonempty history and is not specific to the loop);
- the `Nat` truncated-subtraction countermodel (`natDiff_not_additive`) and additivity of
  the truncated difference under an explicit monotonicity hypothesis
  (`natDiff_additive_of_diff`, local form; `natDiff_additive_of_mono`, global corollary). The
  signed `Int` difference of the same functional is additive by the cited telescoping, so
  the failure is the truncation alone.

Negative fixtures (decided): `closed_walk_needs_anti` (total preorder on `Bool`: closed, not
stationary), `closed_walk_needs_mono` (a move that decreases), `closed_walk_needs_trans`
(an antisymmetric non-transitive order on `Fin 3`), `natDiff_additive_needs_mono`
(the truncation countermodel violates monotonicity), `writes_swap_needs_commute` (a
non-commuting pair gets different write totals). Non-vacuity of the closed-walk theorem: `closed_walk_instance` applies it to the `Nat` order
with the move that adds its label.

Admissions: `S5_additive_cost_target` (costs are `Int`-valued, with additivity as the
declared target); `S0_lean_core_host`. Named in the text: the action is a supplied step
function `S -> I -> S` applied left to right (one-item action supplied); the order laws of
`closed_walk_stationary` are hypotheses (named admissions, not derived); the carrier
`Nat x Bool` and the weighting `span` are chosen; the passage machine is chosen (two events,
`setBudget n` and `setLicense b`); `Closed` is a definition: agreement of the totals of
`[a, b]` and `[b, a]` on every commuting square; `Cell` is defined as chains of adjacent commuting swaps, the commuting being
tested at the state reached by the prefix; the `Nat` functional in the truncation countermodel
is supplied. The truncation fixture uses `Nat` valued costs, a separate additivity notion
`NatAdditive`.

No minimum or lower bound is stated; nothing here is a count minimum.

Differences from the legacy:
- The legacy passage machine rests on a sealed trace algebra with cells and boundary maps
  (66 declarations). That is not rebuilt. The smallest local machine that states the same fact
  is built instead, with `Cell` restricted to adjacent commuting swaps; the legacy statements
  `writes_closed_not_exact` and `cannot_erase_loop` are restated on this machine, not
  transported from the sealed one. The legacy `cannot_erase_loop` goes through a permutation
  length fact; here the invariant is length (`cell_length`).
- Legacy `exact_closed`, `budgetDelta_exact` (an exact cost is closed; the budget difference
  is exact) are not carried: they are the coboundary direction of the telescoping that
  `SemiringTransport.holonomy_telescope` and `SemiringTransport.coboundary_trivial_holonomy`
  already state (DUPLICATE_CITED).
- The legacy item-count-is-not-a-difference and the diff additivity, telescoping and zero
  circulation (research/reach_additivity) are DUPLICATE_CITED of the same two declarations;
  not restated. Only the truncation countermodel is carried from that file.
- The legacy `closed_directed_walk_is_stationary` takes a reflexivity hypothesis that is not
  needed; it is dropped here (the chain is `le_act` on nonempty routes).
- The legacy cannot_erase_loop is a permutation-length fact; here the loop statement uses the
  cost invariant of adjacent commuting swaps, and the length fact is carried separately.
- The span fixture is stated for every `n` where the legacy was too; `span_not_exact` is at
  `n = 0`.
- The atlas claim ledger row P2-SPAN records this as NOT_CARRIED; this module is the Lean
  for it. The atlas is not edited here.

Not carried, OPEN: classification of every non-self cycle in an undirected graph; whether a
finite candidate list exhausts the additive weightings; any link from the local machine to the
sealed trace algebra.
-/

namespace WitnessedDifference.PathDependentCost

variable {S I : Type}

/-! ## Action and additive costs -/

/-- Apply the items of a route one at a time, left to right. -/
def act (step : S -> I -> S) : S -> List I -> S
  | s, [] => s
  | s, i :: r => act step (step s i) r

theorem act_append (step : S -> I -> S) (d : List I) :
    ∀ (s : S) (e : List I), act step s (d ++ e) = act step (act step s d) e := by
  induction d with
  | nil => intro s e; rfl
  | cons i r ih => intro s e; exact ih (step s i) e

/-- A cost is additive when a composite costs the first part plus the second part charged at
the state where the second part starts. -/
def Additive (step : S -> I -> S) (c : S -> List I -> Int) : Prop :=
  ∀ (s : S) (d e : List I), c s (d ++ e) = c s d + c (act step s d) e

/-- Sum of single-move prices, each at the state the move meets. -/
def edgeSum (w : S -> I -> Int) (step : S -> I -> S) : S -> List I -> Int
  | _, [] => 0
  | s, i :: r => w s i + edgeSum w step (step s i) r

theorem edgeSum_additive (w : S -> I -> Int) (step : S -> I -> S) :
    Additive step (edgeSum w step) := by
  intro s d e
  induction d generalizing s with
  | nil => show edgeSum w step s e = 0 + edgeSum w step s e; omega
  | cons i r ih =>
    show w s i + edgeSum w step (step s i) (r ++ e) =
      (w s i + edgeSum w step (step s i) r) + edgeSum w step (act step (step s i) r) e
    rw [ih (step s i)]
    omega

theorem additive_empty_zero (step : S -> I -> S) (c : S -> List I -> Int)
    (h : Additive step c) (s : S) : c s [] = 0 := by
  have h2 : c s ([] ++ []) = c s [] + c s [] := h s [] []
  rw [List.nil_append] at h2
  omega

theorem additive_eq_edgeSum (step : S -> I -> S) (c : S -> List I -> Int)
    (h : Additive step c) :
    ∀ (d : List I) (s : S), c s d = edgeSum (fun s i => c s [i]) step s d := by
  intro d
  induction d with
  | nil => intro s; exact additive_empty_zero step c h s
  | cons i r ih =>
    intro s
    have h1 : c s ([i] ++ r) = c s [i] + c (step s i) r := h s [i] r
    show c s (i :: r) = c s [i] + edgeSum (fun s i => c s [i]) step (step s i) r
    rw [← ih (step s i)]
    exact h1

/-- Closed: on every commuting square the two orders of the pair have the same total. -/
def Closed (step : S -> I -> S) (c : S -> List I -> Int) : Prop :=
  ∀ (s : S) (a b : I), step (step s a) b = step (step s b) a -> c s [a, b] = c s [b, a]

/-! ## Exactness and the two-route test -/

/-- Exact: the cost is the difference of some state functional between end and start. -/
def Exact (step : S -> I -> S) (c : S -> List I -> Int) : Prop :=
  ∃ P : S -> Int, ∀ (s : S) (d : List I), c s d = P (act step s d) - P s

theorem exact_agrees_on_routes (step : S -> I -> S) (c : S -> List I -> Int)
    (h : Exact step c) (s : S) (d e : List I) (hend : act step s d = act step s e) :
    c s d = c s e := by
  obtain ⟨P, hP⟩ := h
  rw [hP s d, hP s e, hend]

theorem not_exact_of_routes (step : S -> I -> S) (c : S -> List I -> Int)
    (s : S) (d e : List I) (hend : act step s d = act step s e) (hne : c s d ≠ c s e) :
    ¬ Exact step c :=
  fun h => hne (exact_agrees_on_routes step c h s d e hend)

/-! ## Directed closed walks under a monotone order -/

/-- A nonempty route never leaves the order downward; transitivity and `mono` suffice. -/
theorem le_act (step : S -> I -> S) (le : S -> S -> Prop)
    (trans : ∀ a b c, le a b -> le b c -> le a c)
    (mono : ∀ s i, le s (step s i)) :
    ∀ (i : I) (d : List I) (s : S), le s (act step s (i :: d)) := by
  intro i d
  induction d generalizing i with
  | nil => intro s; exact mono s i
  | cons j r ih => intro s; exact trans _ _ _ (mono s i) (ih j (step s i))

/-- Uses transitivity, antisymmetry and monotone moves; reflexivity is not needed. -/
theorem closed_walk_stationary (step : S -> I -> S) (le : S -> S -> Prop)
    (trans : ∀ a b c, le a b -> le b c -> le a c)
    (anti : ∀ a b, le a b -> le b a -> a = b)
    (mono : ∀ s i, le s (step s i))
    (s : S) (p q : List I) (closed : act step s (p ++ q) = s) :
    act step s p = s := by
  cases p with
  | nil => rfl
  | cons i r =>
    cases q with
    | nil => simpa using closed
    | cons j u =>
      have up := le_act step le trans mono i r s
      have on := le_act step le trans mono j u (act step s (i :: r))
      rw [← act_append step (i :: r) s (j :: u), closed] at on
      exact anti _ _ on up

/-- Non-vacuity: the order `<=` on `Nat`, the move that adds its label; the walk `[0] ++ [0, 0]`
is closed at `5` and the theorem gives that the prefix `[0]` stays at `5`. -/
theorem closed_walk_instance :
    act (fun (n : Nat) (i : Nat) => n + i) 5 [0] = 5 :=
  closed_walk_stationary (fun (n : Nat) (i : Nat) => n + i) (fun a b => a ≤ b)
    (fun a b c => Nat.le_trans) (fun a b => Nat.le_antisymm)
    (fun s i => Nat.le_add_right s i) 5 [0] [0, 0] rfl

/-- Negative fixture for antisymmetry: on `Bool` with the total relation and the negation
move, transitivity and monotonicity hold, antisymmetry fails, the walk of two moves is closed
and one move is not. -/
theorem closed_walk_needs_anti :
    (∀ a b c : Bool, (fun _ _ : Bool => True) a b -> (fun _ _ : Bool => True) b c ->
        (fun _ _ : Bool => True) a c) ∧
    (∀ (s : Bool) (_ : Unit), (fun _ _ : Bool => True) s ((fun (s : Bool) (_ : Unit) => !s) s ())) ∧
    ¬ (∀ a b : Bool, (fun _ _ : Bool => True) a b -> (fun _ _ : Bool => True) b a -> a = b) ∧
      act (fun (s : Bool) (_ : Unit) => !s) false ([()] ++ [()]) = false ∧
      act (fun (s : Bool) (_ : Unit) => !s) false [()] ≠ false := by
  refine ⟨fun _ _ _ _ _ => trivial, fun _ _ => trivial, ?_, by decide, by decide⟩
  intro h
  have := h false true trivial trivial
  exact Bool.noConfusion this

/-- Negative fixture for monotonicity: a move that goes down on `Nat` with `<=`. -/
theorem closed_walk_needs_mono :
    ¬ (∀ s i, (fun (a b : Nat) => a ≤ b) s ((fun (n : Nat) (_ : Unit) => (n + 1) % 2) s i)) ∧
      act (fun (n : Nat) (_ : Unit) => (n + 1) % 2) 0 ([()] ++ [()]) = 0 ∧
      act (fun (n : Nat) (_ : Unit) => (n + 1) % 2) 0 [()] ≠ 0 := by
  refine ⟨?_, by decide, by decide⟩
  intro h
  have := h 1 ()
  revert this
  decide

/-- Negative fixture for transitivity: on `Fin 3`, `a = b` or `b = a + 1` is antisymmetric
and respected by the cyclic move, but not transitive, and a closed walk of three
moves has a non-stationary prefix. -/
theorem closed_walk_needs_trans :
    (∀ a b : Fin 3, (a = b ∨ b = a + 1) -> (b = a ∨ a = b + 1) -> a = b) ∧
    (∀ s : Fin 3, s = s + 1 ∨ s + 1 = s + 1) ∧
    ¬ (∀ a b c : Fin 3, (a = b ∨ b = a + 1) -> (b = c ∨ c = b + 1) ->
        (a = c ∨ c = a + 1)) ∧
    act (fun (s : Fin 3) (_ : Unit) => s + 1) 0 ([()] ++ [(), ()]) = 0 ∧
    act (fun (s : Fin 3) (_ : Unit) => s + 1) 0 [()] ≠ 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## The commit-span countermodel -/

namespace Commit

/-- How much stands, and whether the commitment has been made. -/
abbrev St : Type := Nat × Bool

inductive Move where
  | grow : Move
  | commit : Move
deriving DecidableEq

def step : St -> Move -> St
  | (n, c), .grow => (n + 1, c)
  | (n, _), .commit => (n, true)

/-- Commit costs what stands when it is made; growing is free. -/
def span : St -> Move -> Int
  | _, .grow => 0
  | (n, _), .commit => (n : Int)

/-- Every move costs one, wherever it is made. -/
def unit : St -> Move -> Int := fun _ _ => 1

end Commit

section CommitFacts
open Commit

theorem span_reads_state : span (0, false) Move.commit ≠ span (1, false) Move.commit := by
  decide

theorem span_square_commutes (n : Nat) :
    act step (n, false) [Move.commit, Move.grow] = act step (n, false) [Move.grow, Move.commit] :=
  rfl

theorem span_early (n : Nat) :
    edgeSum span step (n, false) [Move.commit, Move.grow] = (n : Int) := by
  show (n : Int) + (0 + 0) = (n : Int)
  omega

theorem span_late (n : Nat) :
    edgeSum span step (n, false) [Move.grow, Move.commit] = (n : Int) + 1 := by
  show (0 : Int) + (((n + 1 : Nat) : Int) + 0) = (n : Int) + 1
  omega

theorem span_prices_order (n : Nat) :
    edgeSum span step (n, false) [Move.commit, Move.grow] ≠
      edgeSum span step (n, false) [Move.grow, Move.commit] := by
  rw [span_early, span_late]
  omega

theorem span_additive : Additive step (edgeSum span step) :=
  edgeSum_additive span step

theorem span_not_exact : ¬ Exact step (edgeSum span step) :=
  not_exact_of_routes step (edgeSum span step) (0, false)
    [Move.commit, Move.grow] [Move.grow, Move.commit]
    (span_square_commutes 0) (span_prices_order 0)

theorem unit_count_blind (n : Nat) :
    edgeSum unit step (n, false) [Move.commit, Move.grow] =
      edgeSum unit step (n, false) [Move.grow, Move.commit] := rfl

end CommitFacts

/-! ## A minimal passage machine: budget and license writes -/

namespace Passage

inductive Ev where
  | setBudget : Nat -> Ev
  | setLicense : Bool -> Ev
deriving DecidableEq

/-- Budget and license. -/
abbrev PS : Type := Nat × Bool

def step : PS -> Ev -> PS
  | (_, l), .setBudget m => (m, l)
  | (n, _), .setLicense b => (n, b)

/-- State-change count: one when the write changes the state, else zero. -/
def writes : PS -> Ev -> Int
  | (n, _), .setBudget m => if m = n then 0 else 1
  | (_, l), .setLicense b => if b = l then 0 else 1

/-- The loop out and back on the budget. -/
def loop : List Ev := [.setBudget 1, .setBudget 0]

/-- Chains of adjacent swaps; a swap is allowed when the two events commute at the state
reached by the prefix. -/
inductive Cell (s0 : PS) : List Ev -> List Ev -> Prop
  | refl (l : List Ev) : Cell s0 l l
  | swap (pre : List Ev) (a b : Ev) (post : List Ev) (l : List Ev)
      (hc : step (step (act step s0 pre) a) b = step (step (act step s0 pre) b) a)
      (h : Cell s0 l (pre ++ a :: b :: post)) :
      Cell s0 l (pre ++ b :: a :: post)

end Passage

section PassageFacts
open Passage

theorem writes_closed : Closed step (edgeSum writes step) := by
  intro s a b h
  obtain ⟨n, l⟩ := s
  cases a with
  | setBudget m =>
    cases b with
    | setBudget k =>
      simp only [step, Prod.mk.injEq, and_true] at h
      subst h
      rfl
    | setLicense x =>
      simp only [edgeSum, writes, step]
      by_cases hm : m = n <;> by_cases hx : x = l <;> simp [hm, hx]
  | setLicense x =>
    cases b with
    | setBudget k =>
      simp only [edgeSum, writes, step]
      by_cases hm : k = n <;> by_cases hx : x = l <;> simp [hm, hx]
    | setLicense y =>
      simp only [step, Prod.mk.injEq, true_and] at h
      subst h
      rfl

theorem writes_loop_cost : edgeSum writes step (0, true) loop = 2 := by decide

theorem loop_returns : act step (0, true) loop = (0, true) := by decide

theorem writes_not_exact : ¬ Exact step (edgeSum writes step) :=
  not_exact_of_routes step (edgeSum writes step) (0, true) loop [] loop_returns (by decide)

/-- Fixture: the commuting condition is needed in `writes_closed`; a non-commuting pair
of budget writes gets different totals. -/
theorem writes_swap_needs_commute :
    step (step (0, true) (Ev.setBudget 1)) (Ev.setBudget 0) ≠
      step (step (0, true) (Ev.setBudget 0)) (Ev.setBudget 1) ∧
    edgeSum writes step (0, true) [Ev.setBudget 1, Ev.setBudget 0] ≠
      edgeSum writes step (0, true) [Ev.setBudget 0, Ev.setBudget 1] := by
  decide

/-- Non-vacuity of the closed statement: a commuting pair of different events, both writes
that change the state. -/
theorem writes_closed_instance :
    step (step (0, true) (Ev.setBudget 1)) (Ev.setLicense false) =
      step (step (0, true) (Ev.setLicense false)) (Ev.setBudget 1) ∧
    edgeSum writes step (0, true) [Ev.setBudget 1, Ev.setLicense false] = 2 := by
  decide

theorem cell_length (s0 : PS) (l m : List Ev) (h : Cell s0 l m) : l.length = m.length := by
  induction h with
  | refl l => rfl
  | swap pre a b post l _ _ ih =>
    rw [ih]
    simp only [List.length_append, List.length_cons]

/-- General length fact: no nonempty history is joined to the empty one. Not specific to the
loop. -/
theorem nonempty_not_erased (s0 : PS) (l : List Ev) (hl : l ≠ []) : ¬ Cell s0 l [] := by
  intro h
  have := cell_length s0 l [] h
  cases l with
  | nil => exact hl rfl
  | cons x r => simp at this

/-- Adjacent commuting swaps keep the write total. -/
theorem cell_cost (s0 : PS) (l m : List Ev) (h : Cell s0 l m) :
    edgeSum writes step s0 l = edgeSum writes step s0 m := by
  induction h with
  | refl l => rfl
  | swap pre a b post l hc _ ih =>
    rw [ih]
    have e1 := edgeSum_additive writes step s0 pre (a :: b :: post)
    have e2 := edgeSum_additive writes step s0 pre (b :: a :: post)
    have e3 := edgeSum_additive writes step (act step s0 pre) [a, b] post
    have e4 := edgeSum_additive writes step (act step s0 pre) [b, a] post
    have e5 := writes_closed (act step s0 pre) a b hc
    have e6 : act step (act step s0 pre) [a, b] = act step (act step s0 pre) [b, a] := hc
    simp only [List.cons_append, List.nil_append] at e1 e2 e3 e4
    rw [e1, e2, e3, e4, e6, e5]

/-- Specific to the loop: it returns to its start, costs 2, and no chain of adjacent commuting
swaps joins it to any history of cost 0, the empty history included. -/
theorem cannot_erase_loop :
    act step (0, true) loop = (0, true) ∧ edgeSum writes step (0, true) loop = 2 ∧
    ∀ m : List Ev, edgeSum writes step (0, true) m = 0 -> ¬ Cell (0, true) loop m := by
  refine ⟨loop_returns, writes_loop_cost, ?_⟩
  intro m hm h
  have := cell_cost (0, true) loop m h
  rw [writes_loop_cost, hm] at this
  exact absurd this (by decide)

theorem cell_instance : Cell (0, true) [Ev.setBudget 1, Ev.setLicense false]
    [Ev.setLicense false, Ev.setBudget 1] :=
  Cell.swap [] (Ev.setBudget 1) (Ev.setLicense false) [] _ (by decide) (Cell.refl _)

end PassageFacts

/-! ## Truncated difference on `Nat` -/

/-- Additivity for `Nat`-valued costs. -/
def NatAdditive (step : S -> I -> S) (c : S -> List I -> Nat) : Prop :=
  ∀ (s : S) (d e : List I), c s (d ++ e) = c s d + c (act step s d) e

/-- The truncated difference of a `Nat` functional. -/
def natDiff (step : S -> I -> S) (P : S -> Nat) (s : S) (d : List I) : Nat :=
  P (act step s d) - P s

/-- Local form: only the two inequalities for the given routes are needed. -/
theorem natDiff_additive_of_diff (step : S -> I -> S) (P : S -> Nat) (s : S) (d e : List I)
    (h1 : P s ≤ P (act step s d)) (h2 : P (act step s d) ≤ P (act step (act step s d) e)) :
    natDiff step P s (d ++ e) = natDiff step P s d + natDiff step P (act step s d) e := by
  unfold natDiff
  rw [act_append]
  omega

theorem natDiff_additive_of_mono (step : S -> I -> S) (P : S -> Nat)
    (hm : ∀ s d, P s ≤ P (act step s d)) : NatAdditive step (natDiff step P) :=
  fun s d e => natDiff_additive_of_diff step P s d e (hm s d) (hm (act step s d) e)

/-- Rise then fall: `P = id`, the move sets the state to its label. The two-move route from
`0` through `2` to `0` costs `0`; the parts cost `2` and `0`. -/
theorem natDiff_not_additive :
    ¬ NatAdditive (fun (_ : Nat) (i : Nat) => i) (natDiff (fun (_ : Nat) (i : Nat) => i) id) := by
  intro h
  have := h 0 [2] [0]
  revert this
  decide

/-- The countermodel violates the monotonicity hypothesis of `natDiff_additive_of_mono`. -/
theorem natDiff_additive_needs_mono :
    ¬ (∀ (s : Nat) (d : List Nat),
        id s ≤ id (act (fun (_ : Nat) (i : Nat) => i) s d)) := by
  intro h
  have := h 2 [0]
  revert this
  decide

end WitnessedDifference.PathDependentCost
