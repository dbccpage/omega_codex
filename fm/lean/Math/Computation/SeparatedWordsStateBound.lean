import Aleph.«1.1.0.0.204.BehavioralQuotient»
import WitnessedDifference.ObserverResolution

/-!
# Separated access words force a state lower bound for complete DFAs

Source: PFP (`proposal_fidelity_protocol_pfp`) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`. Paths read:
* `workflows/tasks/certified_challenges/c056_dfa_minimization_equivalence/CHALLENGE.md`
  (Sections 2 to 4: the minimality certificate of access words and pairwise separating
  suffixes, the complete-DFA convention, the `k`-th-letter-from-the-end family);
* `.../c056_dfa_minimization_equivalence/judge_packet/exact_checker.py`
  (`simulate_dfa`, `_dfa_shape_error`, `_check_minimize`, `language_mismatch`,
  `moore_classes`);
* `.../c056_dfa_minimization_equivalence/participant_packet/examples/dfa_ex_01.json`
  (`(a|b)*abb`: 4 states, `delta = [[1,0],[1,2],[1,3],[1,0]]`, `accept = [3]`,
  access words `"", a, ab, abb`, separators `0,1: bb`, `0,2: b`, `0,3: ""`, `1,2: b`,
  `1,3: ""`, `2,3: ""`);
* `.../c056_dfa_minimization_equivalence/judge_packet/cases/c056_b15_third_from_end.json`
  (`(a|b)*a(a|b)(a|b)`, MINIMIZE, no expected output in the case file);
* `.../c056_dfa_minimization_equivalence/participant_packet/examples/dfa_ex_07.json`
  (a public 8-state certificate for the same language, listed in CHALLENGE.md section 5).
The source checks certificates in Python; this module is a Lean 4.33 core-only
reconstruction of the statement behind the check, not a copy.

Layer: structural obstruction (pairwise separated words cannot share a state, so a
recognising automaton needs at least as many states as there are such words), with
decided fixtures. It is not a minimisation procedure and measures no running time.

Lower bound. TASK: recognise a language `L : List α → Prop` with a complete deterministic
automaton (total transition `delta : α → σ → σ`, one start state, a Bool readout), in the
sense `Recognizes M L`: for every word `w`, `M.accepts w = true ↔ L w`. COMPARISON CLASS:
every such automaton whose state type is `Fin m` (`state_bound`), or whose state type has an
injective code into `Fin m` (`state_bound_of_code`); start state and accepting set are free.
COST MEASURE: the number `m` of states. `StateMinimum L k` states that `k` is attained and
is a lower bound over that class.

Carrier and reuse. Words are `List α`; a word runs with its head acting first, through
`WitnessedDifference.BehavioralQuotient.run` (DER-39), and a DFA is that `run` with the
readout `accept`. Two words separated by a suffix reach states that are not behaviourally
equal in the sense of DER-39 (`separated_states_not_behavioral`). The counting step is the
pigeonhole `WitnessedDifference.ObserverResolution.not_injective_fin_of_lt` (no injective map
`Fin n → Fin m` when `m < n`), imported, not rebuilt. DER-39 states the converse direction
only (`unequal_classes_have_distinguishing_word`) and no state count; the state bound here is
new on main.

Theorems.
* `run_append`, `accepts_append`: running `u ++ z` is running `z` from the state of `u`.
* `same_state_same_residual` (under `Recognizes`): words reaching one state have the same
  residual language. `separated_states_distinct`, `separated_states_not_behavioral`:
  a separating suffix forces distinct, behaviourally unequal states.
* `access_map_injective`: pairwise separated words `w : Fin k → List α` give an injective
  map `i ↦ run delta (w i) start` into the states.
* `state_bound_of_code`, `state_bound`: with a recognising DFA and `k` pairwise separated
  words, `k ≤ m`. `no_smaller_dfa`: no DFA on `Fin m` with `m < k` recognises `L`.
  `minimum_of_separated`: a recognising DFA on `Fin k` plus `k` pairwise separated words
  give `StateMinimum L k`.
* `separation_from_dfa`, `pairwise_of_table`, `pairwise_of_candidates`: separation read off
  a recognising DFA, so fixtures are decided on the automaton.
* Fixtures over `Sym = {a, b}`. `Labb w := ∃ u, w = u ++ [a, b, b]` (the language of
  `(a|b)*abb`), `dfaAbb` (the source table), `abb_recognizes` for every word,
  `abb_access` (access words reach states 0..3), `abb_separators` (the source separator
  table), `abb_pairwise`, `abb_minimum : StateMinimum Labb 4`, `abb_no_three_state`,
  `abb_states_not_behavioral`. `L3 w := ∃ u x y, w = u ++ [a, x, y]` (the language of
  `(a|b)*a(a|b)(a|b)`), `dfa3` (state = last three letters as bits, `a = 1`),
  `third_recognizes`, `third_access` (access words `"", a, ab, aa, abb, aba, aab, aaa`),
  `third_pairwise` (separators among `"", b, bb`), `third_minimum : StateMinimum L3 8`,
  `third_no_seven_state`. `abb_b_same_state_as_empty`: `b` and the empty word are not
  separated for `Labb`.

Countermodels for the hypotheses. `state_bound_needs_recognition`: the 1-state rejecting
DFA with the four separated `Labb` words (it does not recognise `Labb`, and `4 ≤ 1` fails).
`state_bound_needs_separation`: two copies of the empty word with the empty language,
recognised by 1 state. `state_bound_needs_code_injective`: `dfaAbb` with the constant code
into `Fin 1`. `residual_needs_recognition`: the rejecting DFA puts `[]` and `abb` in one
state while their `Labb` residuals differ.

Admissions: `S0_lean_core_host` (Lean 4.33 core); chosen carriers (`List α`, `Fin m` states,
`Bool` readout, `Sym` with derived `DecidableEq`); languages are supplied predicates, and the
link from a regular expression to `Labb` and `L3` is the reading `(a|b)* = every word`, not
a regex semantics in Lean; `DecidableEq (Fin k)` for the case split on indices.

Differences from the legacy. The source checks one certificate at a time, together with
`L(M) = L(r)` by its own derivative construction; here the bound is stated for every
language, every alphabet, every `k`, and every automaton in the comparison class, and
`L(M) = L` is the hypothesis `Recognizes`, discharged for the two fixtures by an induction
over the reversed word (`abb_window`, `third_window`). The source's alphabet limit (at most 4
letters) and regex size limit are not needed. Restated: the separator table of
`dfa_ex_01.json` is checked in the 0-indexed form of the source; the third-from-end judge case has
no expected output, and the public example `dfa_ex_07.json` carries an 8-state certificate
for the same language; the automaton, access words and separators here are constructed
independently and are not transcribed from that file. Not carried: regex parsing, Thompson and subset constructions, Hopcroft or
Moore minimisation, the EQUIV branch (isomorphism and distinguishing word), the
`k`-from-the-end family for `k` other than 3, and the general `2^k` count.
-/

namespace OmegaCodex.Computation.SeparatedWordsStateBound

open WitnessedDifference.BehavioralQuotient (run BehavioralEq)
open WitnessedDifference.ObserverResolution (not_injective_fin_of_lt)

/-! ## Automata, recognition, separation -/

/-- A complete deterministic automaton: total transition, start state, Bool readout. -/
structure DFA (σ : Type) (α : Type) where
  delta : α → σ → σ
  start : σ
  accept : σ → Bool

variable {σ α : Type}

/-- The state reached from the start on a word. -/
def DFA.reach (M : DFA σ α) (w : List α) : σ := run M.delta w M.start

/-- Acceptance of a word. -/
def DFA.accepts (M : DFA σ α) (w : List α) : Bool := M.accept (M.reach w)

/-- `M` recognises `L`: acceptance agrees with `L` on every word. -/
def Recognizes (M : DFA σ α) (L : List α → Prop) : Prop :=
  ∀ w, M.accepts w = true ↔ L w

/-- The suffix `z` separates `u` and `v` for `L`: exactly one of `u ++ z`, `v ++ z` is in `L`. -/
def Separates (L : List α → Prop) (u v z : List α) : Prop :=
  ¬ (L (u ++ z) ↔ L (v ++ z))

/-- Every two distinct indexed words are separated by some suffix. -/
def PairwiseSeparated {k : Nat} (L : List α → Prop) (w : Fin k → List α) : Prop :=
  ∀ i j, i ≠ j → ∃ z, Separates L (w i) (w j) z

/-- `k` states are attained and are a lower bound over every DFA on `Fin m` recognising `L`. -/
def StateMinimum (L : List α → Prop) (k : Nat) : Prop :=
  (∃ M : DFA (Fin k) α, Recognizes M L) ∧
    ∀ (m : Nat) (M : DFA (Fin m) α), Recognizes M L → k ≤ m

theorem run_append (δ : α → σ → σ) (u v : List α) (s : σ) :
    run δ (u ++ v) s = run δ v (run δ u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons c u ih => exact ih (δ c s)

theorem accepts_append (M : DFA σ α) (u z : List α) :
    M.accepts (u ++ z) = M.accept (run M.delta z (M.reach u)) := by
  unfold DFA.accepts DFA.reach
  rw [run_append]

/-! ## Separated words reach distinct states -/

theorem same_state_same_residual {M : DFA σ α} {L : List α → Prop} (hM : Recognizes M L)
    {u v : List α} (h : M.reach u = M.reach v) (z : List α) :
    L (u ++ z) ↔ L (v ++ z) := by
  rw [← hM (u ++ z), ← hM (v ++ z), accepts_append, accepts_append, h]

theorem separated_states_distinct {M : DFA σ α} {L : List α → Prop} (hM : Recognizes M L)
    {u v z : List α} (hs : Separates L u v z) : M.reach u ≠ M.reach v :=
  fun h => hs (same_state_same_residual hM h z)

theorem separated_states_not_behavioral {M : DFA σ α} {L : List α → Prop}
    (hM : Recognizes M L) {u v z : List α} (hs : Separates L u v z) :
    ¬ BehavioralEq M.delta M.accept (M.reach u) (M.reach v) := by
  intro hb
  apply hs
  rw [← hM (u ++ z), ← hM (v ++ z), accepts_append, accepts_append]
  exact iff_of_eq (congrArg (· = true) (hb z))

theorem access_map_injective {k : Nat} {M : DFA σ α} {L : List α → Prop}
    (hM : Recognizes M L) {w : Fin k → List α} (hsep : PairwiseSeparated L w) :
    ∀ i j, M.reach (w i) = M.reach (w j) → i = j := by
  intro i j h
  by_cases hij : i = j
  · exact hij
  · obtain ⟨z, hz⟩ := hsep i j hij
    exact False.elim (separated_states_distinct hM hz h)

/-! ## The state bound -/

theorem state_bound_of_code {k m : Nat} (M : DFA σ α) (code : σ → Fin m)
    (hcode : ∀ s t, code s = code t → s = t) {L : List α → Prop} (hM : Recognizes M L)
    (w : Fin k → List α) (hsep : PairwiseSeparated L w) : k ≤ m := by
  by_cases hle : k ≤ m
  · exact hle
  · exact False.elim (not_injective_fin_of_lt m k (by omega) (fun i => code (M.reach (w i)))
      (fun i j hij => access_map_injective hM hsep i j (hcode _ _ hij)))

theorem state_bound {k m : Nat} (M : DFA (Fin m) α) {L : List α → Prop}
    (hM : Recognizes M L) (w : Fin k → List α) (hsep : PairwiseSeparated L w) : k ≤ m :=
  state_bound_of_code M id (fun _ _ h => h) hM w hsep

theorem no_smaller_dfa {k m : Nat} {L : List α → Prop} (w : Fin k → List α)
    (hsep : PairwiseSeparated L w) (hlt : m < k) :
    ¬ ∃ M : DFA (Fin m) α, Recognizes M L := by
  intro ⟨M, hM⟩
  have := state_bound M hM w hsep
  omega

theorem minimum_of_separated {k : Nat} {L : List α → Prop} (M : DFA (Fin k) α)
    (hM : Recognizes M L) (w : Fin k → List α) (hsep : PairwiseSeparated L w) :
    StateMinimum L k :=
  ⟨⟨M, hM⟩, fun _ M' hM' => state_bound M' hM' w hsep⟩

/-! ## Separation read off a recognising automaton -/

theorem separation_from_dfa {M : DFA σ α} {L : List α → Prop} (hM : Recognizes M L)
    {u v z : List α}
    (h : M.accept (run M.delta z (M.reach u)) ≠ M.accept (run M.delta z (M.reach v))) :
    Separates L u v z := by
  intro hiff
  rw [← hM (u ++ z), ← hM (v ++ z), accepts_append, accepts_append] at hiff
  apply h
  cases hu : M.accept (run M.delta z (M.reach u)) <;>
    cases hv : M.accept (run M.delta z (M.reach v)) <;> simp_all

theorem pairwise_of_table {k : Nat} {M : DFA σ α} {L : List α → Prop} (hM : Recognizes M L)
    (w : Fin k → List α) (sep : Fin k → Fin k → List α)
    (h : ∀ i j, i ≠ j → M.accept (run M.delta (sep i j) (M.reach (w i))) ≠
      M.accept (run M.delta (sep i j) (M.reach (w j)))) :
    PairwiseSeparated L w :=
  fun i j hij => ⟨sep i j, separation_from_dfa hM (h i j hij)⟩

theorem pairwise_of_candidates {k : Nat} {M : DFA σ α} {L : List α → Prop}
    (hM : Recognizes M L) (w : Fin k → List α) (cands : List (List α))
    (h : ∀ i j, i ≠ j → ∃ z, z ∈ cands ∧ M.accept (run M.delta z (M.reach (w i))) ≠
      M.accept (run M.delta z (M.reach (w j)))) :
    PairwiseSeparated L w := by
  intro i j hij
  obtain ⟨z, _, hz⟩ := h i j hij
  exact ⟨z, separation_from_dfa hM hz⟩

/-! ## Fixtures over a two-letter alphabet -/

inductive Sym where
  | a
  | b
  deriving DecidableEq, Repr

open Sym

theorem ends_iff_reverse (w p : List Sym) :
    (∃ u, w = u ++ p) ↔ ∃ t, w.reverse = p.reverse ++ t := by
  constructor
  · intro ⟨u, hu⟩
    exact ⟨u.reverse, by rw [hu, List.reverse_append]⟩
  · intro ⟨t, ht⟩
    refine ⟨t.reverse, ?_⟩
    rw [← List.reverse_reverse w, ht, List.reverse_append, List.reverse_reverse]

/-! ### `(a|b)*abb` -/

/-- Words ending in `abb`: the language of `(a|b)*abb`. -/
def Labb (w : List Sym) : Prop := ∃ u, w = u ++ [a, b, b]

/-- The source automaton `delta = [[1,0],[1,2],[1,3],[1,0]]`, start 0, accept `{3}`. -/
def dfaAbb : DFA (Fin 4) Sym where
  delta := fun c s => match c, s.val with
    | a, _ => 1
    | b, 1 => 2
    | b, 2 => 3
    | b, _ => 0
  start := 0
  accept := fun s => s.val == 3

/-- The state of `dfaAbb` read from a reversed word (most recent letter first). -/
def winAbb : List Sym → Fin 4
  | b :: b :: a :: _ => 3
  | b :: a :: _ => 2
  | a :: _ => 1
  | _ => 0

theorem abb_step (c : Sym) (v : List Sym) : dfaAbb.delta c (winAbb v) = winAbb (c :: v) := by
  match v with
  | [] => cases c <;> rfl
  | [x] => cases c <;> cases x <;> rfl
  | [x, y] => cases c <;> cases x <;> cases y <;> rfl
  | x :: y :: z :: _ => cases c <;> cases x <;> cases y <;> cases z <;> rfl

theorem abb_window (v : List Sym) : run dfaAbb.delta v.reverse 0 = winAbb v := by
  induction v with
  | nil => rfl
  | cons c v ih => rw [List.reverse_cons, run_append, ih]; exact abb_step c v

theorem abb_accept_window (v : List Sym) :
    dfaAbb.accept (winAbb v) = true ↔ ∃ t, v = [b, b, a] ++ t := by
  match v with
  | [] => exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => nomatch h⟩
  | [x] => cases x <;> exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => nomatch h⟩
  | [x, y] => cases x <;> cases y <;> exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => nomatch h⟩
  | x :: y :: z :: r =>
    cases x <;> cases y <;> cases z <;>
      first
        | exact ⟨fun _ => ⟨r, rfl⟩, fun _ => rfl⟩
        | exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => nomatch h⟩

theorem abb_recognizes : Recognizes dfaAbb Labb := by
  intro w
  have hw : dfaAbb.accepts w = dfaAbb.accept (winAbb w.reverse) := by
    unfold DFA.accepts DFA.reach
    rw [← abb_window, List.reverse_reverse]
    rfl
  rw [hw, abb_accept_window, Labb, ends_iff_reverse]
  rfl

/-- The source access words `"", a, ab, abb`. -/
def accAbb : Fin 4 → List Sym := fun i => match i.val with
  | 0 => []
  | 1 => [a]
  | 2 => [a, b]
  | _ => [a, b, b]

theorem abb_access : ∀ i : Fin 4, dfaAbb.reach (accAbb i) = i := by decide

/-- The source separator table, symmetric. -/
def sepAbb : Fin 4 → Fin 4 → List Sym := fun i j =>
  match min i.val j.val, max i.val j.val with
  | 0, 1 => [b, b]
  | 0, 2 => [b]
  | 1, 2 => [b]
  | _, _ => []

theorem abb_separators : ∀ i j : Fin 4, i ≠ j →
    dfaAbb.accept (run dfaAbb.delta (sepAbb i j) (dfaAbb.reach (accAbb i))) ≠
      dfaAbb.accept (run dfaAbb.delta (sepAbb i j) (dfaAbb.reach (accAbb j))) := by
  decide

theorem abb_pairwise : PairwiseSeparated Labb accAbb :=
  pairwise_of_table abb_recognizes accAbb sepAbb abb_separators

theorem abb_minimum : StateMinimum Labb 4 :=
  minimum_of_separated dfaAbb abb_recognizes accAbb abb_pairwise

theorem abb_no_three_state : ¬ ∃ M : DFA (Fin 3) Sym, Recognizes M Labb :=
  no_smaller_dfa accAbb abb_pairwise (by decide)

theorem abb_states_not_behavioral (i j : Fin 4) (hij : i ≠ j) :
    ¬ BehavioralEq dfaAbb.delta dfaAbb.accept
      (dfaAbb.reach (accAbb i)) (dfaAbb.reach (accAbb j)) :=
  separated_states_not_behavioral abb_recognizes
    (separation_from_dfa abb_recognizes (abb_separators i j hij))

theorem abb_b_same_state_as_empty (z : List Sym) : Labb ([] ++ z) ↔ Labb ([b] ++ z) :=
  same_state_same_residual abb_recognizes (by decide) z

/-! ### `(a|b)*a(a|b)(a|b)`: the third letter from the end is `a` -/

/-- Words whose third letter from the end is `a`. -/
def L3 (w : List Sym) : Prop := ∃ u x y, w = u ++ [a, x, y]

def bit : Sym → Nat
  | a => 1
  | b => 0

/-- State = the last three letters as bits (`a = 1`), most recent letter lowest. -/
def dfa3 : DFA (Fin 8) Sym where
  delta := fun c s => ⟨(2 * s.val + bit c) % 8, Nat.mod_lt _ (by decide)⟩
  start := 0
  accept := fun s => decide (4 ≤ s.val)

def val3 : List Sym → Nat
  | [] => 0
  | [x] => bit x
  | [x, y] => bit x + 2 * bit y
  | x :: y :: z :: _ => bit x + 2 * bit y + 4 * bit z

def win3 (v : List Sym) : Fin 8 := ⟨val3 v % 8, Nat.mod_lt _ (by decide)⟩

theorem third_step (c : Sym) (v : List Sym) : dfa3.delta c (win3 v) = win3 (c :: v) := by
  apply Fin.ext
  match v with
  | [] => cases c <;> rfl
  | [x] => cases c <;> cases x <;> rfl
  | [x, y] => cases c <;> cases x <;> cases y <;> rfl
  | x :: y :: z :: _ =>
    cases c <;> cases x <;> cases y <;> cases z <;> simp [dfa3, win3, val3, bit] <;> decide

theorem third_window (v : List Sym) : run dfa3.delta v.reverse 0 = win3 v := by
  induction v with
  | nil => rfl
  | cons c v ih => rw [List.reverse_cons, run_append, ih]; exact third_step c v

theorem third_accept_window (v : List Sym) :
    dfa3.accept (win3 v) = true ↔ ∃ x y t, v = [y, x, a] ++ t := by
  match v with
  | [] => exact ⟨fun h => (nomatch h), fun ⟨_, _, _, h⟩ => nomatch h⟩
  | [p] => cases p <;> exact ⟨fun h => (nomatch h), fun ⟨_, _, _, h⟩ => nomatch h⟩
  | [p, q] => cases p <;> cases q <;> exact ⟨fun h => (nomatch h), fun ⟨_, _, _, h⟩ => nomatch h⟩
  | p :: q :: z :: r =>
    cases z
    · exact ⟨fun _ => ⟨q, p, r, rfl⟩, fun _ => by cases p <;> cases q <;> rfl⟩
    · refine ⟨fun h => ?_, fun ⟨_, _, _, h⟩ => nomatch h⟩
      cases p <;> cases q <;> exact nomatch h

theorem third_recognizes : Recognizes dfa3 L3 := by
  intro w
  have hw : dfa3.accepts w = dfa3.accept (win3 w.reverse) := by
    unfold DFA.accepts DFA.reach
    rw [← third_window, List.reverse_reverse]
    rfl
  rw [hw, third_accept_window]
  constructor
  · intro ⟨x, y, t, h⟩
    exact ⟨t.reverse, x, y, by
      rw [← List.reverse_reverse w, h, List.reverse_append]; rfl⟩
  · intro ⟨u, x, y, h⟩
    exact ⟨x, y, u.reverse, by rw [h, List.reverse_append]; rfl⟩

/-- Access words through length 3: `"", a, ab, aa, abb, aba, aab, aaa`. -/
def acc3 : Fin 8 → List Sym := fun i => match i.val with
  | 0 => []
  | 1 => [a]
  | 2 => [a, b]
  | 3 => [a, a]
  | 4 => [a, b, b]
  | 5 => [a, b, a]
  | 6 => [a, a, b]
  | _ => [a, a, a]

theorem third_access : ∀ i : Fin 8, dfa3.reach (acc3 i) = i := by decide

theorem third_separators : ∀ i j : Fin 8, i ≠ j →
    ∃ z, z ∈ [[], [b], [b, b]] ∧
      dfa3.accept (run dfa3.delta z (dfa3.reach (acc3 i))) ≠
        dfa3.accept (run dfa3.delta z (dfa3.reach (acc3 j))) := by
  decide

theorem third_pairwise : PairwiseSeparated L3 acc3 :=
  pairwise_of_candidates third_recognizes acc3 _ third_separators

theorem third_minimum : StateMinimum L3 8 :=
  minimum_of_separated dfa3 third_recognizes acc3 third_pairwise

theorem third_no_seven_state : ¬ ∃ M : DFA (Fin 7) Sym, Recognizes M L3 :=
  no_smaller_dfa acc3 third_pairwise (by decide)

/-! ## Countermodels for the hypotheses -/

/-- The one-state automaton that rejects every word. -/
def rejectAll : DFA (Fin 1) Sym where
  delta := fun _ s => s
  start := 0
  accept := fun _ => false

theorem state_bound_needs_recognition :
    PairwiseSeparated Labb accAbb ∧ ¬ Recognizes rejectAll Labb ∧ ¬ (4 ≤ 1) :=
  ⟨abb_pairwise, fun h => (nomatch (h [a, b, b]).mpr ⟨[], rfl⟩), by decide⟩

theorem state_bound_needs_separation :
    Recognizes rejectAll (fun _ => False) ∧
      ¬ PairwiseSeparated (fun _ : List Sym => False) (fun _ : Fin 2 => ([] : List Sym)) ∧
      ¬ (2 ≤ 1) := by
  refine ⟨fun _ => ⟨fun h => (nomatch h), fun h => nomatch h⟩, ?_, by decide⟩
  intro h
  obtain ⟨z, hz⟩ := h 0 1 (by decide)
  exact hz Iff.rfl

theorem state_bound_needs_code_injective :
    Recognizes dfaAbb Labb ∧ PairwiseSeparated Labb accAbb ∧
      ¬ (∀ s t : Fin 4, (fun _ => (0 : Fin 1)) s = (fun _ => (0 : Fin 1)) t → s = t) ∧
      ¬ (4 ≤ 1) :=
  ⟨abb_recognizes, abb_pairwise, fun h => (nomatch h 0 1 rfl), by decide⟩

theorem residual_needs_recognition :
    rejectAll.reach [] = rejectAll.reach [a, b, b] ∧
      ¬ (Labb ([] ++ []) ↔ Labb ([a, b, b] ++ [])) := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨u, hu⟩ := h.mpr ⟨[], rfl⟩
  cases u with
  | nil => exact nomatch hu
  | cons _ u => cases u <;> exact nomatch hu

end OmegaCodex.Computation.SeparatedWordsStateBound
