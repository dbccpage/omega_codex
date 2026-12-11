import Aleph.«1.1.0.0.33.GaugeCostDistance»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/FilledMarkCost.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Filled marks: additive cost, parity failure and identify-dependent reachability (seeds 24 and 25)

Source: H3V7N5QF at revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`, the core-only packages
`lean4_core/Twentyfourth/` (`Basic.lean`, `Same.lean`, `Tell.lean`, `Cost.lean`, `Reach.lean`)
and `lean4_core/Twentyfifth/` (`Fill.lean` for the definitions, `Cost.lean`, `Reach.lean`). The
source files were read to learn what is claimed; the definitions and proofs here are written on
the carrier of `WitnessedDifference.GaugeCostDistance`, not copied.

Layer: operational specification. The module prices reaching a result from the empty state under
a declared class of changes (the four seed-22 changes plus filling, with the filled marks carried)
and states which results can reach which. Its lower bounds range over that class only. It is not a
formal distinction on its own, not a structural obstruction outside the class, not a performed
witnessing, and it carries no physical reading.

## What is built on what

`GaugeCostDistance` (itself on `PairExcessCost`) supplies the state `St` (`n` terms, the
assertions as a list of atoms), the four changes `Step`, `Reach`, the excess `excess`, `phi`, the
seed-23 sameness `Same3` and the seed-23 cost `Cost3` with `cost3_iff`, `cost3_exists`,
`same3_nothing_iff_obstructionFree`, `Same3.loop`, `Same3.twoWay`, `Same3.around`. This module
adds the filled marks: seed 24 states `FSt` (the state and `fl : Nat → Bool`, which terms are
filled) and seed 25 states `TSt` (the state and a list of filled triples `Tri`), their five
changes `FStep`, `TStep` and runs `FReach`, `TReach`. Balance invariance is not stated again:
`WdpBatch4.same24_balances_iff` and `same25_balances_iff` exist; `told_iff` uses their
`TermBalances24`. Those two theorems range over `Same24`, `Same25` on whole excess functions,
which is finer than `Same3` on the present terms (`GaugeCostDistance.same23_needs_window`), so
`FSame` and `told_congr` are stated on the present terms here.

## Admissions

* `S0_lean_core_host`: Lean 4.33 core as host logic; axioms `propext` and `Quot.sound` only.
* `S5_additive_cost_target`: the chosen cost measure is the number of changes, additive along a
  run (`FReach`, `TReach`); used by `FCost`, `TCost`.
* `M3_step_history_dynamics`: results are compared through runs of changes.
* Chosen carrier: `PairExcessCost.St` extended by `fl : Nat → Bool` (seed 24) or `List Tri`
  (seed 25); the order of the triple list is not data (`TSame` asks `List.Perm`); no quotient type
  is formed. `DecidableEq` on atoms and on `Tri`, as derived.
* Readings inherited from the source: `C-inh` (the ninth seed's states and changes, via
  `PairExcessCost`); `C-F1` (filling a term marks it and asserts nothing; filling a filled term
  is not a change); for seed 25, `C-O1` (a filled triple keeps its way round, written from its
  least term `Tri.norm`, `Tri.Least`) and the reading that `fill` is given a triple already
  written from its least term (as `Source25PairTransport.stepWith` enables fillings only for
  `x < y`, `x < z`, `y ≠ z`); the source normalises at filling instead.
* `C-I1` (admission, both seeds): identifying two terms carries the filled marks. Seed 24: the
  merged term is filled if either term that went onto it was (`idF`). Seed 25: each filled triple
  is mapped, triples left without three different terms are dropped, triples that become one are
  kept once (`carry`, `dedup`); `Source25PairTransport.carry` drops degenerate triples likewise.
* Chosen readout of a loop: the integer `excess st x x`; "told" is defined from it (`Told`).
* Well-formedness (`FSt.WF`, `TSt.WF`) is a standing hypothesis of the cost and reach statements.

## What is stated

Seed 24:
* `told_iff`, `told_not_nothing`, `told_congr`, `never_told_of_loops_zero`, `told_after_fill`,
  `not_told_cases`: a result is told from the result with the same filled terms and nothing
  asserted exactly when some filled term has a loop of nonzero excess; a told result is not that
  result; and a result neither the one asserting nothing nor told is of one of three kinds
  (`ThreeKinds`: a nonzero loop only at an unfilled term, one filling away; every loop zero and a
  nonzero two-way sum; every loop and two-way sum zero and a nonzero sum around three terms), no
  filling telling in the last two. Witnesses: `toldOne_told`, `awayOne_fixture`, `twoWayFilled_never_told`,
  `aroundFilled_never_told`, `identify_tells`.
* `fcost_eq`, `fcost_exists`, `fcost_bare`, `fill_cost`, `FCost.unique`: the cost of a result is
  the seed-23 cost of its assertions plus the number of filled terms; a filling raises it by one.
  `identify_two_filled_even`: identifying two filled terms moves the cost from 4 to 2.
* `filled_persists`, `filled_reach_iff`, `seed23_criterion_fails_iff`, `oneFilled_not_reach`,
  `i2_unfills`: under `C-I1` a filled term never goes away; a result reaches another exactly when
  the other has a term or the first is empty, and the other has a filled term or the first has
  none; the seed-23 criterion (for the assertions) fails exactly on the pairs from a result with a
  filled term to one without; reading `C-I2` (merged term filled only if both were) would empty
  the filled set in one identification where `C-I1` keeps it.

Seed 25:
* `tcost_eq`, `tcost_bare`, `tfill_cost`: the cost is the seed-23 cost plus the number of filled
  triples; a filling raises it by one. `parity_fails`: identifying `a` and `b` in `a b c` with the
  triple filled moves the cost from 4 to 2.
* `triple_reach_iff`, `empty_never_returned_t`, `triple_vanishes`: a result reaches another
  exactly when the other has a term or the first is empty; filled triples can vanish by
  identification, so no filled-triple condition enters; the empty result is never returned to.

## The minima: task, comparison class, cost

* `FCost`, `fcost_eq`, `fcost_exists`, `fill_cost` (seed 24) and `TCost`, `tcost_eq`,
  `tfill_cost` (seed 25). Task: starting from the empty state, reach some state of the result of
  `P` (`FSame`: seed-23 sameness of the assertions and the same filled present terms; `TSame`:
  seed-23 sameness and the same filled triples up to rearrangement). Comparison class: every finite
  run of `FStep` (`TStep`) changes, each one of: add a term, add an assertion between present
  terms, remove an asserted atom, identify two different present terms (filled marks carried by
  `C-I1`), fill. Cost: the number of changes. Value: `Cost3 P.st c` gives `c` plus the number of
  filled terms (triples); the lower bound holds for every run in the class (`FReach.pot_le`,
  `TReach.psi_le`) and the value is attained by additions followed by fillings (`reach_upper`,
  `reach_build`).
* The seed-23 cost `Cost3` is the one of `GaugeCostDistance` (least change count over states of
  the result); nothing here states or assumes how `Cost3` relates to any minimum over potentials
  on edge cochains.

## Negative fixtures

* `identify_two_filled_even`, `parity_fails`: the seed-23 fact that every change moves the cost by
  an odd amount (`step_cost3_odd`) fails once marks are filled; both fixtures are decided cases.
* `oneFilled_not_reach`: the seed-23 reach criterion is not enough once terms are filled (`a`
  filled never reaches `a` unfilled), so the filled-term clause of `filled_reach_iff` is needed.
  `triple_vanishes` is the opposite for triples.
* `i2_unfills`: reading `C-I1` is what makes `filled_persists` true; under `C-I2` the filled set is
  empty after identifying in `a` filled plus a term.
* `awayOne_fixture`, `twoWayFilled_never_told`, `aroundFilled_never_told`: each of the three kinds
  of `not_told_cases` is nonempty, and in the last two kinds no choice of filled terms tells.
* `not_told_cases_needs_hyps`: both hypotheses of `not_told_cases` are needed (a told result and
  the result asserting nothing on a filled term are none of the three kinds).
* `fill_needs_unfilled`, `tfill_needs_new_triple`: `fill_cost` needs its term unfilled, and
  `tfill_cost` its triple not yet filled.
* `fcost_eq`, `fcost_exists`, `fcost_bare`, `fill_cost` are stated with the assertions half of
  well-formedness only (`P.st.WF`): marks at or beyond the number of terms are invisible to `FSame`
  and `fc`. `fcost_eq_of_wf` is the form with all of `FSt.WF` and is the step used inside.
* `badStart_fixture`: the marks half of `FSt.WF` is read by `filled_reach_iff` (assertions well
  formed, target well formed, right side true, no run). Whether the marks half of the target is
  read is not fixtured. `triple_clauses_needed`: the within, distinct and least clauses of
  `TSt.WF` are each read by `tcost_eq` (the nodup clause by `tfill_needs_new_triple`). No
  fixture is given for the triples half of the target of `triple_reach_iff`.
  The assertions half is `GaugeCostDistance.wf_needed`.

## Differences from the source, and what is not carried

* `told_iff` is stated through `WdpBatch4.TermBalances24` of the excess table, not through the
  source's `balRec` on atom counts. `not_told_cases` adds to its first kind that one filling tells
  (the source has this as `told_after_fill`) and to the last two that no filling tells (the source
  has `never_told_of_loops_zero`).
* `FSame`, `TSame`: the source's `Same24`, `Same25` with the sameness read on the present terms
  (the source's `Same24` asks `Same3` and filled marks equal below `n`).
* `seed23_criterion_fails_iff` is stronger than the source's `twentythird_criterion_fails`, which is
  the single instance `oneFilled_not_reach`.
* `i2_unfills` is the source's witness read together with the `C-I1` value; there is no `C-I2`
  change relation here, only the filled set it would give. Reading `C-I3` (never filled) is not
  carried.
* Seed 25 `fill` is given the triple written from its least term (see the admissions); the cost
  and reach statements are unchanged by that.
* Terms are named as given: renaming the terms (`Twentyfourth/Rename.lean`,
  `Twentyfifth/Rename.lean`) is not read or carried, so "every writing" of the spec is carried as
  every state of the result with the term numbers fixed (two states that differ by swapping term
  names are not `FSame` here, and no theorem relates their costs).
* Not carried: `Step24.cost_le`, `Step25.cost_le` (one change raises the cost by at most one, from a
  state asserting the fewest), `shortest24`, `Step24.not_same24`, `Step25.not_same`,
  `Cost24.congr`, `Cost25.congr`, `Same24.fill`, `Same25.fill`, `cost25_embed_iff`,
  `cost_oneFilledOther`, `reach25_mutual`, `same24_nothing_iff`, the exchange of the two relations,
  and the seed-25 `Balance`, `Blind`, `Map`, `Record` files.
* OWED: the carrier translation between `GaugeCostDistance`'s least shift sum over ordered pairs
  and `Phi_1` on edge cochains stays OWED (see the caveat of `GaugeCostDistance`). Nothing here
  assumes it or states a relation to it; every cost statement above is about `Cost3` of
  `GaugeCostDistance` plus the filled marks, for the declared change class.
-/

namespace WitnessedDifference.FilledMarkCost

open PairExcessCost GaugeCostDistance

/-! ## Seed 24: states with filled terms and the five changes -/

/-- A seed-24 state: the seed-22 state, and which terms are filled. -/
structure FSt where
  st : St
  fl : Nat → Bool

/-- Assertions between present terms, and only present terms filled. -/
def FSt.WF (P : FSt) : Prop := P.st.WF ∧ ∀ x, P.fl x = true → x < P.st.n

/-- Filling the term `x`: the assertions are untouched. -/
def FSt.fill (P : FSt) (x : Nat) : FSt := ⟨P.st, fun y => decide (y = x) || P.fl y⟩

/-- Some present term is filled. -/
def FSt.HasFilled (P : FSt) : Prop := ∃ x, x < P.st.n ∧ P.fl x = true

instance (P : FSt) : Decidable P.HasFilled :=
  inferInstanceAs (Decidable (∃ x, x < P.st.n ∧ P.fl x = true))

/-- A state of the seed-23 kind, nothing filled. -/
def bare (G : St) : FSt := ⟨G, fun _ => false⟩

/-- Filled terms after identifying `u` and `v` in a state of `n` terms (reading C-I1,
admission): the merged term is filled if either term that went onto it was. -/
def idF (n u v : Nat) (F : Nat → Bool) (w : Nat) : Bool :=
  decide (w < n - 1) && (List.range n).any (fun w' => F w' && decide (glue n u v w' = w))

theorem idF_iff {n u v : Nat} {F : Nat → Bool} {w : Nat} :
    idF n u v F w = true ↔ w < n - 1 ∧ ∃ w', w' < n ∧ F w' = true ∧ glue n u v w' = w := by
  unfold idF
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]

theorem idF_of {n u v : Nat} {F : Nat → Bool} {w : Nat} (hu : u < n) (hv : v < n)
    (hne : u ≠ v) (hwf : w < n) (hF : F w = true) : idF n u v F (glue n u v w) = true :=
  idF_iff.2 ⟨glue_lt hu hv hne hwf, w, hwf, hF, rfl⟩

theorem idF_false (n u v : Nat) : idF n u v (fun _ => false) = fun _ => false := by
  funext w
  cases h : idF n u v (fun _ => false) w with
  | false => rfl
  | true =>
    obtain ⟨_, _, _, e, _⟩ := idF_iff.1 h
    exact absurd e (by decide)

/-- The five changes: the four of `PairExcessCost.Step` with the filled terms carried, and
filling an unfilled present term. -/
inductive FStep : FSt → FSt → Prop
  | addTerm (P : FSt) : FStep P ⟨P.st.addTerm, P.fl⟩
  | add (P : FSt) (a : Atom) (hxn : a.x < P.st.n) (hyn : a.y < P.st.n) : FStep P ⟨P.st.add a, P.fl⟩
  | remove (P : FSt) (a : Atom) (h : a ∈ P.st.A) : FStep P ⟨P.st.remove a, P.fl⟩
  | identify (P : FSt) (u v : Nat) (hu : u < P.st.n) (hv : v < P.st.n) (hne : u ≠ v) :
      FStep P ⟨P.st.identify u v, idF P.st.n u v P.fl⟩
  | fill (P : FSt) (x : Nat) (hxn : x < P.st.n) (hfl : P.fl x = false) : FStep P (P.fill x)

/-- `k` changes in a row. -/
inductive FReach : FSt → FSt → Nat → Prop
  | refl (P : FSt) : FReach P P 0
  | step {P Q Z : FSt} {k : Nat} : FReach P Q k → FStep Q Z → FReach P Z (k + 1)

theorem FReach.trans {P Q Z : FSt} {j k : Nat} (h1 : FReach P Q j) (h2 : FReach Q Z k) :
    FReach P Z (j + k) := by
  induction h2 with
  | refl => exact h1
  | step _ stp hrec => exact FReach.step hrec stp

theorem FReach.single {P Q : FSt} (h : FStep P Q) : FReach P Q 1 :=
  FReach.step (FReach.refl P) h

theorem FStep.wf {P Q : FSt} (h : FStep P Q) (hwf : P.WF) : Q.WF := by
  cases h with
  | addTerm =>
    refine ⟨(Step.addTerm P.st).wf hwf.1, fun x hxn => ?_⟩
    have := hwf.2 x hxn
    show x < P.st.n + 1
    omega
  | add a hxn hyn => exact ⟨(Step.add P.st a hxn hyn).wf hwf.1, hwf.2⟩
  | remove a ha => exact ⟨(Step.remove P.st a ha).wf hwf.1, hwf.2⟩
  | identify u v hu hv hne =>
    exact ⟨(Step.identify P.st u v hu hv hne).wf hwf.1, fun w h => (idF_iff.1 h).1⟩
  | fill x hxn _ =>
    refine ⟨hwf.1, fun y hyn => ?_⟩
    simp only [FSt.fill, Bool.or_eq_true, decide_eq_true_eq] at hyn
    rcases hyn with e | e
    · exact e ▸ hxn
    · exact hwf.2 y e

theorem FReach.wf {P Q : FSt} {k : Nat} (h : FReach P Q k) (hwf : P.WF) : Q.WF := by
  induction h with
  | refl => exact hwf
  | step _ stp hrec => exact stp.wf hrec

theorem bare_wf {G : St} (hwf : G.WF) : (bare G).WF := ⟨hwf, fun _ h => Bool.noConfusion h⟩

/-- A well-formed state fills no term beyond its present ones. -/
theorem FSt.F_out {P : FSt} (hwf : P.WF) {x : Nat} (hxn : P.st.n ≤ x) : P.fl x = false := by
  cases h : P.fl x with
  | false => rfl
  | true =>
    have := hwf.2 x h
    omega

/-! ### Carrying seed-23 changes, and forgetting the fillings -/

theorem FStep.of_step {G H : St} (h : Step G H) : FStep (bare G) (bare H) := by
  cases h with
  | addTerm => exact FStep.addTerm (bare G)
  | add a hxn hyn => exact FStep.add (bare G) a hxn hyn
  | remove a ha => exact FStep.remove (bare G) a ha
  | identify u v hu hv hne =>
    have e : (⟨G.identify u v, idF G.n u v (fun _ => false)⟩ : FSt) = bare (G.identify u v) := by
      simp only [bare, idF_false]
    rw [← e]
    exact FStep.identify (bare G) u v hu hv hne

theorem FReach.of_reach {G H : St} {k : Nat} (h : Reach G H k) :
    FReach (bare G) (bare H) k := by
  induction h with
  | refl => exact FReach.refl _
  | step _ stp hrec => exact FReach.step hrec (FStep.of_step stp)

theorem FReach.forget {P Q : FSt} {k : Nat} (h : FReach P Q k) : ∃ j, Reach P.st Q.st j := by
  induction h with
  | refl => exact ⟨0, Reach.refl _⟩
  | step _ stp hrec =>
    obtain ⟨j, r⟩ := hrec
    cases stp with
    | addTerm => exact ⟨j + 1, Reach.step r (Step.addTerm _)⟩
    | add a hxn hyn => exact ⟨j + 1, Reach.step r (Step.add _ a hxn hyn)⟩
    | remove a ha => exact ⟨j + 1, Reach.step r (Step.remove _ a ha)⟩
    | identify u v hu hv hne => exact ⟨j + 1, Reach.step r (Step.identify _ u v hu hv hne)⟩
    | fill _ _ _ => exact ⟨j, r⟩

/-! ### Persistence of a filled term under reading C-I1 -/

theorem FStep.hasFilled {P Q : FSt} (h : FStep P Q) (hfl : P.HasFilled) : Q.HasFilled := by
  obtain ⟨x, hxn, fxl⟩ := hfl
  cases h with
  | addTerm => exact ⟨x, by show x < P.st.n + 1; omega, fxl⟩
  | add a _ _ => exact ⟨x, hxn, fxl⟩
  | remove a _ => exact ⟨x, hxn, fxl⟩
  | identify u v hu hv hne =>
    exact ⟨glue P.st.n u v x, glue_lt hu hv hne hxn, idF_of hu hv hne hxn fxl⟩
  | fill y _ _ =>
    refine ⟨x, hxn, ?_⟩
    simp only [FSt.fill, fxl, Bool.or_true]

/-- Under reading C-I1 a filled term never goes away: no sequence of changes ends in a state
with no filled term when it starts at a state with one. -/
theorem filled_persists {P Q : FSt} {k : Nat} (h : FReach P Q k) (hfl : P.HasFilled) :
    Q.HasFilled := by
  induction h with
  | refl => exact hfl
  | step _ stp hrec => exact stp.hasFilled hrec

/-! ## Seed 24: counting the filled terms -/

/-- How many of the terms `0 … m − 1` are filled. -/
def fcount (F : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => fcount F m + (if F m = true then 1 else 0)

/-- The number of filled terms of a state. -/
def FSt.fc (P : FSt) : Nat := fcount P.fl P.st.n

theorem fcount_congr {F F' : Nat → Bool} :
    ∀ m, (∀ x, x < m → F x = F' x) → fcount F m = fcount F' m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [fcount]
    rw [fcount_congr m (fun x hxn => h x (by omega)), h m (by omega)]

theorem fcount_zero {F : Nat → Bool} :
    ∀ m, (∀ x, x < m → F x = false) → fcount F m = 0
  | 0, _ => rfl
  | m + 1, h => by
    simp only [fcount]
    rw [fcount_zero m (fun x hxn => h x (by omega)), h m (by omega)]
    rfl

theorem fcount_fill {F : Nat → Bool} {x : Nat} (hfl : F x = false) :
    ∀ m, fcount (fun y => decide (y = x) || F y) m = fcount F m + (if x < m then 1 else 0)
  | 0 => rfl
  | m + 1 => by
    simp only [fcount]
    rw [fcount_fill hfl m]
    by_cases e : m = x
    · subst e
      have h1 : ¬ m < m := Nat.lt_irrefl m
      have h2 : m < m + 1 := Nat.lt_succ_self m
      have h3 : F m = false := hfl
      rw [if_neg h1, if_pos h2]
      simp [h3]
    · have h0 : decide (m = x) = false := decide_eq_false e
      simp only [h0, Bool.false_or]
      by_cases h : x < m
      · have h' : x < m + 1 := by omega
        rw [if_pos h, if_pos h']
        omega
      · have h' : ¬ x < m + 1 := by omega
        rw [if_neg h, if_neg h']
        omega

theorem fc_fill {P : FSt} {x : Nat} (hxn : x < P.st.n) (hfl : P.fl x = false) :
    (P.fill x).fc = P.fc + 1 := by
  show fcount (fun y => decide (y = x) || P.fl y) P.st.n = fcount P.fl P.st.n + 1
  rw [fcount_fill hfl, if_pos hxn]

theorem fc_addTerm {P : FSt} (hwf : P.WF) :
    fcount P.fl (P.st.n + 1) = P.fc := by
  simp only [fcount, FSt.fc, P.F_out hwf (Nat.le_refl _)]
  rfl

theorem ite_le_ite {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then 1 else 0 : Nat) ≤ (if q then 1 else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h hp)]
    exact Nat.le_refl _
  · rw [if_neg hp]
    exact Nat.zero_le _

/-- Counting an image: when every filled `w < m` of `Q` is the image under `f` of a filled
`w' < n` of `P`, `Q` has no more filled terms below `m` than `P` below `n`. -/
theorem fcount_image_le (f : Nat → Nat) (P : Nat → Bool) (m : Nat) :
    ∀ n (Q : Nat → Bool), (∀ w, w < m → Q w = true → ∃ w', w' < n ∧ f w' = w ∧ P w' = true) →
      fcount Q m ≤ fcount P n
  | 0, Q, h => by
    have : fcount Q m = 0 := fcount_zero m (fun w hwf => by
      cases hqq : Q w with
      | false => rfl
      | true =>
        obtain ⟨_, h1, _⟩ := h w hwf hqq
        exact absurd h1 (Nat.not_lt_zero _))
    omega
  | n + 1, Q, h => by
    let Q1 : Nat → Bool := fun w => Q w && !(decide (f n = w) && P n)
    have h1 : ∀ w, w < m → Q1 w = true → ∃ w', w' < n ∧ f w' = w ∧ P w' = true := by
      intro w hwf hqq
      simp only [Q1, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hqq
      obtain ⟨hqq, hnn⟩ := hqq
      obtain ⟨w', hwf', e, p⟩ := h w hwf hqq
      by_cases hwn : w' = n
      · subst hwn
        exfalso
        rcases hnn with hnn | hnn
        · exact hnn e
        · rw [p] at hnn
          exact absurd hnn (by decide)
      · exact ⟨w', by omega, e, p⟩
    have hrec := fcount_image_le f P m n Q1 h1
    have peel : ∀ m', fcount Q m' ≤
        fcount Q1 m' + (if (P n = true ∧ f n < m') then 1 else 0) := by
      intro m'
      induction m' with
      | zero => exact Nat.zero_le _
      | succ k ihk =>
        simp only [fcount]
        have hbb : (if (P n = true ∧ f n < k) then 1 else 0) ≤
            (if (P n = true ∧ f n < k + 1) then 1 else 0) :=
          ite_le_ite (fun c => ⟨c.1, by omega⟩)
        by_cases hq1 : Q1 k = true
        · have hqq : (if Q k = true then 1 else 0) ≤ (if Q1 k = true then 1 else 0) := by
            rw [if_pos hq1]
            split <;> omega
          omega
        · by_cases hqq : Q k = true
          · have hcc : (decide (f n = k) && P n) = true := by
              cases hh : (decide (f n = k) && P n) with
              | true => rfl
              | false =>
                exfalso
                apply hq1
                simp only [Q1, hqq, hh, Bool.not_false, Bool.and_self]
            have hcc' : f n = k ∧ P n = true := by
              simpa only [Bool.and_eq_true, decide_eq_true_eq] using hcc
            have c1 : ¬ (P n = true ∧ f n < k) := fun c => by omega
            have c2 : P n = true ∧ f n < k + 1 := ⟨hcc'.2, by omega⟩
            rw [if_neg c1] at ihk
            rw [if_pos c2]
            have : (if Q k = true then 1 else 0) ≤ 1 := by split <;> omega
            omega
          · have hq0 : (if Q k = true then 1 else 0) = 0 := if_neg hqq
            omega
    have := peel m
    have hp : (if (P n = true ∧ f n < m) then 1 else 0) ≤ (if P n = true then 1 else 0) :=
      ite_le_ite (fun c => c.1)
    show fcount Q m ≤ fcount P n + (if P n = true then 1 else 0)
    omega

theorem fc_identify_le (P : FSt) (u v : Nat) :
    fcount (idF P.st.n u v P.fl) (P.st.n - 1) ≤ P.fc := by
  refine fcount_image_le (glue P.st.n u v) P.fl (P.st.n - 1) P.st.n _ (fun w _ hqq => ?_)
  obtain ⟨_, w', h1, h2, h3⟩ := idF_iff.1 hqq
  exact ⟨w', h1, h3, h2⟩

/-! ## Seed 24: the cost of a result is the seed-23 cost plus the filled terms -/

/-- Sameness of seed-24 results with the terms named as given: seed-23 sameness of the assertions and the
same filled present terms (filling is a mark of the result). -/
def FSame (P Q : FSt) : Prop := Same3 P.st Q.st ∧ ∀ x, x < P.st.n → P.fl x = Q.fl x

theorem FSame.fc {P Q : FSt} (h : FSame P Q) : P.fc = Q.fc := by
  unfold FSt.fc
  rw [h.1.1]
  exact fcount_congr _ (fun x hxn => h.2 x (h.1.1 ▸ hxn))

theorem FSame.hasFilled {P Q : FSt} (h : FSame P Q) (hfl : P.HasFilled) : Q.HasFilled := by
  obtain ⟨x, hxn, fxl⟩ := hfl
  exact ⟨x, h.1.1 ▸ hxn, (h.2 x hxn) ▸ fxl⟩

/-- The seed-22 cost of the assertions plus the number of filled terms. -/
def pot (P : FSt) : Nat := phi P.st + P.fc

theorem FStep.pot_le {P Q : FSt} (h : FStep P Q) (hwf : P.WF) : pot Q ≤ pot P + 1 := by
  cases h with
  | addTerm =>
    have p := (Step.addTerm P.st).phi_le
    have e : (⟨P.st.addTerm, P.fl⟩ : FSt).fc = P.fc := fc_addTerm hwf
    show phi P.st.addTerm + (⟨P.st.addTerm, P.fl⟩ : FSt).fc ≤ phi P.st + P.fc + 1
    omega
  | add a hxn hyn =>
    have p := (Step.add P.st a hxn hyn).phi_le
    have e : (⟨P.st.add a, P.fl⟩ : FSt).fc = P.fc := rfl
    show phi (P.st.add a) + (⟨P.st.add a, P.fl⟩ : FSt).fc ≤ phi P.st + P.fc + 1
    omega
  | remove a ha =>
    have p := (Step.remove P.st a ha).phi_le
    have e : (⟨P.st.remove a, P.fl⟩ : FSt).fc = P.fc := rfl
    show phi (P.st.remove a) + (⟨P.st.remove a, P.fl⟩ : FSt).fc ≤ phi P.st + P.fc + 1
    omega
  | identify u v hu hv hne =>
    have p := (Step.identify P.st u v hu hv hne).phi_le
    have e : (⟨P.st.identify u v, idF P.st.n u v P.fl⟩ : FSt).fc ≤ P.fc := fc_identify_le P u v
    show phi (P.st.identify u v) + (⟨P.st.identify u v, idF P.st.n u v P.fl⟩ : FSt).fc ≤
      phi P.st + P.fc + 1
    omega
  | fill x hxn hfl =>
    have e := fc_fill hxn hfl
    show phi P.st + (P.fill x).fc ≤ phi P.st + P.fc + 1
    omega

theorem FReach.pot_le {P Q : FSt} {k : Nat} (h : FReach P Q k) (hwf : P.WF) :
    pot Q ≤ pot P + k := by
  induction h with
  | refl => omega
  | step r stp hrec =>
    have := stp.pot_le (r.wf hwf)
    omega

/-- The terms of `F0`, and the terms of `F` below `m`. -/
def fillTo (F0 F : Nat → Bool) (m x : Nat) : Bool := F0 x || (F x && decide (x < m))

/-- How many terms below `m` are filled by `F` and not by `F0`. -/
def gain (F0 F : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => gain F0 F m + (if (F m = true ∧ F0 m = false) then 1 else 0)

theorem gain_none (F : Nat → Bool) : ∀ m, gain (fun _ => false) F m = fcount F m
  | 0 => rfl
  | m + 1 => by
    simp only [gain, fcount, gain_none F m]
    cases F m <;> rfl

/-- Filling, one term at a time, the terms below `m` that `F` fills and `F0` does not. -/
theorem reach_fill_to (G : St) (F0 F : Nat → Bool) :
    ∀ m, m ≤ G.n → FReach ⟨G, F0⟩ ⟨G, fillTo F0 F m⟩ (gain F0 F m)
  | 0, _ => by
    have e : fillTo F0 F 0 = F0 := by
      funext x
      simp [fillTo]
    rw [e]
    exact FReach.refl _
  | m + 1, hm => by
    have hrec := reach_fill_to G F0 F m (by omega)
    by_cases c : F m = true ∧ F0 m = false
    · have hfl : fillTo F0 F m m = false := by
        simp [fillTo, c.2]
      have stp := FStep.fill ⟨G, fillTo F0 F m⟩ m (by show m < G.n; omega) hfl
      have e : (⟨G, fillTo F0 F m⟩ : FSt).fill m = ⟨G, fillTo F0 F (m + 1)⟩ := by
        simp only [FSt.fill, FSt.mk.injEq, true_and]
        funext y
        apply Bool.eq_iff_iff.2
        simp only [fillTo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro (h | h | h)
          · exact Or.inr ⟨h ▸ c.1, by omega⟩
          · exact Or.inl h
          · exact Or.inr ⟨h.1, by omega⟩
        · rintro (h | h)
          · exact Or.inr (Or.inl h)
          · rcases Nat.lt_or_ge y m with l | l
            · exact Or.inr (Or.inr ⟨h.1, l⟩)
            · exact Or.inl (by omega)
      have g : gain F0 F (m + 1) = gain F0 F m + 1 := by
        simp only [gain, if_pos c]
      rw [e] at stp
      rw [g]
      exact FReach.step hrec stp
    · have e : fillTo F0 F (m + 1) = fillTo F0 F m := by
        funext y
        apply Bool.eq_iff_iff.2
        simp only [fillTo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · rcases Nat.lt_or_ge y m with l | l
            · exact Or.inr ⟨h.1, l⟩
            · have ey : y = m := by omega
              subst ey
              cases h0 : F0 y with
              | true => exact Or.inl rfl
              | false => exact absurd ⟨h.1, h0⟩ c
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨h.1, by omega⟩
      have g : gain F0 F (m + 1) = gain F0 F m := by
        simp only [gain, if_neg c, Nat.add_zero]
      rw [e, g]
      exact hrec

/-- From the empty state, the plain assertions of a well-formed `P` and its filled terms are
reached in `phi P.st + P.fc` changes: additions, then fillings. -/
theorem reach_upper {P : FSt} (hwf : P.WF) :
    FReach (bare empty) ⟨P.st.plainSt, P.fl⟩ (phi P.st + P.fc) := by
  have r1 := FReach.of_reach (reach_plainSt hwf.1).reach
  have r2 := reach_fill_to P.st.plainSt (fun _ => false) P.fl P.st.plainSt.n (Nat.le_refl _)
  have e : fillTo (fun _ => false) P.fl P.st.plainSt.n = P.fl := by
    funext x
    cases hfl : P.fl x with
    | false => simp [fillTo, hfl]
    | true => simp [fillTo, hfl, St.plainSt, hwf.2 x hfl]
  rw [e, gain_none] at r2
  exact FReach.trans r1 r2

/-- `c` is the fewest changes. Task: from the empty state, reach some state of the result of
`P` (`FSame`). Comparison class: every finite run of `FStep` changes. Cost: the number of
changes. -/
def FCost (P : FSt) (c : Nat) : Prop :=
  (∃ Q, FSame Q P ∧ FReach (bare empty) Q c) ∧ ∀ Q k, FSame Q P → FReach (bare empty) Q k → c ≤ k

theorem FCost.unique {P : FSt} {c c' : Nat} (h : FCost P c) (h' : FCost P c') : c = c' := by
  obtain ⟨⟨Q, s, r⟩, lo⟩ := h
  obtain ⟨⟨Q', s', r'⟩, lo'⟩ := h'
  have a := lo Q' c' s' r'
  have b := lo' Q c s r
  omega

/-- The cost of a result of filled terms: the seed-23 cost of its assertions plus its number
of filled terms, as an exact minimum. -/
theorem fcost_eq_of_wf {P : FSt} (hwf : P.WF) {c : Nat} (hcc : Cost3 P.st c) :
    FCost P (c + P.fc) := by
  obtain ⟨⟨H, hH, s, e⟩, lo⟩ := cost3_iff.1 hcc
  have hHn : H.n = P.st.n := s.1
  have hY : (⟨H, P.fl⟩ : FSt).WF := ⟨hH, fun x hxn => hHn ▸ hwf.2 x hxn⟩
  have hfc : (⟨H, P.fl⟩ : FSt).fc = P.fc := by
    unfold FSt.fc
    simp only [hHn]
  refine ⟨⟨⟨H.plainSt, P.fl⟩, ⟨(same3_of_same (same_plainSt H).symm).trans s, fun _ _ => rfl⟩, ?_⟩,
    ?_⟩
  · have := reach_upper hY
    simp only [hfc, e] at this
    exact this
  · intro Z k sZ r
    have a := r.pot_le (bare_wf empty_wf)
    have b := lo Z.st (r.wf (bare_wf empty_wf)).1 sZ.1
    have f := sZ.fc
    have z : pot (bare empty) = 0 := rfl
    unfold pot at a z
    omega

/-- The same with only the assertions half of well-formedness: marks at or beyond the number of
terms are invisible to `FSame` and to `fc`, so they are cut off and `fcost_eq_of_wf` applies. -/
theorem fcost_eq {P : FSt} (hwf : P.st.WF) {c : Nat} (hcc : Cost3 P.st c) :
    FCost P (c + P.fc) := by
  let P' : FSt := ⟨P.st, fun x => P.fl x && decide (x < P.st.n)⟩
  have hP' : P'.WF := ⟨hwf, fun x h => by
    have h2 : (P.fl x && decide (x < P.st.n)) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2.2⟩
  have hs : FSame P' P := ⟨Same3.refl _, fun x hx => by
    have hx' : x < P.st.n := hx
    simp [P', hx']⟩
  have h := fcost_eq_of_wf hP' hcc
  rw [hs.fc] at h
  obtain ⟨⟨Q, sQ, r⟩, lo⟩ := h
  refine ⟨⟨Q, ⟨sQ.1, fun x hx => ?_⟩, r⟩, fun Z k sZ rZ => lo Z k ⟨sZ.1, fun x hx => ?_⟩ rZ⟩
  · have hx' : x < P.st.n := sQ.1.1 ▸ hx
    have := sQ.2 x hx
    simp [P', hx'] at this
    exact this
  · have hx' : x < P.st.n := sZ.1.1 ▸ hx
    have := sZ.2 x hx
    simp [P', hx']
    exact this

/-- Every state with well-formed assertions has a cost: the seed-23 cost exists, so the cost with fillings does. -/
theorem fcost_exists {P : FSt} (hwf : P.st.WF) : ∃ c, FCost P c := by
  obtain ⟨_, _, hcc⟩ := cost3_exists hwf
  exact ⟨_, fcost_eq hwf hcc⟩

/-- With nothing filled the cost is the seed-23 cost. -/
theorem fcost_bare {G : St} (hG : G.WF) {c : Nat} (hcc : Cost3 G c) : FCost (bare G) c := by
  have := fcost_eq (P := bare G) hG hcc
  have z : (bare G).fc = 0 := fcount_zero _ (fun _ _ => rfl)
  rw [z, Nat.add_zero] at this
  exact this

/-- Filling an unfilled present term raises the cost by exactly one. -/
theorem fill_cost {P : FSt} (hwf : P.st.WF) {c : Nat} (hcc : Cost3 P.st c) {x : Nat} (hxn : x < P.st.n)
    (hfl : P.fl x = false) : FCost P (c + P.fc) ∧ FCost (P.fill x) (c + P.fc + 1) := by
  refine ⟨fcost_eq hwf hcc, ?_⟩
  have := fcost_eq (P := P.fill x) hwf hcc
  rw [fc_fill hxn hfl, ← Nat.add_assoc] at this
  exact this

/-- `n` terms asserting nothing cost `n` changes. -/
theorem cost3_nothing (n : Nat) : Cost3 ⟨n, []⟩ n := by
  refine cost3_iff.2 ⟨⟨⟨n, []⟩, nothing_wf n, Same3.refl _, rfl⟩, fun H _ s => ?_⟩
  have e : H.n = n := s.1
  show n ≤ H.n + (plain H.A).length
  omega

/-- Two terms, both filled. -/
def pairFilled : FSt := ⟨⟨2, []⟩, fun x => decide (x < 2)⟩

/-- Two terms, both filled, after identifying them: one term, filled by reading C-I1. -/
def pairIdentified : FSt := ⟨pairFilled.st.identify 0 1, idF 2 0 1 pairFilled.fl⟩

theorem pairFilled_wf : pairFilled.WF :=
  ⟨nothing_wf 2, fun _ h => of_decide_eq_true h⟩

/-- Identifying two filled terms moves the cost by an even amount, from 4 to 2, where every
seed-23 change moves it by an odd amount (`step_cost3_odd`). -/
theorem identify_two_filled_even :
    FStep pairFilled pairIdentified ∧ FCost pairFilled 4 ∧ FCost pairIdentified 2 := by
  have stp : FStep pairFilled pairIdentified :=
    FStep.identify pairFilled 0 1 (by decide) (by decide) (by decide)
  have hwf := (stp.wf pairFilled_wf).1
  have a := fcost_eq pairFilled_wf.1 (cost3_nothing 2)
  have b := fcost_eq hwf (cost3_nothing 1)
  have za : pairFilled.fc = 2 := by decide
  have zb : pairIdentified.fc = 1 := by decide
  rw [za] at a
  rw [zb] at b
  exact ⟨stp, a, b⟩

/-- Filling an already filled term does not raise the cost, so `fill_cost` needs its hypothesis
that the term is unfilled: `pairFilled` costs 4, and so does `pairFilled` with term 0 filled
again. -/
theorem fill_needs_unfilled :
    FCost pairFilled 4 ∧ FCost (pairFilled.fill 0) 4 ∧ ¬ FCost (pairFilled.fill 0) 5 := by
  have a := fcost_eq pairFilled_wf.1 (cost3_nothing 2)
  have b := fcost_eq (P := pairFilled.fill 0) (nothing_wf 2) (cost3_nothing 2)
  have za : pairFilled.fc = 2 := by decide
  have zb : (pairFilled.fill 0).fc = 2 := by decide
  rw [za] at a
  rw [zb] at b
  exact ⟨a, b, fun h => by have := FCost.unique b h; omega⟩

/-! ## Seed 24: which results filled marks tell apart from the result asserting nothing -/

/-- The result with the same terms and the same filled terms, nothing asserted. -/
def nothingOf (P : FSt) : FSt := ⟨⟨P.st.n, []⟩, P.fl⟩

/-- Some filled present term has a loop of nonzero excess. -/
def Told (P : FSt) : Prop := ∃ x, x < P.st.n ∧ P.fl x = true ∧ excess P.st x x ≠ 0

/-- A result is told from nothing, by which filled terms balance, exactly when some filled
loop has nonzero excess. Balance is `WdpBatch4.TermBalances24` of the excess table. -/
theorem told_iff (P : FSt) :
    (∃ x, x < P.st.n ∧ ¬ (WdpBatch4.TermBalances24 (excess P.st) P.fl x ↔
      WdpBatch4.TermBalances24 (excess (nothingOf P).st) (nothingOf P).fl x)) ↔ Told P := by
  constructor
  · rintro ⟨x, hxn, hne⟩
    by_cases hfl : P.fl x = true
    · exact ⟨x, hxn, hfl, fun e => hne ⟨fun _ => ⟨hfl, rfl⟩, fun _ => ⟨hfl, e⟩⟩⟩
    · exfalso
      apply hne
      exact ⟨fun h => absurd h.1 hfl, fun h => absurd h.1 hfl⟩
  · rintro ⟨x, hxn, hfl, he⟩
    exact ⟨x, hxn, fun e => he (e.2 ⟨hfl, rfl⟩).2⟩

/-- A told result is not the result asserting nothing. -/
theorem told_not_nothing {P : FSt} (h : Told P) : ¬ Same3 P.st ⟨P.st.n, []⟩ := by
  intro s
  obtain ⟨x, hxn, _, he⟩ := h
  exact he ((Same3.loop s hxn).trans rfl)

/-- Told is a mark of the result: it agrees on any two states `FSame` to each other. -/
theorem told_congr {P Q : FSt} (h : FSame P Q) : Told P ↔ Told Q := by
  constructor
  · rintro ⟨x, hxn, hfl, he⟩
    exact ⟨x, h.1.1 ▸ hxn, (h.2 x hxn) ▸ hfl, (Same3.loop h.1 hxn) ▸ he⟩
  · rintro ⟨x, hxn, hfl, he⟩
    have hxn' : x < P.st.n := h.1.1 ▸ hxn
    exact ⟨x, hxn', (h.2 x hxn').symm ▸ hfl, fun e => he ((Same3.loop h.1 hxn').symm.trans e)⟩

/-- When every loop has excess zero, no choice of filled terms tells. -/
theorem never_told_of_loops_zero {G : St} (h : ∀ x, x < G.n → excess G x x = 0)
    (F : Nat → Bool) : ¬ Told ⟨G, F⟩ := by
  rintro ⟨x, hxn, _, he⟩
  exact he (h x hxn)

/-- A loop of nonzero excess at an unfilled term is one filling away from being told. -/
theorem told_after_fill {P : FSt} {x : Nat} (hxn : x < P.st.n) (he : excess P.st x x ≠ 0) :
    Told (P.fill x) :=
  ⟨x, hxn, by simp [FSt.fill], he⟩

/-- The three kinds of result neither asserting nothing nor told: a nonzero loop only at an
unfilled term (one filling tells); every loop zero and some two-way sum nonzero; every loop and
two-way sum zero and some sum around three terms nonzero. In the last two kinds no choice of
filled terms tells. -/
def ThreeKinds (P : FSt) : Prop :=
    (∃ x, x < P.st.n ∧ P.fl x = false ∧ excess P.st x x ≠ 0 ∧ Told (P.fill x)) ∨
    ((∀ x, x < P.st.n → excess P.st x x = 0) ∧
      (∃ x, x < P.st.n ∧ ∃ y, y < P.st.n ∧ excess P.st x y + excess P.st y x ≠ 0) ∧
      ∀ F : Nat → Bool, ¬ Told ⟨P.st, F⟩) ∨
    ((∀ x, x < P.st.n → excess P.st x x = 0) ∧
      (∀ x y, x < P.st.n → y < P.st.n → excess P.st x y + excess P.st y x = 0) ∧
      (∃ x, x < P.st.n ∧ ∃ y, y < P.st.n ∧ ∃ z, z < P.st.n ∧
        excess P.st x y + excess P.st y z + excess P.st z x ≠ 0) ∧
      ∀ F : Nat → Bool, ¬ Told ⟨P.st, F⟩)

/-- A result that is neither the one asserting nothing nor told is of one of the three kinds. -/
theorem not_told_cases (P : FSt) (hnn : ¬ Same3 P.st ⟨P.st.n, []⟩) (ht : ¬ Told P) :
    ThreeKinds P := by
  unfold ThreeKinds
  by_cases l0 : ∃ x, x < P.st.n ∧ excess P.st x x ≠ 0
  · obtain ⟨x, hxn, he⟩ := l0
    refine Or.inl ⟨x, hxn, ?_, he, told_after_fill hxn he⟩
    cases hfl : P.fl x with
    | false => rfl
    | true => exact absurd ⟨x, hxn, hfl, he⟩ ht
  · have l : ∀ x, x < P.st.n → excess P.st x x = 0 := fun x hxn => by
      by_cases e : excess P.st x x = 0
      · exact e
      · exact absurd ⟨x, hxn, e⟩ l0
    right
    by_cases t : ∃ x, x < P.st.n ∧ ∃ y, y < P.st.n ∧ excess P.st x y + excess P.st y x ≠ 0
    · exact Or.inl ⟨l, t, never_told_of_loops_zero l⟩
    · have two : ∀ x y, x < P.st.n → y < P.st.n → excess P.st x y + excess P.st y x = 0 := by
        intro x y hxn hyn
        by_cases e : excess P.st x y + excess P.st y x = 0
        · exact e
        · exact absurd ⟨x, hxn, y, hyn, e⟩ t
      by_cases a : ∃ x, x < P.st.n ∧ ∃ y, y < P.st.n ∧ ∃ z, z < P.st.n ∧
          excess P.st x y + excess P.st y z + excess P.st z x ≠ 0
      · exact Or.inr ⟨l, two, a, never_told_of_loops_zero l⟩
      · exfalso
        apply hnn
        refine (same3_nothing_iff_obstructionFree P.st).2 ⟨l, fun x y _ hyn => two x y (by omega) hyn,
          fun x y z hxy hyz hz => ?_⟩
        by_cases e : excess P.st x y + excess P.st y z + excess P.st z x = 0
        · exact e
        · exact absurd ⟨x, by omega, y, by omega, z, hz, e⟩ a

/-! ### Witnesses of the three kinds -/

/-- `a; ara`, `a` filled. -/
def toldOne : FSt := ⟨⟨1, [⟨.r, 0, 0⟩]⟩, fun x => decide (x = 0)⟩

/-- `a b; brb`, `a` filled. -/
def awayOne : FSt := ⟨⟨2, [⟨.r, 1, 1⟩]⟩, fun x => decide (x = 0)⟩

/-- `a b; arb`, both filled. -/
def twoWayFilled : FSt := ⟨⟨2, [⟨.r, 0, 1⟩]⟩, fun x => decide (x < 2)⟩

/-- Three terms with `arb` and `bsa`. -/
def arcThree : St := ⟨3, [⟨.r, 0, 1⟩, ⟨.s, 1, 0⟩]⟩

theorem toldOne_told : Told toldOne := ⟨0, by decide, rfl, by decide⟩

theorem awayOne_fixture : ¬ Told awayOne ∧ Told (awayOne.fill 1) := by
  refine ⟨?_, told_after_fill (by decide) (by decide)⟩
  rintro ⟨x, hxn, hfl, he⟩
  have hxn' : x < 2 := hxn
  cases x with
  | zero => exact he (by decide)
  | succ k =>
    cases k with
    | zero => exact absurd hfl (by decide)
    | succ j => omega

/-- Both hypotheses of `not_told_cases` are needed: a told result (`a; ara`, `a` filled) is none
of the three kinds, and neither is the result asserting nothing on a filled term. -/
theorem not_told_cases_needs_hyps :
    (Told toldOne ∧ ¬ ThreeKinds toldOne) ∧
      (¬ Told (nothingOf toldOne) ∧
        Same3 (nothingOf toldOne).st ⟨(nothingOf toldOne).st.n, []⟩ ∧
        ¬ ThreeKinds (nothingOf toldOne)) := by
  refine ⟨⟨toldOne_told, ?_⟩, ?_, Same3.refl _, ?_⟩
  · rintro (⟨x, hxn, hfl, _⟩ | ⟨l, _⟩ | ⟨l, _⟩)
    · have h1 : x < 1 := hxn
      have : x = 0 := by omega
      subst this
      exact absurd hfl (by decide)
    · exact absurd (l 0 (by decide)) (by decide)
    · exact absurd (l 0 (by decide)) (by decide)
  · rintro ⟨x, hxn, hfl, he⟩
    exact he rfl
  · rintro (⟨x, hxn, hfl, he, _⟩ | ⟨_, ⟨x, hxn, y, hyn, e⟩, _⟩ | ⟨_, _, ⟨x, hxn, y, hyn, z, hzn, e⟩, _⟩)
    · exact he rfl
    · exact e rfl
    · exact e rfl

/-- `a b; arb`, both filled: not the result asserting nothing, and no filling tells. -/
theorem twoWayFilled_never_told (F : Nat → Bool) :
    ¬ Same3 twoWayFilled.st ⟨twoWayFilled.st.n, []⟩ ∧ ¬ Told ⟨twoWayFilled.st, F⟩ := by
  refine ⟨fun s => ?_, never_told_of_loops_zero (fun x hxn => ?_) F⟩
  · have := Same3.twoWay s (x := 0) (y := 1) (by decide) (by decide)
    exact absurd this (by decide)
  · have hxn' : x < 2 := hxn
    cases x with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ j => omega

/-- Identifying the two terms of `twoWayFilled` gives `a; ara` with `a` filled: told. -/
theorem identify_tells :
    FStep twoWayFilled ⟨twoWayFilled.st.identify 0 1, idF 2 0 1 twoWayFilled.fl⟩ ∧
      ¬ Told twoWayFilled ∧ Told ⟨twoWayFilled.st.identify 0 1, idF 2 0 1 twoWayFilled.fl⟩ :=
  ⟨FStep.identify _ 0 1 (by decide) (by decide) (by decide),
    (twoWayFilled_never_told _).2, ⟨0, by decide, by decide, by decide⟩⟩

/-- `a b c; arb bsa`, every term filled: not the result asserting nothing, every two-way sum
zero, a sum around the three terms nonzero, and no filling tells. -/
theorem aroundFilled_never_told (F : Nat → Bool) :
    ¬ Same3 arcThree ⟨3, []⟩ ∧ excess arcThree 0 1 + excess arcThree 1 0 = 0 ∧
      excess arcThree 0 1 + excess arcThree 1 2 + excess arcThree 2 0 ≠ 0 ∧
      ¬ Told ⟨arcThree, F⟩ := by
  refine ⟨fun s => ?_, by decide, by decide, never_told_of_loops_zero (fun x hxn => ?_) F⟩
  · have := Same3.around s (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide)
    exact absurd this (by decide)
  · have hxn' : x < 3 := hxn
    cases x with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ j =>
        cases j with
        | zero => decide
        | succ i => omega

/-! ## Seed 24: reachability between results -/

/-- Some run of changes from `P` ends at a state of the result of `Q`. -/
def FReachR (P Q : FSt) : Prop := ∃ k Q', FReach P Q' k ∧ FSame Q' Q

theorem reach_clear_f (n : Nat) (F : Nat → Bool) :
    ∀ A : List Atom, FReach ⟨⟨n, A⟩, F⟩ ⟨⟨n, []⟩, F⟩ A.length
  | [] => FReach.refl _
  | a :: t => by
    have stp : FStep ⟨⟨n, a :: t⟩, F⟩ ⟨⟨n, t⟩, F⟩ := by
      simpa only [St.remove, del_cons_self] using
        FStep.remove ⟨⟨n, a :: t⟩, F⟩ a List.mem_cons_self
    have := FReach.trans (FReach.single stp) (reach_clear_f n F t)
    rw [List.length_cons, Nat.add_comm]
    exact this

theorem reach_grow_f (n : Nat) (F : Nat → Bool) :
    ∀ m, FReach ⟨⟨n, []⟩, F⟩ ⟨⟨n + m, []⟩, F⟩ m
  | 0 => FReach.refl _
  | m + 1 => FReach.step (reach_grow_f n F m) (FStep.addTerm ⟨⟨n + m, []⟩, F⟩)

theorem reach_atoms_f (n : Nat) (F : Nat → Bool) :
    ∀ L : List Atom, (∀ a ∈ L, a.x < n ∧ a.y < n) →
      FReach ⟨⟨n, []⟩, F⟩ ⟨⟨n, L⟩, F⟩ L.length
  | [], _ => FReach.refl _
  | a :: L, h =>
    FReach.step (reach_atoms_f n F L (fun b hbb => h b (List.mem_cons_of_mem _ hbb)))
      (FStep.add ⟨⟨n, L⟩, F⟩ a (h a List.mem_cons_self).1 (h a List.mem_cons_self).2)

/-- Identifying the terms down to one: the one term is filled exactly when some term was. -/
theorem collapse_f : ∀ (m : Nat) (F : Nat → Bool), (∀ x, F x = true → x < m + 1) →
    ∃ F' : Nat → Bool, FReach ⟨⟨m + 1, []⟩, F⟩ ⟨⟨1, []⟩, F'⟩ m ∧
      (F' 0 = true ↔ ∃ x, x < m + 1 ∧ F x = true) ∧ ∀ x, F' x = true → x < 1
  | 0, F, hF => by
    refine ⟨F, FReach.refl _, ⟨fun h => ⟨0, Nat.zero_lt_one, h⟩, ?_⟩, hF⟩
    rintro ⟨x, hxn, h⟩
    have : x = 0 := by omega
    rw [this] at h
    exact h
  | m + 1, F, hF => by
    have stp : FStep ⟨⟨m + 2, []⟩, F⟩ ⟨⟨m + 1, []⟩, idF (m + 2) 0 (m + 1) F⟩ :=
      FStep.identify ⟨⟨m + 2, []⟩, F⟩ 0 (m + 1) (by show 0 < m + 2; omega)
        (by show m + 1 < m + 2; omega) (by omega)
    obtain ⟨F', r, h1, h2⟩ := collapse_f m (idF (m + 2) 0 (m + 1) F)
      (fun x hxn => by have := (idF_iff.1 hxn).1; omega)
    refine ⟨F', ?_, ?_, h2⟩
    · have := FReach.trans (FReach.single stp) r
      rw [Nat.add_comm 1 m] at this
      exact this
    · rw [h1]
      constructor
      · rintro ⟨x, _, hxn⟩
        obtain ⟨_, w', hwf', hfl, _⟩ := idF_iff.1 hxn
        exact ⟨w', hwf', hfl⟩
      · rintro ⟨x, hxn, hfl⟩
        have hgl := glue_lt (n := m + 2) (u := 0) (v := m + 1) (by omega) (by omega) (by omega) hxn
        exact ⟨glue (m + 2) 0 (m + 1) x, by omega,
          idF_of (u := 0) (v := m + 1) (by omega) (by omega) (by omega) hxn hfl⟩

theorem glue_move {N x0 w : Nat} (h : x0 < N) :
    glue (N + 1) x0 0 w = if w = 0 then x0 else if w = N then 0 else w := by
  unfold glue
  have e : N + 1 - 1 = N := by omega
  rw [e]
  by_cases a : w = 0
  · rw [if_pos a, if_pos a, if_neg (by omega : ¬ x0 = N)]
  · rw [if_neg a, if_neg a]

/-- Moving a filled term: with term `0` filled and the terms of `T` filled, identifying `x0`
with `0` leaves exactly the filled terms of `T`, when `T` fills `x0` and not `0`. -/
theorem idF_move {N x0 : Nat} {T : Nat → Bool} (h1 : 0 < x0) (h2 : x0 < N) (h0 : T 0 = false)
    (hx0 : T x0 = true) (hTT : ∀ x, T x = true → x < N) :
    idF (N + 1) x0 0 (fillTo (fun x => decide (x = 0)) T (N + 1)) = T := by
  funext w
  apply Bool.eq_iff_iff.2
  rw [idF_iff]
  simp only [fillTo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, w', _, hfl, hgl⟩
    rw [glue_move h2] at hgl
    by_cases a : w' = 0
    · rw [if_pos a] at hgl
      subst hgl
      exact hx0
    · rw [if_neg a] at hgl
      rcases hfl with e | ⟨hTw, _⟩
      · exact absurd e a
      · by_cases b : w' = N
        · have := hTT _ hTw
          omega
        · rw [if_neg b] at hgl
          subst hgl
          exact hTw
  · intro hwf
    have hwN := hTT w hwf
    refine ⟨by omega, ?_⟩
    by_cases a : w = x0
    · subst a
      exact ⟨0, by omega, Or.inl rfl, by rw [glue_move h2, if_pos rfl]⟩
    · have w0 : w ≠ 0 := by
        intro e
        subst e
        rw [h0] at hwf
        exact absurd hwf (by decide)
      exact ⟨w, by omega, Or.inr ⟨hwf, by omega⟩, by rw [glue_move h2, if_neg w0, if_neg (by omega)]⟩

theorem fill_same (Q : FSt) : FSame ⟨Q.st.plainSt, Q.fl⟩ Q :=
  ⟨same3_of_same (same_plainSt Q.st).symm, fun _ _ => rfl⟩

/-- From one term, filled or not, to every result with a term whose filled terms allow it. -/
theorem reach_from_one {F1 : Nat → Bool} (h1 : ∀ x, F1 x = true → x < 1) {Q : FSt}
    (hY : Q.WF) (hnn : 0 < Q.st.n) (hfl : F1 0 = true → Q.HasFilled) :
    FReachR ⟨⟨1, []⟩, F1⟩ Q := by
  have hpl : ∀ a ∈ plain Q.st.A, a.x < Q.st.n ∧ a.y < Q.st.n :=
    fun a ha => hY.1 a (mem_of_mem_plain ha)
  have e1 : 1 + (Q.st.n - 1) = Q.st.n := by omega
  have onlyZero : ∀ x, F1 x = true → x = 0 := fun x hxn => by have := h1 x hxn; omega
  -- the easy case: every filled term of the start is filled in the target
  have easy : (∀ x, F1 x = true → Q.fl x = true) → FReachR ⟨⟨1, []⟩, F1⟩ Q := by
    intro sub
    have r1 := reach_grow_f 1 F1 (Q.st.n - 1)
    rw [e1] at r1
    have r2 := reach_fill_to ⟨Q.st.n, []⟩ F1 Q.fl Q.st.n (Nat.le_refl _)
    have eF : fillTo F1 Q.fl Q.st.n = Q.fl := by
      funext x
      cases h : F1 x with
      | true => simp [fillTo, h, sub x h]
      | false =>
        cases hyn : Q.fl x with
        | false => simp [fillTo, h, hyn]
        | true => simp [fillTo, h, hyn, hY.2 x hyn]
    rw [eF] at r2
    have r3 := reach_atoms_f Q.st.n Q.fl (plain Q.st.A) hpl
    exact ⟨_, _, (r1.trans r2).trans r3, fill_same Q⟩
  cases h0 : F1 0 with
  | false =>
    exact easy (fun x hxn => by have := onlyZero x hxn; subst this; rw [h0] at hxn; exact absurd hxn (by decide))
  | true =>
    cases hY0 : Q.fl 0 with
    | true =>
      exact easy (fun x hxn => by have := onlyZero x hxn; subst this; exact hY0)
    | false =>
      obtain ⟨x0, hx0, fx0⟩ := hfl h0
      have hx0' : 0 < x0 := by
        cases x0 with
        | zero => rw [hY0] at fx0; exact absurd fx0 (by decide)
        | succ k => omega
      have eF : F1 = fun x => decide (x = 0) := by
        funext x
        cases hxn : F1 x with
        | true => simp [onlyZero x hxn]
        | false =>
          have : x ≠ 0 := by
            intro e
            subst e
            rw [h0] at hxn
            exact absurd hxn (by decide)
          simp [this]
      subst eF
      have r1 := reach_grow_f 1 (fun x => decide (x = 0)) Q.st.n
      rw [Nat.add_comm 1 Q.st.n] at r1
      have r2 := reach_fill_to ⟨Q.st.n + 1, []⟩ (fun x => decide (x = 0)) Q.fl (Q.st.n + 1)
        (Nat.le_refl _)
      have stp : FStep ⟨⟨Q.st.n + 1, []⟩, fillTo (fun x => decide (x = 0)) Q.fl (Q.st.n + 1)⟩
          ⟨⟨Q.st.n, []⟩,
            idF (Q.st.n + 1) x0 0 (fillTo (fun x => decide (x = 0)) Q.fl (Q.st.n + 1))⟩ :=
        FStep.identify _ x0 0 (by show x0 < Q.st.n + 1; omega) (by show 0 < Q.st.n + 1; omega)
          (by omega)
      rw [idF_move hx0' hx0 hY0 fx0 hY.2] at stp
      have r3 := reach_atoms_f Q.st.n Q.fl (plain Q.st.A) hpl
      exact ⟨_, _, ((r1.trans r2).step stp).trans r3, fill_same Q⟩

/-- Reachability between results under reading C-I1: a result reaches another exactly when the
other has a term or the first is empty, and the other has a filled term or the first has none. -/
theorem filled_reach_iff {P Q : FSt} (hX : P.WF) (hY : Q.WF) :
    FReachR P Q ↔ (0 < Q.st.n ∨ P.st.n = 0) ∧ (Q.HasFilled ∨ ¬ P.HasFilled) := by
  constructor
  · rintro ⟨k, Q', r, s⟩
    refine ⟨?_, ?_⟩
    · by_cases h0 : P.st.n = 0
      · exact Or.inr h0
      · obtain ⟨j, rG⟩ := r.forget
        exact Or.inl (s.1.1 ▸ rG.n_pos hX.1 (by omega))
    · by_cases hfl : P.HasFilled
      · exact Or.inl (s.hasFilled (filled_persists r hfl))
      · exact Or.inr hfl
  · rintro ⟨hnn, hfill⟩
    cases P with
    | mk G F =>
      by_cases h0 : G.n = 0
      · have hG : G = empty := eq_empty_of_wf hX.1 h0
        subst hG
        have hF : F = fun _ => false :=
          funext fun x => FSt.F_out (P := ⟨empty, F⟩) hX (Nat.zero_le x)
        subst hF
        exact ⟨_, _, reach_upper hY, fill_same Q⟩
      · have hYn : 0 < Q.st.n := by
          rcases hnn with h | h
          · exact h
          · exact absurd h h0
        obtain ⟨m, hm⟩ : ∃ m, G.n = m + 1 := ⟨G.n - 1, by omega⟩
        cases G with
        | mk n A =>
          have hm' : n = m + 1 := hm
          subst hm'
          have r1 := reach_clear_f (m + 1) F A
          obtain ⟨F', r2, hiff, h1⟩ := collapse_f m F (fun x hxn => hX.2 x hxn)
          obtain ⟨k, Q', r3, s⟩ := reach_from_one h1 hY hYn (fun h => by
            rcases hfill with h' | h'
            · exact h'
            · exact absurd (hiff.1 h) h')
          exact ⟨_, _, (r1.trans r2).trans r3, s⟩

/-- One term, filled. -/
def oneFilled : FSt := ⟨⟨1, []⟩, fun x => decide (x = 0)⟩

/-- The seed-23 reach criterion (for the assertions alone) fails for filled marks exactly on the
pairs from a result with a filled term to one without. -/
theorem seed23_criterion_fails_iff {P Q : FSt} (hX : P.WF) (hY : Q.WF) :
    (ReachR P.st Q.st ∧ ¬ FReachR P Q) ↔
      (0 < Q.st.n ∨ P.st.n = 0) ∧ P.HasFilled ∧ ¬ Q.HasFilled := by
  rw [reach_criterion hX.1 hY.1]
  constructor
  · rintro ⟨a, hnot⟩
    refine ⟨a, ?_⟩
    by_cases hxn : P.HasFilled
    · by_cases hyn : Q.HasFilled
      · exact absurd ((filled_reach_iff hX hY).2 ⟨a, Or.inl hyn⟩) hnot
      · exact ⟨hxn, hyn⟩
    · exact absurd ((filled_reach_iff hX hY).2 ⟨a, Or.inr hxn⟩) hnot
  · rintro ⟨a, hxn, hyn⟩
    refine ⟨a, fun h => ?_⟩
    rcases ((filled_reach_iff hX hY).1 h).2 with h' | h'
    · exact hyn h'
    · exact h' hxn

/-- The witness: `a` filled and `a` unfilled each have a term, the seed-23 criterion holds, and the
first never reaches the second. -/
theorem oneFilled_not_reach :
    ReachR oneFilled.st (bare ⟨1, []⟩).st ∧ ¬ FReachR oneFilled (bare ⟨1, []⟩) := by
  refine ⟨(reach_criterion (nothing_wf 1) (nothing_wf 1)).2 (Or.inl (by decide)), ?_⟩
  rintro ⟨k, Q', r, s⟩
  obtain ⟨x, _, fxl⟩ := s.hasFilled (filled_persists r ⟨0, by decide, rfl⟩)
  exact Bool.noConfusion fxl

/-- No terms and term 0 marked: the assertions are well formed, the marks are not. -/
def badStart : FSt := ⟨empty, fun x => decide (x = 0)⟩

/-- Runs from `badStart` keep either the stray state or a filled present term. -/
theorem bad_start_inv {P Q : FSt} {k : Nat} (h : FReach P Q k)
    (h0 : P.st.n = 0 ∧ P.fl 0 = true ∧ P.st.A = []) :
    (Q.st.n = 0 ∧ Q.fl 0 = true ∧ Q.st.A = []) ∨ Q.HasFilled := by
  induction h with
  | refl => exact Or.inl h0
  | step _ stp ih =>
    rcases ih with ⟨h1, h2, h3⟩ | hh
    · right
      cases stp with
      | addTerm => exact ⟨0, by show 0 < _ + 1; omega, h2⟩
      | add a hxn hyn => omega
      | remove a ha => rw [h3] at ha; exact absurd ha (by simp)
      | identify u v hu hv hne => omega
      | fill x hxn hfl => omega
    · exact Or.inr (stp.hasFilled hh)

/-- The marks half of `FSt.WF` is read by `filled_reach_iff`: `badStart` has well-formed
assertions, the target (one term, nothing marked) is well formed, the right side holds, and the
run does not exist. Only the marks clause of the start fails. -/
theorem badStart_fixture :
    badStart.st.WF ∧ (bare ⟨1, []⟩).WF ∧ ¬ badStart.WF ∧
    ((0 < (bare ⟨1, []⟩).st.n ∨ badStart.st.n = 0) ∧
      ((bare ⟨1, []⟩).HasFilled ∨ ¬ badStart.HasFilled)) ∧
    ¬ FReachR badStart (bare ⟨1, []⟩) := by
  refine ⟨empty_wf, bare_wf (nothing_wf 1), fun h => ?_, ⟨Or.inl (by decide), Or.inr ?_⟩, ?_⟩
  · exact absurd (h.2 0 (by decide)) (by decide)
  · rintro ⟨x, hx, _⟩
    exact absurd hx (by simp [badStart, empty])
  · rintro ⟨k, Q', r, s⟩
    rcases bad_start_inv r ⟨rfl, by decide, rfl⟩ with ⟨h1, _, _⟩ | hh
    · have hn : Q'.st.n = 1 := s.1.1
      omega
    · obtain ⟨x, _, fxl⟩ := s.hasFilled hh
      exact Bool.noConfusion fxl

/-- Reading C-I2 (a merged term is filled only if both terms were) lets a filled term go away. -/
def idF2 (n u v : Nat) (F : Nat → Bool) (w : Nat) : Bool :=
  decide (w < n - 1) && (List.range n).all (fun w' => !decide (glue n u v w' = w) || F w')

/-- Witness for readings C-I2 and C-I1 side by side: `a` filled, a term added, and the two
terms identified. Reading C-I1 fills the merged term, reading C-I2 fills no term. -/
theorem i2_unfills :
    FStep oneFilled ⟨oneFilled.st.addTerm, oneFilled.fl⟩ ∧
      idF 2 0 1 oneFilled.fl 0 = true ∧ ∀ w, idF2 2 0 1 oneFilled.fl w = false := by
  refine ⟨FStep.addTerm _, by decide, fun w => ?_⟩
  cases w with
  | zero => decide
  | succ k =>
    have : decide (k + 1 < 2 - 1) = false := decide_eq_false (by omega)
    simp only [idF2, this, Bool.false_and]

/-! ## Seed 25: filled triples -/

/-- Three terms, in the order they are gone round. -/
structure Tri where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

/-- Three present terms of a state with `n` terms. -/
def Tri.Within (n : Nat) (t : Tri) : Prop := t.x < n ∧ t.y < n ∧ t.z < n

/-- Three different terms. -/
def Tri.Distinct (t : Tri) : Prop := t.x ≠ t.y ∧ t.y ≠ t.z ∧ t.x ≠ t.z

/-- Written from the least term. -/
def Tri.Least (t : Tri) : Prop := t.x ≤ t.y ∧ t.x ≤ t.z

instance (t : Tri) : Decidable t.Distinct := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (n : Nat) (t : Tri) : Decidable (t.Within n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (t : Tri) : Decidable t.Least := inferInstanceAs (Decidable (_ ∧ _))

/-- The terms moved by `f`, the order kept. -/
def Tri.map (f : Nat → Nat) (t : Tri) : Tri := ⟨f t.x, f t.y, f t.z⟩

/-- The same way round, written from its least term. -/
def Tri.norm (t : Tri) : Tri :=
  if t.x ≤ t.y then (if t.x ≤ t.z then t else ⟨t.z, t.x, t.y⟩)
  else (if t.y ≤ t.z then ⟨t.y, t.z, t.x⟩ else ⟨t.z, t.x, t.y⟩)

theorem Tri.norm_least (t : Tri) : t.norm.Least := by
  obtain ⟨x, y, z⟩ := t
  dsimp only [Tri.norm, Tri.Least]
  split
  · split
    · next h1 h2 => dsimp only; exact ⟨by omega, by omega⟩
    · next h1 h2 => dsimp only; exact ⟨by omega, by omega⟩
  · split
    · next h1 h2 => dsimp only; exact ⟨by omega, by omega⟩
    · next h1 h2 => dsimp only; exact ⟨by omega, by omega⟩

theorem Tri.norm_within {n : Nat} {t : Tri} (h : t.Within n) : t.norm.Within n := by
  obtain ⟨x, y, z⟩ := t
  dsimp only [Tri.norm]
  split
  · split
    · exact h
    · exact ⟨h.2.2, h.1, h.2.1⟩
  · split
    · exact ⟨h.2.1, h.2.2, h.1⟩
    · exact ⟨h.2.2, h.1, h.2.1⟩

theorem Tri.norm_distinct {t : Tri} (h : t.Distinct) : t.norm.Distinct := by
  obtain ⟨x, y, z⟩ := t
  have h1 : x ≠ y := h.1
  have h2 : y ≠ z := h.2.1
  have h3 : x ≠ z := h.2.2
  dsimp only [Tri.norm]
  split
  · split
    · exact ⟨h1, h2, h3⟩
    · exact ⟨fun e => h3 e.symm, h1, fun e => h2 e.symm⟩
  · split
    · exact ⟨h2, fun e => h3 e.symm, fun e => h1 e.symm⟩
    · exact ⟨fun e => h3 e.symm, h1, fun e => h2 e.symm⟩

/-- The list with every triple kept once (the first occurrence dropped when a later one exists). -/
def dedup : List Tri → List Tri
  | [] => []
  | t :: l => if t ∈ l then dedup l else t :: dedup l

theorem mem_dedup {t : Tri} : ∀ {l : List Tri}, t ∈ dedup l ↔ t ∈ l
  | [] => Iff.rfl
  | s :: l => by
    unfold dedup
    by_cases h : s ∈ l
    · rw [if_pos h, mem_dedup]
      constructor
      · exact List.mem_cons_of_mem _
      · intro m
        rcases List.mem_cons.1 m with e | m'
        · exact e ▸ h
        · exact m'
    · rw [if_neg h, List.mem_cons, List.mem_cons, mem_dedup]

theorem dedup_nodup : ∀ l : List Tri, (dedup l).Nodup
  | [] => List.nodup_nil
  | s :: l => by
    unfold dedup
    by_cases h : s ∈ l
    · rw [if_pos h]
      exact dedup_nodup l
    · rw [if_neg h]
      exact List.nodup_cons.2 ⟨fun m => h (mem_dedup.1 m), dedup_nodup l⟩

theorem length_dedup_le : ∀ l : List Tri, (dedup l).length ≤ l.length
  | [] => Nat.le_refl _
  | s :: l => by
    unfold dedup
    have := length_dedup_le l
    by_cases h : s ∈ l
    · rw [if_pos h]
      simp only [List.length_cons]
      omega
    · rw [if_neg h]
      simp only [List.length_cons]
      omega

/-- The filled triples after identifying `u` and `v` in a state of `n` terms (reading C-I1,
admission): a triple left without three different terms is dropped, triples that become one are
one. -/
def carry (n u v : Nat) (T : List Tri) : List Tri :=
  dedup (T.filterMap (fun t => if (t.map (glue n u v)).Distinct then some (t.map (glue n u v)).norm
    else none))

theorem length_carry_le (n u v : Nat) (T : List Tri) : (carry n u v T).length ≤ T.length :=
  Nat.le_trans (length_dedup_le _) (List.length_filterMap_le _ _)

theorem mem_carry {n u v : Nat} {T : List Tri} {t : Tri} (h : t ∈ carry n u v T) :
    ∃ s ∈ T, (s.map (glue n u v)).Distinct ∧ t = (s.map (glue n u v)).norm := by
  unfold carry at h
  obtain ⟨s, hs, e⟩ := List.mem_filterMap.1 (mem_dedup.1 h)
  by_cases hd : (s.map (glue n u v)).Distinct
  · rw [if_pos hd] at e
    exact ⟨s, hs, hd, (Option.some.inj e).symm⟩
  · rw [if_neg hd] at e
    cases e

/-- A seed-25 state: the seed-22 state and its filled triples. -/
structure TSt where
  st : St
  T : List Tri

/-- Assertions between present terms; every filled triple three different present terms,
written from its least term, each listed once. -/
def TSt.WF (P : TSt) : Prop :=
  P.st.WF ∧ (∀ t ∈ P.T, t.Within P.st.n ∧ t.Distinct ∧ t.Least) ∧ P.T.Nodup

/-- The five changes: the four of `PairExcessCost.Step` with the triples carried, and filling a
triple (given from its least term, not yet filled). -/
inductive TStep : TSt → TSt → Prop
  | addTerm (P : TSt) : TStep P ⟨P.st.addTerm, P.T⟩
  | add (P : TSt) (a : Atom) (hxn : a.x < P.st.n) (hyn : a.y < P.st.n) : TStep P ⟨P.st.add a, P.T⟩
  | remove (P : TSt) (a : Atom) (h : a ∈ P.st.A) : TStep P ⟨P.st.remove a, P.T⟩
  | identify (P : TSt) (u v : Nat) (hu : u < P.st.n) (hv : v < P.st.n) (hne : u ≠ v) :
      TStep P ⟨P.st.identify u v, carry P.st.n u v P.T⟩
  | fill (P : TSt) (t : Tri) (hwf : t.Within P.st.n) (hd : t.Distinct) (hl : t.Least)
      (hnn : t ∉ P.T) : TStep P ⟨P.st, t :: P.T⟩

/-- `k` changes in a row. -/
inductive TReach : TSt → TSt → Nat → Prop
  | refl (P : TSt) : TReach P P 0
  | step {P Q Z : TSt} {k : Nat} : TReach P Q k → TStep Q Z → TReach P Z (k + 1)

theorem TReach.trans {P Q Z : TSt} {j k : Nat} (h1 : TReach P Q j) (h2 : TReach Q Z k) :
    TReach P Z (j + k) := by
  induction h2 with
  | refl => exact h1
  | step _ stp hrec => exact TReach.step hrec stp

theorem TReach.single {P Q : TSt} (h : TStep P Q) : TReach P Q 1 :=
  TReach.step (TReach.refl P) h

theorem carry_wf {n u v : Nat} (hu : u < n) (hv : v < n) (hne : u ≠ v) {T : List Tri}
    (hTT : ∀ t ∈ T, t.Within n) :
    ∀ t ∈ carry n u v T, t.Within (n - 1) ∧ t.Distinct ∧ t.Least := by
  intro t ht
  obtain ⟨s, hs, hd, e⟩ := mem_carry ht
  subst e
  exact ⟨Tri.norm_within ⟨glue_lt hu hv hne (hTT s hs).1, glue_lt hu hv hne (hTT s hs).2.1,
    glue_lt hu hv hne (hTT s hs).2.2⟩, Tri.norm_distinct hd, Tri.norm_least _⟩

theorem TStep.wf {P Q : TSt} (h : TStep P Q) (hwf : P.WF) : Q.WF := by
  obtain ⟨hG, hTT, hN⟩ := hwf
  cases h with
  | addTerm =>
    refine ⟨(Step.addTerm P.st).wf hG, fun t ht => ?_, hN⟩
    obtain ⟨⟨a, b, c⟩, d, e⟩ := hTT t ht
    exact ⟨⟨by show t.x < P.st.n + 1; omega, by show t.y < P.st.n + 1; omega,
      by show t.z < P.st.n + 1; omega⟩, d, e⟩
  | add a hxn hyn => exact ⟨(Step.add P.st a hxn hyn).wf hG, hTT, hN⟩
  | remove a ha => exact ⟨(Step.remove P.st a ha).wf hG, hTT, hN⟩
  | identify u v hu hv hne =>
    exact ⟨(Step.identify P.st u v hu hv hne).wf hG,
      carry_wf hu hv hne (fun t ht => (hTT t ht).1), dedup_nodup _⟩
  | fill t hwt hd hl hnn =>
    refine ⟨hG, fun s hs => ?_, List.nodup_cons.2 ⟨hnn, hN⟩⟩
    rcases List.mem_cons.1 hs with e | hs'
    · subst e
      exact ⟨hwt, hd, hl⟩
    · exact hTT s hs'

theorem TReach.wf {P Q : TSt} {k : Nat} (h : TReach P Q k) (hwf : P.WF) : Q.WF := by
  induction h with
  | refl => exact hwf
  | step _ stp hrec => exact stp.wf hrec

/-- The seed-22 state with nothing filled. -/
def tbare (G : St) : TSt := ⟨G, []⟩

theorem tbare_wf {G : St} (hwf : G.WF) : (tbare G).WF :=
  ⟨hwf, fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩

theorem TStep.of_step {G H : St} (h : Step G H) : TStep (tbare G) (tbare H) := by
  cases h with
  | addTerm => exact TStep.addTerm (tbare G)
  | add a hxn hyn => exact TStep.add (tbare G) a hxn hyn
  | remove a ha => exact TStep.remove (tbare G) a ha
  | identify u v hu hv hne => exact TStep.identify (tbare G) u v hu hv hne

theorem TReach.of_reach {G H : St} {k : Nat} (h : Reach G H k) :
    TReach (tbare G) (tbare H) k := by
  induction h with
  | refl => exact TReach.refl _
  | step _ stp hrec => exact TReach.step hrec (TStep.of_step stp)

theorem TReach.forget {P Q : TSt} {k : Nat} (h : TReach P Q k) : ∃ j, Reach P.st Q.st j := by
  induction h with
  | refl => exact ⟨0, Reach.refl _⟩
  | step _ stp hrec =>
    obtain ⟨j, r⟩ := hrec
    cases stp with
    | addTerm => exact ⟨j + 1, Reach.step r (Step.addTerm _)⟩
    | add a hxn hyn => exact ⟨j + 1, Reach.step r (Step.add _ a hxn hyn)⟩
    | remove a ha => exact ⟨j + 1, Reach.step r (Step.remove _ a ha)⟩
    | identify u v hu hv hne => exact ⟨j + 1, Reach.step r (Step.identify _ u v hu hv hne)⟩
    | fill _ _ _ _ _ => exact ⟨j, r⟩

/-- A well-formed state with fewer than three terms has nothing filled. -/
theorem nothing_filled_of_lt_three {P : TSt} (hwf : P.WF) (hnn : P.st.n < 3) : P.T = [] := by
  cases e : P.T with
  | nil => rfl
  | cons t l =>
    have := hwf.2.1 t (by rw [e]; exact List.mem_cons_self)
    obtain ⟨⟨a, b, c⟩, ⟨d1, d2, d3⟩, _⟩ := this
    exfalso
    omega

/-! ## Seed 25: the cost of a result is the seed-23 cost plus the filled triples -/

/-- Sameness of seed-25 results with the terms named as given: seed-23 sameness of the assertions and the
same filled triples (as a list up to rearrangement). -/
def TSame (P Q : TSt) : Prop := Same3 P.st Q.st ∧ P.T.Perm Q.T

/-- The seed-22 cost of the assertions plus the number of filled triples. -/
def psi (P : TSt) : Nat := phi P.st + P.T.length

theorem TStep.psi_le {P Q : TSt} (h : TStep P Q) : psi Q ≤ psi P + 1 := by
  cases h with
  | addTerm =>
    have p := (Step.addTerm P.st).phi_le
    show phi P.st.addTerm + P.T.length ≤ phi P.st + P.T.length + 1
    omega
  | add a hxn hyn =>
    have p := (Step.add P.st a hxn hyn).phi_le
    show phi (P.st.add a) + P.T.length ≤ phi P.st + P.T.length + 1
    omega
  | remove a ha =>
    have p := (Step.remove P.st a ha).phi_le
    show phi (P.st.remove a) + P.T.length ≤ phi P.st + P.T.length + 1
    omega
  | identify u v hu hv hne =>
    have p := (Step.identify P.st u v hu hv hne).phi_le
    have q := length_carry_le P.st.n u v P.T
    show phi (P.st.identify u v) + (carry P.st.n u v P.T).length ≤ phi P.st + P.T.length + 1
    omega
  | fill t _ _ _ _ =>
    show phi P.st + (t :: P.T).length ≤ phi P.st + P.T.length + 1
    simp only [List.length_cons]
    omega

theorem TReach.psi_le {P Q : TSt} {k : Nat} (h : TReach P Q k) : psi Q ≤ psi P + k := by
  induction h with
  | refl => omega
  | step _ stp hrec =>
    have := stp.psi_le
    omega

/-- Filling the triples of a list one by one. -/
theorem reach_fill_all (G : St) :
    ∀ T : List Tri, (∀ t ∈ T, t.Within G.n ∧ t.Distinct ∧ t.Least) → T.Nodup →
      TReach ⟨G, []⟩ ⟨G, T⟩ T.length
  | [], _, _ => TReach.refl _
  | t :: T, h, hnn =>
    TReach.step
      (reach_fill_all G T (fun s hs => h s (List.mem_cons_of_mem _ hs)) (List.nodup_cons.1 hnn).2)
      (TStep.fill ⟨G, T⟩ t (h t List.mem_cons_self).1 (h t List.mem_cons_self).2.1
        (h t List.mem_cons_self).2.2 (List.nodup_cons.1 hnn).1)

/-- From the empty state, the plain assertions of a well-formed `P` and its filled triples are
reached in `phi P.st + P.T.length` changes: additions, then fillings. -/
theorem reach_build {P : TSt} (hwf : P.WF) :
    TReach (tbare empty) ⟨P.st.plainSt, P.T⟩ (phi P.st + P.T.length) :=
  TReach.trans (TReach.of_reach (reach_plainSt hwf.1).reach)
    (reach_fill_all P.st.plainSt P.T (fun t ht => hwf.2.1 t ht) hwf.2.2)

theorem build_same (P : TSt) : TSame ⟨P.st.plainSt, P.T⟩ P :=
  ⟨same3_of_same (same_plainSt P.st).symm, List.Perm.refl _⟩

/-- `c` is the fewest changes. Task: from the empty state, reach some state of the result of
`P` (`TSame`). Comparison class: every finite run of `TStep` changes. Cost: the number of
changes. -/
def TCost (P : TSt) (c : Nat) : Prop :=
  (∃ Q, TSame Q P ∧ TReach (tbare empty) Q c) ∧ ∀ Q k, TSame Q P → TReach (tbare empty) Q k → c ≤ k

/-- The cost of a result of filled triples: the seed-23 cost of its assertions plus its number of
filled triples, as an exact minimum. -/
theorem tcost_eq {P : TSt} (hwf : P.WF) {c : Nat} (hcc : Cost3 P.st c) :
    TCost P (c + P.T.length) := by
  obtain ⟨⟨H, hH, s, e⟩, lo⟩ := cost3_iff.1 hcc
  have hHn : H.n = P.st.n := s.1
  have hY : (⟨H, P.T⟩ : TSt).WF :=
    ⟨hH, fun t ht => by
      have := hwf.2.1 t ht
      rw [hHn]
      exact this, hwf.2.2⟩
  refine ⟨⟨⟨H.plainSt, P.T⟩, ⟨(same3_of_same (same_plainSt H).symm).trans s, List.Perm.refl _⟩,
    ?_⟩, ?_⟩
  · have := reach_build hY
    simp only [e] at this
    exact this
  · intro Z k sZ r
    have a := r.psi_le
    have b := lo Z.st (r.wf (tbare_wf empty_wf)).1 sZ.1
    have f := sZ.2.length_eq
    have z : psi (tbare empty) = 0 := rfl
    unfold psi at a z
    omega

/-- With nothing filled the cost is the seed-23 cost. -/
theorem tcost_bare {G : St} (hG : G.WF) {c : Nat} (hcc : Cost3 G c) : TCost (tbare G) c :=
  tcost_eq (tbare_wf hG) hcc

/-- Filling a triple raises the cost by exactly one. -/
theorem tfill_cost {P : TSt} (hwf : P.WF) {c : Nat} (hcc : Cost3 P.st c) {t : Tri}
    (hwt : t.Within P.st.n) (hd : t.Distinct) (hl : t.Least) (hnn : t ∉ P.T) :
    TCost P (c + P.T.length) ∧ TCost ⟨P.st, t :: P.T⟩ (c + P.T.length + 1) := by
  refine ⟨tcost_eq hwf hcc, ?_⟩
  have := tcost_eq ((TStep.fill P t hwt hd hl hnn).wf hwf) hcc
  exact this

/-- Three terms asserting nothing, the triple `a b c` filled. -/
def triFilled : TSt := ⟨⟨3, []⟩, [⟨0, 1, 2⟩]⟩

theorem triFilled_wf : triFilled.WF := by
  refine ⟨nothing_wf 3, fun t ht => ?_, by decide⟩
  have : t = ⟨0, 1, 2⟩ := by
    simpa only [triFilled, List.mem_cons, List.not_mem_nil, or_false] using ht
  subst this
  exact ⟨by decide, by decide, by decide⟩

/-- Parity fails with filled triples: identifying `a` and `b` in `a b c` with the triple filled is
one change, and takes the cost from 4 to 2, the triple being left without three different terms
and dropped. -/
theorem parity_fails :
    TStep triFilled ⟨⟨2, []⟩, []⟩ ∧ TCost triFilled 4 ∧ TCost ⟨⟨2, []⟩, []⟩ 2 := by
  have stp : TStep triFilled ⟨⟨2, []⟩, []⟩ :=
    TStep.identify triFilled 0 1 (by decide) (by decide) (by decide)
  have a := tcost_eq triFilled_wf (cost3_nothing 3)
  have b := tcost_bare (nothing_wf 2) (cost3_nothing 2)
  exact ⟨stp, a, b⟩

/-- Filling a triple already filled leaves no state: with the triple listed twice no state of the
result is reachable, so `tfill_cost` needs its hypothesis that the triple is not yet filled. -/
theorem tfill_needs_new_triple (c : Nat) :
    ¬ TCost ⟨⟨3, []⟩, [⟨0, 1, 2⟩, ⟨0, 1, 2⟩]⟩ c := by
  rintro ⟨⟨Z, s, r⟩, _⟩
  have hz := r.wf (tbare_wf empty_wf)
  have := s.2.nodup_iff.1 hz.2.2
  exact absurd this (by decide)

theorem not_tcost_of_bad_triple (t : Tri) (n c : Nat)
    (hbad : ¬ (t.Within n ∧ t.Distinct ∧ t.Least)) : ¬ TCost ⟨⟨n, []⟩, [t]⟩ c := by
  rintro ⟨⟨Z, s, r⟩, _⟩
  have hz := r.wf (tbare_wf empty_wf)
  have hm : t ∈ Z.T := s.2.mem_iff.2 (List.mem_singleton_self t)
  have hn : Z.st.n = n := s.1.1
  exact hbad (hn ▸ hz.2.1 t hm)

/-- Each clause of the triples half of `TSt.WF` is read by `tcost_eq`: with the assertions well
formed and the other two clauses true, a triple that is not distinct (`0 0 1`), not written from
its least term (`1 2 0`), or not within the terms (`0 1 5`) leaves no state of the result
reachable, so no cost exists. (The nodup clause is `tfill_needs_new_triple`.) -/
theorem triple_clauses_needed (c : Nat) :
    ((Tri.Within 3 ⟨0, 0, 1⟩ ∧ Tri.Least ⟨0, 0, 1⟩) ∧ ¬ TCost ⟨⟨3, []⟩, [⟨0, 0, 1⟩]⟩ c) ∧
    ((Tri.Within 3 ⟨1, 2, 0⟩ ∧ Tri.Distinct ⟨1, 2, 0⟩) ∧ ¬ TCost ⟨⟨3, []⟩, [⟨1, 2, 0⟩]⟩ c) ∧
    ((Tri.Distinct ⟨0, 1, 5⟩ ∧ Tri.Least ⟨0, 1, 5⟩) ∧ ¬ TCost ⟨⟨3, []⟩, [⟨0, 1, 5⟩]⟩ c) :=
  ⟨⟨by decide, not_tcost_of_bad_triple _ 3 c (by decide)⟩,
    ⟨by decide, not_tcost_of_bad_triple _ 3 c (by decide)⟩,
    ⟨by decide, not_tcost_of_bad_triple _ 3 c (by decide)⟩⟩

/-! ## Seed 25: reachability between results -/

/-- Some run of changes from `P` ends at a state of the result of `Q`. -/
def TReachR (P Q : TSt) : Prop := ∃ k Q', TReach P Q' k ∧ TSame Q' Q

theorem reach_clear_t (n : Nat) (T : List Tri) :
    ∀ A : List Atom, TReach ⟨⟨n, A⟩, T⟩ ⟨⟨n, []⟩, T⟩ A.length
  | [] => TReach.refl _
  | a :: t => by
    have stp : TStep ⟨⟨n, a :: t⟩, T⟩ ⟨⟨n, t⟩, T⟩ := by
      simpa only [St.remove, del_cons_self] using
        TStep.remove ⟨⟨n, a :: t⟩, T⟩ a List.mem_cons_self
    have := TReach.trans (TReach.single stp) (reach_clear_t n T t)
    rw [List.length_cons, Nat.add_comm]
    exact this

theorem reach_grow_t (n : Nat) (T : List Tri) :
    ∀ m, TReach ⟨⟨n, []⟩, T⟩ ⟨⟨n + m, []⟩, T⟩ m
  | 0 => TReach.refl _
  | m + 1 => TReach.step (reach_grow_t n T m) (TStep.addTerm ⟨⟨n + m, []⟩, T⟩)

theorem reach_atoms_t (n : Nat) (T : List Tri) :
    ∀ L : List Atom, (∀ a ∈ L, a.x < n ∧ a.y < n) →
      TReach ⟨⟨n, []⟩, T⟩ ⟨⟨n, L⟩, T⟩ L.length
  | [], _ => TReach.refl _
  | a :: L, h =>
    TReach.step (reach_atoms_t n T L (fun b hbb => h b (List.mem_cons_of_mem _ hbb)))
      (TStep.add ⟨⟨n, L⟩, T⟩ a (h a List.mem_cons_self).1 (h a List.mem_cons_self).2)

/-- Identifying the terms down to one, the filled triples carried. -/
theorem collapse_t : ∀ (m : Nat) (T : List Tri), ∃ T', TReach ⟨⟨m + 1, []⟩, T⟩ ⟨⟨1, []⟩, T'⟩ m
  | 0, T => ⟨T, TReach.refl _⟩
  | m + 1, T => by
    have stp : TStep ⟨⟨m + 2, []⟩, T⟩ ⟨⟨m + 1, []⟩, carry (m + 2) 0 (m + 1) T⟩ :=
      TStep.identify ⟨⟨m + 2, []⟩, T⟩ 0 (m + 1) (by show 0 < m + 2; omega)
        (by show m + 1 < m + 2; omega) (by omega)
    obtain ⟨T', r⟩ := collapse_t m (carry (m + 2) 0 (m + 1) T)
    have := TReach.trans (TReach.single stp) r
    rw [Nat.add_comm 1 m] at this
    exact ⟨T', this⟩

/-- Reachability between results of filled triples: a result reaches another exactly when the
other has a term or the first is empty. Filled triples can vanish by identification (reading
C-I1), so no filled-triple condition enters. -/
theorem triple_reach_iff {P Q : TSt} (hX : P.WF) (hY : Q.WF) :
    TReachR P Q ↔ 0 < Q.st.n ∨ P.st.n = 0 := by
  constructor
  · rintro ⟨k, Q', r, s⟩
    by_cases h0 : P.st.n = 0
    · exact Or.inr h0
    · obtain ⟨j, rG⟩ := r.forget
      exact Or.inl (s.1.1 ▸ rG.n_pos hX.1 (by omega))
  · intro h
    cases P with
    | mk G T =>
      by_cases h0 : G.n = 0
      · have hG : G = empty := eq_empty_of_wf hX.1 h0
        subst hG
        have hTT : T = [] := nothing_filled_of_lt_three hX (by show 0 < 3; omega)
        subst hTT
        exact ⟨_, _, reach_build hY, build_same Q⟩
      · have hnn : 0 < Q.st.n := by
          rcases h with h' | h'
          · exact h'
          · exact absurd h' h0
        obtain ⟨m, hm⟩ : ∃ m, G.n = m + 1 := ⟨G.n - 1, by omega⟩
        cases G with
        | mk n A =>
          have hm' : n = m + 1 := hm
          subst hm'
          have r1 := reach_clear_t (m + 1) T A
          obtain ⟨T', r2⟩ := collapse_t m T
          have r12 := TReach.trans r1 r2
          have hwf := r12.wf hX
          have hTT' : T' = [] := nothing_filled_of_lt_three hwf (by show 1 < 3; omega)
          subst hTT'
          have r3 := TReach.trans r12 (reach_grow_t 1 [] (Q.st.n - 1))
          have e : 1 + (Q.st.n - 1) = Q.st.n := by omega
          rw [e] at r3
          have r4 := reach_atoms_t Q.st.n [] (plain Q.st.A)
            (fun a ha => hY.1 a (mem_of_mem_plain ha))
          have r5 := reach_fill_all Q.st.plainSt Q.T (fun t ht => hY.2.1 t ht) hY.2.2
          exact ⟨_, _, TReach.trans (TReach.trans r3 r4) r5, build_same Q⟩

/-- The empty result is never returned to from a well-formed state with a term. -/
theorem empty_never_returned_t {P : TSt} (hX : P.WF) (g : 0 < P.st.n) :
    ¬ TReachR P (tbare empty) := by
  intro h
  rcases (triple_reach_iff hX (tbare_wf empty_wf)).1 h with e | e
  · exact absurd e (by decide)
  · omega

/-- The filled triple of `triFilled` can vanish: it reaches the same three terms with nothing
filled, where seed 24 has no such run (`oneFilled_not_reach`). -/
theorem triple_vanishes : TReachR triFilled (tbare ⟨3, []⟩) :=
  (triple_reach_iff triFilled_wf (tbare_wf (nothing_wf 3))).2 (Or.inl (by decide))

end WitnessedDifference.FilledMarkCost
