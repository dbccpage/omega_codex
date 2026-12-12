import Aleph.«1.1.0.0.124.ObstructionReadings»
import Aleph.«1.1.0.0.134.PairExcessCost»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ObstructionProtocolWitnesses.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Two obstruction protocols and their countermodels: refusal memory, cross-relation guard

In the module name, "witnesses" means countermodel states of the two step relations
specified below (decided fixtures). It does not mean performed witnessing.

Source: H3V7N5QF at revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`, files
* `meta/next_ten/05-refusal-memory/derivation/Derivation.lean` (`HasLoop`, `LoopFree`,
  `Change`, `ObstructedM1`, `perform`, `RefusalSt`, `StepRM`, `ReachRM`,
  `refusal_preserves_state`, `refusal_accumulates_record`, `givenA`, `rootA`,
  `perform_unobstructed_loopfree`, `rootA_one_step_no_loop`, `two_step_reaches_loop`,
  `two_step_reaches_add_loop`, `two_attempt_difference`);
* `meta/next_ten/02-relation-cross-guard/derivation/Derivation.lean` (`Step9`, `StepG`,
  `StepG.toStep9`, `ReachG`, `Reach9`, `ReachG.toReach9`, `isCrossGuarded`,
  `blocked_pair_cannot_add`, `s_witness`, `s_witness_blocks_s`, `DisjointSupport`,
  `empty_disjoint`, `addTerm_disjoint`, `addAssertion_disjoint`, `StepG_Add`, `ReachG_Add`,
  `reach_add_preserves_disjoint`, `Overlapping`, `overlapping_not_disjoint`,
  `overlapping_unreachable_by_additions`, `s_pre`, `s_pre_disjoint`, `s_post`,
  `s_post_overlapping`, `step_identify_valid`, `identification_bypasses_guard`).
Both source files are core-only. This module is a reconstruction on carriers Omega already
has. What follows the source closely, so that some short lines coincide with it: `Change`,
`RefusalSt`, the three constructors of `StepRM`, `ReachRM`, `rootA`, the guard as a
side-condition of the addition in `StepG`, `DisjointSupport` and `Overlapping`. The
carriers, the statements and the arguments are new or restated as listed under
"Differences from the source". Count by an independent review, taken before
`refusal_step_iff` and `idle_attempt` were added: 27 of 251 code lines (10.8 percent;
comments and blank lines left out) equal a line of the two source files, about half of
them generic tactic lines.

Layer: operational specification. Two protocols are specified (a refusal list whose
entries are performed when attempted again; a guard on additions that looks at the other
relation), and for each a countermodel shows what the protocol does not keep out. The
statements are about these two specified step relations only. This is not a performed
witnessing: no run of any process is recorded.

## Carriers and imports

* Refusal memory uses the carrier of `WitnessedDifference.ObstructionReadings`, which is
  imported: its `St`, the four changes, `LoopFree`, `HasXrx`, `givenA`, `oneLoop`,
  `Step17`, `Reach17`, `ReachAll`. The carriers match (listed terms, listed asserted pairs,
  two names). Used from it: `hasXrx_identify_iff` and `loopFree_iff_not_hasXrx` (in
  `perform_loopFree`), `given_fixture`, `identifyGivenA`, `no_xrx_unobstructed`,
  `perform_first_givenA`, `adding_xrx_obstructed`.
* The cross-relation guard does not fit that carrier (it needs two relations and counted
  assertions). It is not rebuilt standalone either: `WitnessedDifference.PairExcessCost`
  (DER-88) is imported, and its `St` (terms `0 … n − 1`, a list of atoms `⟨q, x, y⟩`),
  `Step`, `Reach`, `Atom.partner`, `empty`, `oneTerm` and `pairState` are used, with its
  lemmas `Atom.partner_ne`, `Atom.partner_eq_iff` and `mem_of_mem_del`. Its `Step` has the
  four kinds of change and the side-conditions of the source's unguarded `Step9` (two
  relations, counted assertions), on numbered terms; the guarded step `StepG` is defined
  here as a restriction of it and embedded into it (`StepG.toStep`, `ReachG.toReach`).
  Neither the cost statements of DER-88 nor its relation `Same` are used.

## Contents: refusal memory

`Change` is the written form of a change; `perform` performs it; `Obstructed` is M1 read on
the written form; `written` gives the written form of a `Step17` (`written_spec`).
`StepRM` is one attempt: a change that is not obstructed is performed and the list is
emptied; an obstructed change that is not on the list is refused, the state stays, and the
change goes on the list; a change that is on the list is performed, obstructed or not, and
the list is emptied.

* `perform_loopFree`: an unobstructed written change keeps a loop-free state loop-free.
* `StepRM.loop_only_by_override`, `one_attempt_no_loop`: from a loop-free state a loop is
  entered only by performing a remembered change; with an empty list, not in one attempt.
* `second_attempt_performs`: an obstructed change that is not on the list is performed by
  attempting it twice, with the route stated: the refused step that puts it on the list,
  then the performed step. `refusal_step_iff`: the refused step is there exactly when the
  change is obstructed and not on the list.
* `performed_within_double`: every state reached by `n` changes when obstructed changes are
  performed (`ReachAll`) is reached under refusal memory in at most `2 * n` attempts.
* `two_attempt_difference`, `two_attempt_add_loop`, `one_attempt_fixtures`,
  `attempts_exceed_changes`, `idle_attempt`.

An attempt that changes nothing exists (`idle_attempt`), so a sequence of attempts can be
made longer without changing its end. This is why `second_attempt_performs` states its two
steps and not only a number of attempts. It does not affect the lower bound `2 ≤ n` of
`two_attempt_difference`, and `performed_within_double` is an upper bound only.

Minimum (`two_attempt_difference`). Task: from `rootA` (`givenA` with an empty list), reach
a result whose state asserts some `x r x`. Comparison class: all finite sequences of
attempts under refusal memory (`ReachRM`), over every written change, with or without its
presence side-conditions. Cost measure: the number of attempts. Value: `2`. For
comparison, on the same task the refuse reading (`Reach17`) has no such sequence of any
length, and the perform reading (`ReachAll`) has one of length `1`.

## Contents: cross-relation guard

`StepG` is `PairExcessCost.Step` with one extra side-condition: `x q y` is added only if
`x q' y` is not asserted for the other relation `q'`. `StepGEdit` is `StepG` without
identification. `DisjointSupport`: no pair of terms is asserted in both relations.
`Overlapping`: some pair is.

* `StepG.toStep`, `ReachG.toReach`: guarded sequences are sequences of DER-88 of the same
  length. `guard_blocks_addition`: the converse fails.
* `StepG.disjoint_or_identify`, `ReachGEdit.disjoint`,
  `overlapping_unreachable_without_identification`: additions and removals keep
  `DisjointSupport`, so from `empty` no sequence without identification reaches an
  overlapping state.
* `identification_bypasses_guard`: one identification from `sPre` gives `0 r 0` and `0 s 0`
  together. `sPre_reached`, `overlap_reached_from_empty`: `sPre` is reached from `empty`
  by four guarded additions, so an overlapping state is reached from `empty` by five
  guarded changes.

No minimum is claimed for the guard: `5` is the length of one witness sequence.

## Admissions, by name

* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `M3_step_history_dynamics`: `ReachRM`, `ReachG`, `ReachGEdit` index results by a
  sequence of attempts or changes.
* `S4_retention_state_bit`: a result carries the list of the changes refused there.
* `M1_carrier_multiplicity`: inherited with the atom-list carrier of DER-88 (an atom may
  be listed more than once).
* `chosen carrier`: listed terms and pairs with names `a = 0`, `b = 1` for refusal memory;
  numbered terms and listed atoms for the guard.
* `chosen reading M1` (local cause) for `Obstructed`, as in the source.
* `chosen reading of the seed's "kept with that result"`: every performed change empties
  the refusal list; a refusal adds one entry. No other reading is examined.
* `chosen written form`: two attempts are the same attempt when their `Change` values are
  equal.
* `guard as a side-condition of the addition`, as in the source; `DisjointSupport` is a
  predicate of states, not a given.

## Differences from the source

* Refusal memory, carrier: the source's `perform` keeps repeated pairs after an
  identification; here `St.identify` of `ObstructionReadings` keeps one copy. `StepRM` is a
  `Prop` here (the source's is a `Type`; nothing below tells its constructors apart).
* Not restated: the source's `refusal_preserves_state` and `refusal_accumulates_record`
  read a constructor field back. They are the shape of the `refusal` constructor here and
  are not theorems.
* Restated, more general: `perform_loopFree` is for every loop-free state (the source's
  `perform_unobstructed_loopfree` is for `givenA`); `one_attempt_no_loop` is for every
  loop-free state with an empty list (the source's `rootA_one_step_no_loop` is for
  `rootA`); `second_attempt_performs` is for every obstructed change that is not on the
  list and states the two steps of the route (the source has the two instances
  `two_step_reaches_loop`, `two_step_reaches_add_loop`, each as a sequence of length two).
* Restated as a minimum: the source's `two_attempt_difference` says "not in one attempt,
  and in two". Here the lower bound is over sequences of every length, and the refuse and
  perform readings of `ObstructionReadings` are put beside it.
* Added: `StepRM.loop_only_by_override`, `refusal_step_iff`, `performed_within_double`,
  `written_spec`, `attempts_exceed_changes`, `idle_attempt`.
* Guard, carrier: the source's state is a term list with a multiplicity function and its
  own `Step9`; here the state and the unguarded step are those of DER-88, so identification
  renumbers terms (`glue`) instead of deleting a name. `s_pre` is `sPre`; `s_post` is
  DER-88's `pairState`.
* Dropped: the source's `blocked_pair_cannot_add` concludes `False` from a hypothesis and
  its negation and says nothing about `StepG`. `guard_blocks_addition` replaces it and
  `s_witness_blocks_s`: the addition is a `Step` and no `StepG` at all joins the two states.
* Restated, stronger class: the source keeps `DisjointSupport` along guarded additions
  from `empty` (`ReachG_Add`). Here the class also contains removals (`StepGEdit`) and the
  start is any state with disjoint support (`ReachGEdit.disjoint`). Guarded additions are a
  part of that class, so "additions alone never reach an overlapping state" is carried.
* The bypass is stated as one step from `sPre`. Added: the source leaves the reachability
  of `s_pre` from `empty` to prose; `sPre_reached` carries it, and
  `overlap_reached_from_empty` is stated on that basis only.

## Not carried

The source's enumeration counts for these two packages are computed checks, not Lean
statements. `performed_within_double` has no converse on listings: `StepRM` ranges over
written changes without presence side-conditions and `ReachAll` does not
(`attempts_exceed_changes`). Whether the two classes reach the same states up to repeats
in the listings is not examined. OPEN.

## Negative fixtures

* `one_attempt_fixtures`: the empty list and loop-freeness are both needed in
  `one_attempt_no_loop`.
* `attempts_exceed_changes`: `performed_within_double` cannot be turned around.
* `refusal_step_iff`: both hypotheses of `second_attempt_performs` are needed for its first
  step. `idle_attempt`: a number of attempts alone does not fix the route.
* `two_attempt_difference`: the perform reading reaches the loop in one change, so the
  refusal step is what costs the extra attempt.
* `guard_blocks_addition`: without the guard an addition takes a state with disjoint
  support to an overlapping one, so the guard is needed in `add_keeps_disjoint`.
* `identification_bypasses_guard`: identification cannot be added to `StepGEdit` in
  `ReachGEdit.disjoint`.
-/

namespace WitnessedDifference.ObstructionProtocolWitnesses

open WitnessedDifference.ObstructionReadings
  (LoopFree HasXrx Step17 Reach17 ReachAll givenA oneLoop)
open WitnessedDifference.PairExcessCost (Atom Step Reach pairState)

/-! ## Refusal memory -/

/-- The written form of a change. -/
inductive Change where
  | addTerm (t : Nat)
  | addAssertion (x y : Nat)
  | remove (p : Nat × Nat)
  | identify (u v : Nat)
  deriving DecidableEq, Repr

/-- Performing a written change. No presence side-condition is checked. -/
def perform (s : ObstructionReadings.St) : Change → ObstructionReadings.St
  | .addTerm t => s.addTerm t
  | .addAssertion x y => s.addAssertion x y
  | .remove p => s.remove p
  | .identify u v => s.identify u v

/-- M1 (the local cause) read on the written change: it adds `x r x`, or it identifies two
terms asserted one way or the other. -/
def Obstructed (s : ObstructionReadings.St) : Change → Prop
  | .addTerm _ => False
  | .addAssertion x y => x = y
  | .remove _ => False
  | .identify u v => (u, v) ∈ s.A ∨ (v, u) ∈ s.A

instance (s : ObstructionReadings.St) : (c : Change) → Decidable (Obstructed s c)
  | .addTerm _ => isFalse (fun h => h)
  | .addAssertion x y => inferInstanceAs (Decidable (x = y))
  | .remove _ => isFalse (fun h => h)
  | .identify u v => inferInstanceAs (Decidable ((u, v) ∈ s.A ∨ (v, u) ∈ s.A))

/-- The written form of a `Step17`. -/
def written {s s' : ObstructionReadings.St} : Step17 s s' → Change
  | .addTerm t _ => .addTerm t
  | .addAssertion x y _ _ _ => .addAssertion x y
  | .remove p _ => .remove p
  | .identify u v _ _ _ => .identify u v

/-- Every `Step17` is the performance of its written form, and `Obstructed` on the written
form is `ObstructedM1` on the step. So the attempts below contain every change of
`ObstructionReadings`. -/
theorem written_spec {s s' : ObstructionReadings.St} (st : Step17 s s') :
    perform s (written st) = s' ∧ (Obstructed s (written st) ↔ st.ObstructedM1) := by
  cases st <;> exact ⟨rfl, Iff.rfl⟩

/-- A written change that is not obstructed keeps a loop-free state loop-free, whether or
not its presence side-conditions hold. -/
theorem perform_loopFree {s : ObstructionReadings.St} (hs : LoopFree s) (c : Change)
    (hu : ¬ Obstructed s c) : LoopFree (perform s c) := by
  cases c with
  | addTerm t => exact hs
  | addAssertion x y =>
    intro w hw
    rcases List.mem_cons.1 hw with e | h
    · exact hu ((congrArg Prod.fst e).symm.trans (congrArg Prod.snd e))
    · exact hs w h
  | remove p => exact fun w hw => hs w (List.mem_filter.1 hw).1
  | identify u v =>
    exact (ObstructionReadings.loopFree_iff_not_hasXrx _).2
      fun hx => hu ((ObstructionReadings.hasXrx_identify_iff hs u v).1 hx)

/-- A result: a state together with the written changes refused there. -/
structure RefusalSt where
  st : ObstructionReadings.St
  refused : List Change

/-- One attempt under refusal memory. A change that is not obstructed is performed. An
obstructed change that is not on the list is refused: the state stays and the change goes
on the list. A change that is on the list is performed, obstructed or not. Every performed
change empties the list. -/
inductive StepRM (rs : RefusalSt) : RefusalSt → Prop
  | unobstructed (c : Change) (hnot : ¬ Obstructed rs.st c) : StepRM rs ⟨perform rs.st c, []⟩
  | refusal (c : Change) (hobs : Obstructed rs.st c) (hnew : c ∉ rs.refused) :
      StepRM rs ⟨rs.st, c :: rs.refused⟩
  | override (c : Change) (hin : c ∈ rs.refused) : StepRM rs ⟨perform rs.st c, []⟩

/-- `ReachRM rs rs' n`: `rs'` is reached from `rs` by `n` attempts. -/
inductive ReachRM (rs : RefusalSt) : RefusalSt → Nat → Prop
  | refl : ReachRM rs rs 0
  | step {rs2 rs3 : RefusalSt} {n : Nat} : ReachRM rs rs2 n → StepRM rs2 rs3 →
      ReachRM rs rs3 (n + 1)

/-- A sequence of no attempts ends where it starts. -/
theorem ReachRM.zero_eq {rs rs' : RefusalSt} (h : ReachRM rs rs' 0) : rs' = rs := by
  cases h
  rfl

/-- A sequence of one attempt is one attempt. -/
theorem ReachRM.one_step {rs rs' : RefusalSt} (h : ReachRM rs rs' 1) : StepRM rs rs' := by
  cases h with
  | step r st =>
    cases r
    exact st

/-- From a loop-free state, an attempt whose result asserts some `x r x` is the performance
of a change that is on the refusal list. -/
theorem StepRM.loop_only_by_override {rs rs' : RefusalSt} (h : StepRM rs rs')
    (hs : LoopFree rs.st) (hx : HasXrx rs'.st) :
    ∃ c, c ∈ rs.refused ∧ rs' = ⟨perform rs.st c, []⟩ := by
  cases h with
  | unobstructed c hnot =>
    exact absurd hx
      ((ObstructionReadings.loopFree_iff_not_hasXrx _).1 (perform_loopFree hs c hnot))
  | refusal c hobs hnew =>
    exact absurd hx ((ObstructionReadings.loopFree_iff_not_hasXrx _).1 hs)
  | override c hin => exact ⟨c, hin, rfl⟩

/-- With an empty refusal list, one attempt from a loop-free state reaches no state that
asserts some `x r x`. -/
theorem one_attempt_no_loop {s : ObstructionReadings.St} (hs : LoopFree s) {rs' : RefusalSt}
    (h : StepRM ⟨s, []⟩ rs') : ¬ HasXrx rs'.st := by
  intro hx
  obtain ⟨c, hc, _⟩ := h.loop_only_by_override hs hx
  exact absurd hc List.not_mem_nil

/-- The refused step from `⟨s, R⟩`, with the record extended by `c`, is there exactly when
`c` is obstructed at `s` and not yet on the list. -/
theorem refusal_step_iff (s : ObstructionReadings.St) (R : List Change) (c : Change) :
    StepRM ⟨s, R⟩ ⟨s, c :: R⟩ ↔ (Obstructed s c ∧ c ∉ R) := by
  constructor
  · intro h
    generalize hr : (⟨s, c :: R⟩ : RefusalSt) = rs' at h
    cases h with
    | unobstructed c' _ =>
      exact absurd (congrArg RefusalSt.refused hr) (List.cons_ne_nil c R)
    | refusal c' hobs hnew =>
      have e : c :: R = c' :: R := congrArg RefusalSt.refused hr
      have ec : c = c' := (List.cons.inj e).1
      rw [ec]
      exact ⟨hobs, hnew⟩
    | override c' _ =>
      exact absurd (congrArg RefusalSt.refused hr) (List.cons_ne_nil c R)
  · intro ⟨hobs, hnew⟩
    exact StepRM.refusal (rs := ⟨s, R⟩) c hobs hnew

/-- An obstructed change that is not on the list is performed by attempting it twice, and
the route is stated. First attempt: the refused step, in which the state stays and the
change goes on the list. Second attempt, from that result: the performed step, which
empties the list. Hence the performed state is reached by two attempts. Both hypotheses
are needed for the first step (`refusal_step_iff`). -/
theorem second_attempt_performs (s : ObstructionReadings.St) (R : List Change) (c : Change)
    (hobs : Obstructed s c) (hnew : c ∉ R) :
    StepRM ⟨s, R⟩ ⟨s, c :: R⟩ ∧ StepRM ⟨s, c :: R⟩ ⟨perform s c, []⟩ ∧
      ReachRM ⟨s, R⟩ ⟨perform s c, []⟩ 2 :=
  have h1 : StepRM ⟨s, R⟩ ⟨s, c :: R⟩ := StepRM.refusal (rs := ⟨s, R⟩) c hobs hnew
  have h2 : StepRM ⟨s, c :: R⟩ ⟨perform s c, []⟩ :=
    StepRM.override (rs := ⟨s, c :: R⟩) c List.mem_cons_self
  ⟨h1, h2, ReachRM.step (ReachRM.step ReachRM.refl h1) h2⟩

/-- Refusal memory delays and does not keep out: every state reached by `n` changes when
obstructed changes are performed is reached, with an empty list at both ends, in at most
`2 * n` attempts. -/
theorem performed_within_double {s t : ObstructionReadings.St} {n : Nat} (h : ReachAll s t n) :
    ∃ k, k ≤ 2 * n ∧ ReachRM ⟨s, []⟩ ⟨t, []⟩ k := by
  induction h with
  | refl => exact ⟨0, Nat.le_refl 0, ReachRM.refl⟩
  | @step t u n _ st ih =>
    obtain ⟨k, hk, hr⟩ := ih
    have hp : perform t (written st) = u := (written_spec st).1
    by_cases hobs : Obstructed t (written st)
    · refine ⟨k + 2, by omega, ?_⟩
      have h1 : StepRM ⟨t, []⟩ ⟨t, [written st]⟩ :=
        StepRM.refusal (rs := ⟨t, []⟩) (written st) hobs List.not_mem_nil
      have h2 : StepRM ⟨t, [written st]⟩ ⟨perform t (written st), []⟩ :=
        StepRM.override (rs := ⟨t, [written st]⟩) (written st) List.mem_cons_self
      rw [hp] at h2
      exact ReachRM.step (ReachRM.step hr h1) h2
    · refine ⟨k + 1, by omega, ?_⟩
      have h1 : StepRM ⟨t, []⟩ ⟨perform t (written st), []⟩ :=
        StepRM.unobstructed (rs := ⟨t, []⟩) (written st) hobs
      rw [hp] at h1
      exact ReachRM.step hr h1

/-- What is given, with nothing refused yet. -/
def rootA : RefusalSt := ⟨givenA, []⟩

/-- Three protocols on one task: from `givenA`, reach a state that asserts some `x r x`.
Refusing (`Reach17`): no sequence of any length. Performing (`ReachAll`): one change.
Refusal memory (`ReachRM` from `rootA`): at least two attempts over all sequences of
attempts, and two suffice (the identification of `a` and `b`, attempted twice). -/
theorem two_attempt_difference :
    (∀ t n, Reach17 givenA t n → ¬ HasXrx t) ∧ ReachAll givenA oneLoop 1 ∧
      (∀ rs' n, ReachRM rootA rs' n → HasXrx rs'.st → 2 ≤ n) ∧
      ReachRM rootA ⟨oneLoop, []⟩ 2 ∧ HasXrx oneLoop := by
  refine ⟨fun _ _ h => ObstructionReadings.no_xrx_unobstructed h,
    ObstructionReadings.perform_first_givenA.2.1, fun rs' n h hx => ?_, ?_, by decide⟩
  · match n, h with
    | 0, h =>
      have e := h.zero_eq
      subst e
      exact absurd hx (by decide)
    | 1, h => exact absurd hx (one_attempt_no_loop ObstructionReadings.given_fixture.1 h.one_step)
    | n + 2, _ => exact Nat.le_add_left 2 n
  · exact (second_attempt_performs givenA [] (written ObstructionReadings.identifyGivenA)
      (Or.inl (by decide)) List.not_mem_nil).2.2

/-- The other obstructed kind of change: adding `a r a`, attempted twice, is performed. -/
theorem two_attempt_add_loop :
    ReachRM rootA ⟨givenA.addAssertion 0 0, []⟩ 2 ∧ HasXrx (givenA.addAssertion 0 0) :=
  ⟨(second_attempt_performs givenA [] (Change.addAssertion 0 0) rfl List.not_mem_nil).2.2,
    ObstructionReadings.adding_xrx_obstructed givenA 0⟩

/-- Negative fixtures for `one_attempt_no_loop`. With the identification already on the
list, one attempt from `givenA` reaches `oneLoop`. From `oneLoop`, which is not loop-free,
one unobstructed attempt with an empty list ends in a state that asserts `0 r 0`. -/
theorem one_attempt_fixtures :
    StepRM ⟨givenA, [Change.identify 0 1]⟩ ⟨oneLoop, []⟩ ∧ HasXrx oneLoop ∧
      StepRM ⟨oneLoop, []⟩ ⟨oneLoop.addTerm 1, []⟩ ∧ HasXrx (oneLoop.addTerm 1) :=
  ⟨StepRM.override (rs := ⟨givenA, [Change.identify 0 1]⟩) (Change.identify 0 1)
      List.mem_cons_self,
    by decide, StepRM.unobstructed (rs := ⟨oneLoop, []⟩) (Change.addTerm 1) (fun h => h),
    by decide⟩

/-- The attempts are a larger class than the changes of `ObstructionReadings`, because a
written change is performed without its presence side-conditions. Adding the term `0` to
`givenA` again is one unobstructed attempt; its result lists `0` twice, and no `ReachAll`
sequence from `givenA` of any length reaches a state that lists a term twice. So
`performed_within_double` has no converse on listings. -/
theorem attempts_exceed_changes :
    StepRM rootA ⟨givenA.addTerm 0, []⟩ ∧ ∀ n, ¬ ReachAll givenA (givenA.addTerm 0) n :=
  ⟨StepRM.unobstructed (rs := rootA) (Change.addTerm 0) (fun h => h),
    fun _ h => absurd (h.nodup ObstructionReadings.given_fixture.2.2.1).1 (by decide)⟩

/-- An attempt that changes nothing exists: removing `b r a`, which `givenA` does not
assert, is not obstructed, is performed, and leaves the state and the empty list as they
are. So a sequence of attempts can be made longer without changing its end, and a statement
that gives only the number of attempts does not fix the route. -/
theorem idle_attempt : StepRM rootA rootA :=
  StepRM.unobstructed (rs := rootA) (Change.remove (1, 0)) (fun h => h)

/-! ## Cross-relation guard -/

/-- One guarded change: a change of DER-88 in which an assertion `x q y` is added only if
`x q' y` is not asserted for the other relation `q'`. -/
inductive StepG : PairExcessCost.St → PairExcessCost.St → Prop
  | addTerm (G : PairExcessCost.St) : StepG G G.addTerm
  | add (G : PairExcessCost.St) (a : Atom) (hx : a.x < G.n) (hy : a.y < G.n)
      (hg : a.partner ∉ G.A) : StepG G (G.add a)
  | remove (G : PairExcessCost.St) (a : Atom) (h : a ∈ G.A) : StepG G (G.remove a)
  | identify (G : PairExcessCost.St) (u v : Nat) (hu : u < G.n) (hv : v < G.n) (huv : u ≠ v) :
      StepG G (G.identify u v)

/-- `ReachG G H k`: `H` is reached from `G` by `k` guarded changes. -/
inductive ReachG : PairExcessCost.St → PairExcessCost.St → Nat → Prop
  | refl (G : PairExcessCost.St) : ReachG G G 0
  | step {G H K : PairExcessCost.St} {k : Nat} : ReachG G H k → StepG H K → ReachG G K (k + 1)

/-- A guarded change other than an identification: adding a term, a guarded addition of an
assertion, or a removal. -/
inductive StepGEdit : PairExcessCost.St → PairExcessCost.St → Prop
  | addTerm (G : PairExcessCost.St) : StepGEdit G G.addTerm
  | add (G : PairExcessCost.St) (a : Atom) (hx : a.x < G.n) (hy : a.y < G.n)
      (hg : a.partner ∉ G.A) : StepGEdit G (G.add a)
  | remove (G : PairExcessCost.St) (a : Atom) (h : a ∈ G.A) : StepGEdit G (G.remove a)

/-- `ReachGEdit G H k`: `H` is reached from `G` by `k` guarded changes none of which is an
identification. -/
inductive ReachGEdit : PairExcessCost.St → PairExcessCost.St → Nat → Prop
  | refl (G : PairExcessCost.St) : ReachGEdit G G 0
  | step {G H K : PairExcessCost.St} {k : Nat} : ReachGEdit G H k → StepGEdit H K →
      ReachGEdit G K (k + 1)

/-- Every guarded change is a change of DER-88. -/
theorem StepG.toStep {G H : PairExcessCost.St} (h : StepG G H) : Step G H := by
  cases h with
  | addTerm => exact Step.addTerm G
  | add a hx hy _ => exact Step.add G a hx hy
  | remove a h => exact Step.remove G a h
  | identify u v hu hv huv => exact Step.identify G u v hu hv huv

/-- Every guarded sequence is a sequence of DER-88 of the same length. -/
theorem ReachG.toReach {G H : PairExcessCost.St} {k : Nat} (h : ReachG G H k) : Reach G H k := by
  induction h with
  | refl => exact Reach.refl _
  | step _ st ih => exact Reach.step ih st.toStep

/-- A guarded change other than an identification is a guarded change. -/
theorem StepGEdit.toStepG {G H : PairExcessCost.St} (h : StepGEdit G H) : StepG G H := by
  cases h with
  | addTerm => exact StepG.addTerm G
  | add a hx hy hg => exact StepG.add G a hx hy hg
  | remove a h => exact StepG.remove G a h

/-- A guarded sequence without identification is a guarded sequence of the same length. -/
theorem ReachGEdit.toReachG {G H : PairExcessCost.St} {k : Nat} (h : ReachGEdit G H k) :
    ReachG G H k := by
  induction h with
  | refl => exact ReachG.refl _
  | step _ st ih => exact ReachG.step ih st.toStepG

/-- No pair of terms is asserted in both relations. -/
def DisjointSupport (G : PairExcessCost.St) : Prop := ∀ a ∈ G.A, a.partner ∉ G.A

/-- Some pair of terms is asserted in both relations. -/
def Overlapping (G : PairExcessCost.St) : Prop := ∃ a, a ∈ G.A ∧ a.partner ∈ G.A

/-- The two predicates are each other's negation, with no excluded middle. -/
theorem disjoint_iff_not_overlapping (G : PairExcessCost.St) :
    DisjointSupport G ↔ ¬ Overlapping G :=
  ⟨fun h ⟨a, ha, hp⟩ => h a ha hp, fun h a ha hp => h ⟨a, ha, hp⟩⟩

/-- A guarded addition keeps the supports disjoint. -/
theorem add_keeps_disjoint {G : PairExcessCost.St} {a : Atom} (hg : a.partner ∉ G.A)
    (hd : DisjointSupport G) : DisjointSupport (G.add a) := by
  intro b hb hp
  rcases List.mem_cons.1 hb with rfl | hb
  · rcases List.mem_cons.1 hp with e | hp
    · exact Atom.partner_ne _ e
    · exact hg hp
  · rcases List.mem_cons.1 hp with e | hp
    · exact hg (Atom.partner_eq_iff.1 e ▸ hb)
    · exact hd b hb hp

/-- A guarded change other than an identification keeps the supports disjoint. -/
theorem StepGEdit.disjoint {G H : PairExcessCost.St} (h : StepGEdit G H)
    (hd : DisjointSupport G) : DisjointSupport H := by
  cases h with
  | addTerm => exact hd
  | add a hx hy hg => exact add_keeps_disjoint hg hd
  | remove a h =>
    exact fun b hb hp =>
      hd b (PairExcessCost.mem_of_mem_del hb) (PairExcessCost.mem_of_mem_del hp)

/-- From a state with disjoint supports, a guarded change lands in a state with disjoint
supports unless it is an identification. -/
theorem StepG.disjoint_or_identify {G H : PairExcessCost.St} (h : StepG G H)
    (hd : DisjointSupport G) :
    DisjointSupport H ∨ ∃ u v, u < G.n ∧ v < G.n ∧ u ≠ v ∧ H = G.identify u v := by
  cases h with
  | addTerm => exact Or.inl hd
  | add a hx hy hg => exact Or.inl (add_keeps_disjoint hg hd)
  | remove a h => exact Or.inl ((StepGEdit.remove G a h).disjoint hd)
  | identify u v hu hv huv => exact Or.inr ⟨u, v, hu, hv, huv, rfl⟩

/-- Guarded sequences without identification keep the supports disjoint. -/
theorem ReachGEdit.disjoint {G H : PairExcessCost.St} {k : Nat} (h : ReachGEdit G H k)
    (hd : DisjointSupport G) : DisjointSupport H := by
  induction h with
  | refl => exact hd
  | step _ st ih => exact st.disjoint ih

/-- From `empty`, guarded additions and removals never reach an overlapping state. In
particular guarded additions alone never do. -/
theorem overlapping_unreachable_without_identification {H : PairExcessCost.St} {k : Nat}
    (h : ReachGEdit PairExcessCost.empty H k) : ¬ Overlapping H :=
  (disjoint_iff_not_overlapping H).1 (h.disjoint fun _ ha => absurd ha List.not_mem_nil)

/-- The one-term state asserting `0 r 0`. -/
def rLoop : PairExcessCost.St := PairExcessCost.oneTerm.add ⟨.r, 0, 0⟩

/-- The guard takes something away. Adding `0 s 0` to `rLoop` is a change of DER-88 from a
state with disjoint supports to the overlapping `pairState` (so the guard is needed in
`add_keeps_disjoint`), and no guarded change at all leads from `rLoop` to `pairState`. -/
theorem guard_blocks_addition :
    DisjointSupport rLoop ∧ Step rLoop pairState ∧ Overlapping pairState ∧
      ¬ StepG rLoop pairState := by
  have hd : DisjointSupport rLoop := by
    show ∀ a ∈ rLoop.A, a.partner ∉ rLoop.A
    decide
  have ho : Overlapping pairState := ⟨⟨.s, 0, 0⟩, by decide, by decide⟩
  refine ⟨hd, Step.add rLoop ⟨.s, 0, 0⟩ (by decide) (by decide), ho, fun h => ?_⟩
  rcases h.disjoint_or_identify hd with hd' | ⟨u, v, hu, hv, huv, _⟩
  · exact (disjoint_iff_not_overlapping _).1 hd' ho
  · have hu' : u < 1 := hu
    have hv' : v < 1 := hv
    omega

/-- Two terms, `0 s 0` and `1 r 1`: no pair is asserted in both relations. -/
def sPre : PairExcessCost.St := ⟨2, [⟨.s, 0, 0⟩, ⟨.r, 1, 1⟩]⟩

/-- `sPre` is reached from `empty` by four guarded additions: two terms, `1 r 1`, `0 s 0`. -/
theorem sPre_reached : ReachGEdit PairExcessCost.empty sPre 4 :=
  ReachGEdit.step
    (ReachGEdit.step
      (ReachGEdit.step (ReachGEdit.step (ReachGEdit.refl _) (StepGEdit.addTerm _))
        (StepGEdit.addTerm _))
      (StepGEdit.add ⟨2, []⟩ ⟨.r, 1, 1⟩ (by decide) (by decide) (by decide)))
    (StepGEdit.add ⟨2, [⟨.r, 1, 1⟩]⟩ ⟨.s, 0, 0⟩ (by decide) (by decide) (by decide))

/-- The bypass, one step from `sPre`: `sPre` has disjoint supports, identifying its two
terms is a guarded change, and the result, which is DER-88's `pairState`, asserts `0 r 0`
and `0 s 0` together. -/
theorem identification_bypasses_guard :
    DisjointSupport sPre ∧ StepG sPre (sPre.identify 0 1) ∧ sPre.identify 0 1 = pairState ∧
      Overlapping (sPre.identify 0 1) :=
  ⟨sPre_reached.disjoint fun _ ha => absurd ha List.not_mem_nil,
    StepG.identify sPre 0 1 (by decide) (by decide) (by decide), rfl,
    ⟨⟨.s, 0, 0⟩, by decide, by decide⟩⟩

/-- From `empty`: the overlapping `pairState` is reached by five guarded changes (the four
additions to `sPre` and one identification), and by no guarded sequence without
identification, of any length. -/
theorem overlap_reached_from_empty :
    ReachG PairExcessCost.empty pairState 5 ∧
      ∀ k, ¬ ReachGEdit PairExcessCost.empty pairState k :=
  ⟨ReachG.step sPre_reached.toReachG identification_bypasses_guard.2.1,
    fun _ h => overlapping_unreachable_without_identification h
      identification_bypasses_guard.2.2.2⟩

end WitnessedDifference.ObstructionProtocolWitnesses
