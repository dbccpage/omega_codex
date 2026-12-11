import Aleph.«1.1.0.0.153.RungIso»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/StakeDemandInertia.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Stake demands over well-formed contexts: label locality, inertia of three event kinds

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, research package
`research/second_nofirst/lean/SecondNoFirst/`, files `NoFirst.lean`
(`demand_needs_label`, `demand_depends_only_on_the_label`, `collapsed_of_not_separable`,
`demand_iff_apart_of_no_insts`, `apart_demand_of_no_forms`), `Inert.lean`
(`impose_preserves_demands`, `admitForm_preserves_demands`, `three_kinds_are_demand_inert`)
and `Run.lean` (`demands_replay_inert`, `no_demand_is_first_under_an_inert_run`).

The source restates a sealed kernel. This module is a Lean 4.33 core-only reconstruction on
Omega's own carrier and reuses what `WitnessedDifference.RungIso` already declares: `wf`,
`wfCtx`, `separable`, `collapsed`, `collapsed_iff_not_separable`, `Demand`, `HasDemand`,
`demand_label_ne_free`, `stateAt`, `DemandAt`, `step_cases`, `wf_step`, `replay_append`,
and from WdpBatch10 `Stake` (a declared two-sided stake `Nat -> Nat -> StakeLabel`),
`IsFirstDemandIndex`, `successor_first_demand_not_inert`, `demandAtPairBool`,
`unarySeparatedBool_false_of_no_insts`.

Layer: formal distinction. The module says which events change which readings of a
regime; it excludes no class of constructions, specifies no procedure and records no
performed run.

## Content

1. Label locality. `demand_depends_only_on_label`: two stakes that agree at one pair agree
   on whether that pair is a demand. `label_locality_instance` is a positive instance and
   shows that agreement at one pair does not give agreement elsewhere.
   `demand_needs_label` of the source is `RungIso.demand_label_ne_free` (cited, not
   restated).
2. Same core. `separable_of_sameCore`, `demand_of_sameCore`: regimes with equal data count,
   forms, instances and rules have the same demands, whatever their requirements.
3. One step. `separable_addForm`: on a well-formed regime, appending a form changes no
   separability (the new form has no instance and no rule, so no context on it separates).
   `demand_inert_step` for `InertEvent` (supply, impose, admitForm): every demand of every
   stake is kept and no demand is added. `admitForm_needs_wf` is a decided fixture where the
   well-formedness hypothesis fails and a demand disappears. `admitDatum_not_inert`,
   `admitRuleAll_not_inert`, `admitInst_not_inert` are finite witnesses (well-formed regime,
   one accepted event, a stake and a pair): the first two create a demand, the third
   removes one.
4. Replay. `demands_replay_inert`: a history of inert events from a well-formed base
   reaches only regimes with exactly the base's demands. `demandAt_inert_run` reads this at
   every prefix; `first_demand_index_zero` states that along such a run the only possible
   first-demand index is `0`, and `no_first_demand_under_inert_run` that no successor index
   is one (via `successor_first_demand_not_inert`). `datum_run_first_demand_two` is a
   fixture: the non-inert history of two `admitDatum` events from genesis has first-demand
   index `2`. `inert_run_instance` is a concrete instance of the replay theorem.
5. No instances, no forms. `demand_iff_apart_of_no_insts`, `apart_demand_of_no_forms`;
   `demandAtPairBool_iff_demand_of_no_insts` ties the Boolean unary reading of WdpBatch10
   to the context reading at such regimes. `no_insts_instance` and `needs_no_insts_fixture`
   give the positive instance and the fixture where a regime with an instance has an
   apart-labelled held pair that is no demand.

## Admissions, by name

* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `M2_indexed_context_family`: contexts `RungCtx` over a regime, `wfCtx` selecting the
  ones read.
* `M3_step_history_dynamics`: `stepRung` and `replayRung` over event histories (sections
  3 and 4 only).
* Chosen carrier: `RungRegime`, data and forms indexed by `Nat`, components as `List`.
* Chosen readout: `derivableRung` at a plugged well-formed context.
* Declared stake: `WdpBatch10.Stake`, supplied, not an event. Its diagonal is not read: a
  demand sits at `i < j`.
* `InertEvent`: the chosen predicate naming the three event kinds supply, impose,
  admitForm; a history is inert when each event satisfies it.
* Hypotheses `wf` of the base (needed, see `admitForm_needs_wf`).

## Differences from the source

* Carrier and demand are Omega's (`RungRegime`, `RungIso.Demand`), not the sealed
  kernel's; `Demand` has no separate "labelled" conjunct (a free label is honoured by
  every pair; `demand_label_ne_free` gives it back).
* `impose` inertness is stated through `separable_of_sameCore`, which needs no `wf`; the
  source states it by `Iff.rfl` on its own kernel. Here it is stated for the accepted
  `stepRung` event.
* The inert-run theorem is stated for accepted histories (`replayRung h b = some r`); an
  inert event may be refused (`impose` out of range, `admitForm 0`), then there is no
  reached regime. `demandAt_inert_run` keeps track of that.
* `collapsed_of_not_separable` is `RungIso.collapsed_iff_not_separable` (right-to-left),
  cited, not restated. The converse is `collapsed_iff_not_separable` left-to-right, also
  there. Nothing is added.
* `demand_iff_apart_of_no_insts` is stated with `insts = []` only; rules may be present
  (a rule makes every context's reading independent of the datum, so collapse still
  holds).
* The source's `no_demand_is_first_under_an_inert_run` is stated in its own form as
  `no_demand_is_first_under_an_inert_run` (a quiet well-formed base reaches no demand);
  `no_first_demand_under_inert_run` and `first_demand_index_zero` are related statements
  about `IsFirstDemandIndex`, not a sharpening of it. `run_needs_wf_fixture` is the
  run-level fixture for `wf` of the base.

## Not carried, OPEN, OWED

* No claim that supply, impose, admitForm are the only inert kinds: `admitDatum`,
  `admitRuleAll`, `admitInst` are shown not inert by one witness each, not for every
  stake or every regime. Whether `admitDatum` or `admitRuleAll` can ever be inert at
  a given regime is not stated.
* Demands under a stake that reads indices beyond the data count are not constrained.
* No statement about class-matched histories or isomorphism (see `RungIso`).

## Negative fixtures

`admitForm_needs_wf` (well-formedness of the base), `admitDatum_not_inert`,
`admitRuleAll_not_inert`, `admitInst_not_inert` (inertness needs the three kinds),
`run_needs_wf_fixture` (wf of the base in the index theorems),
`datum_run_first_demand_two` (the inert-run hypothesis of `no_first_demand_under_inert_run`),
`needs_no_insts_fixture` (the instance-free hypothesis of `demand_iff_apart_of_no_insts` and
the form-free hypothesis of `apart_demand_of_no_forms`), `label_locality_instance`
(locality is per pair).

## Minima and bounds

No minimum or lower bound is stated. `first_demand_index_zero` is an equality for a
relational first-demand index (`IsFirstDemandIndex`: bound `k ≤ n`, demand at `k`, none
earlier) along an inert accepted run; no cost is compared.
-/

namespace WitnessedDifference.StakeDemandInertia

open WitnessedDifference.WdpBatch9
open WitnessedDifference.WdpBatch10
open WitnessedDifference.RungIso

/-! ## 5. Regimes without instances and without forms -/

/-- With no instance, a context's reading is independent of the datum. -/
theorem collapsed_of_no_insts {r : RungRegime} (hi : r.insts = []) (d d' : Nat) :
    collapsed r d d' := by
  intro c _
  have key : ∀ x, derivableRung r (plugCtx c x) ↔ c.form ∈ r.rules := by
    intro x
    constructor
    · intro hx
      cases hx with
      | inl hm => rw [hi] at hm; cases hm
      | inr hm => exact hm
    · intro hx
      exact Or.inr hx
  exact (key d).trans (key d').symm

/-- At a regime with no instances, a held pair `i < j < data` is a demand exactly when the
stake labels it apart. -/
theorem demand_iff_apart_of_no_insts {S : Stake} {r : RungRegime} (hi : r.insts = [])
    {i j : Nat} (hij : i < j) (hj : j < r.data) : Demand S r i j ↔ S i j = .apart := by
  constructor
  · rintro ⟨_, _, hno⟩
    cases hl : S i j with
    | apart => rfl
    | same =>
      rw [hl] at hno
      exact absurd (collapsed_of_no_insts hi i j) hno
    | free =>
      rw [hl] at hno
      exact absurd trivial hno
  · intro hl
    refine ⟨hij, hj, ?_⟩
    rw [hl]
    exact (collapsed_iff_not_separable r i j).mp (collapsed_of_no_insts hi i j)

/-- At a regime with no forms, every apart-labelled held pair is a demand: no well-formed
context exists to separate it. -/
theorem apart_demand_of_no_forms {S : Stake} {r : RungRegime} (hf : r.forms = [])
    {i j : Nat} (hij : i < j) (hj : j < r.data) (hl : S i j = .apart) : Demand S r i j := by
  refine ⟨hij, hj, ?_⟩
  rw [hl]
  rintro ⟨c, hc, _⟩
  have h := hc.1
  rw [hf] at h
  exact Nat.not_lt_zero _ h

/-- At a regime with no instances, WdpBatch10's Boolean demand at a held pair `i < j` is the
context-reading demand. -/
theorem demandAtPairBool_iff_demand_of_no_insts {S : Stake} {r : RungRegime}
    (hi : r.insts = []) {i j : Nat} (hij : i < j) (hj : j < r.data) :
    demandAtPairBool S r i j = true ↔ Demand S r i j := by
  rw [demand_iff_apart_of_no_insts hi hij hj]
  have hu := unarySeparatedBool_false_of_no_insts r hi i j
  have hc : decide (i < r.data ∧ j < r.data ∧ i ≠ j) = true :=
    decide_eq_true ⟨Nat.lt_trans hij hj, hj, Nat.ne_of_lt hij⟩
  unfold demandAtPairBool honoursLabelBool
  rw [hc, hu]
  cases hl : S i j <;> simp

/-- Instance: `baseR2L` has no instances and no forms; its held pair `(0, 1)` is a demand
of `allApartStake` and, by the Boolean reading, of the Boolean demand test as well. -/
theorem no_insts_instance :
    Demand allApartStake baseR2L 0 1 ∧ demandAtPairBool allApartStake baseR2L 0 1 = true := by
  have hd : Demand allApartStake baseR2L 0 1 :=
    (demand_iff_apart_of_no_insts rfl (by decide) (by decide)).mpr (by decide)
  exact ⟨hd, (demandAtPairBool_iff_demand_of_no_insts rfl (by decide) (by decide)).mpr hd⟩

/-- `twoPoint` has a form and an instance; the apart-labelled held pair `(0, 1)` is separated,
so it is no demand. Neither the instance-free nor the form-free hypothesis can be dropped. -/
theorem needs_no_insts_fixture :
    twoPoint.insts ≠ [] ∧ twoPoint.forms ≠ [] ∧ allApartStake 0 1 = .apart ∧
    ¬ Demand allApartStake twoPoint 0 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨_, _, hno⟩
  refine hno ⟨⟨0, [none]⟩, ⟨by decide, by decide, by decide, ?_⟩, ?_⟩
  · intro s hs
    cases hs with
    | head => trivial
    | tail _ hm => cases hm
  · intro e
    have h1 : derivableRung twoPoint (plugCtx ⟨0, [none]⟩ 0) := by decide
    exact absurd (e.mp h1) (by decide)

/-! ## 1. Label locality -/

/-- A demand at a pair depends on the stake only through that pair's label. -/
theorem demand_depends_only_on_label {S S' : Stake} {r : RungRegime} {i j : Nat}
    (h : S i j = S' i j) : Demand S r i j ↔ Demand S' r i j := by
  unfold Demand
  rw [h]

/-- Two stakes agreeing at `(0, 1)` agree there (both give a demand on `baseR2F`), and
differ at `(1, 2)`: locality is per pair, not per regime. -/
theorem label_locality_instance :
    let S' : Stake := fun a b => if a = 0 ∧ b = 1 then .apart else .free
    allApartStake 0 1 = S' 0 1 ∧
    (Demand allApartStake baseR2F 0 1 ∧ Demand S' baseR2F 0 1) ∧
    (Demand allApartStake baseR2F 1 2 ∧ ¬ Demand S' baseR2F 1 2) := by
  intro S'
  have hnf : baseR2F.forms = [] := rfl
  refine ⟨by decide, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact apart_demand_of_no_forms hnf (by decide) (by decide) (by decide)
  · exact apart_demand_of_no_forms hnf (by decide) (by decide) (by decide)
  · exact apart_demand_of_no_forms hnf (by decide) (by decide) (by decide)
  · intro hd
    exact demand_label_ne_free hd (by decide)

/-! ## 2. Regimes with the same core have the same demands -/

/-- Equal data count, forms, instances and rules (requirements are not read). -/
def SameCore (r s : RungRegime) : Prop :=
  r.data = s.data ∧ r.forms = s.forms ∧ r.insts = s.insts ∧ r.rules = s.rules

/-- Separability reads only data count, forms, instances and rules. -/
theorem separable_of_sameCore {r s : RungRegime} (h : SameCore r s) (d d' : Nat) :
    separable r d d' ↔ separable s d d' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hw : ∀ c, wfCtx r c ↔ wfCtx s c := by
    intro c
    unfold wfCtx
    rw [h1, h2]
  have hd : ∀ i, derivableRung r i ↔ derivableRung s i := by
    intro i
    unfold derivableRung
    rw [h3, h4]
  constructor
  · rintro ⟨c, hc, hne⟩
    exact ⟨c, (hw c).mp hc, fun e => hne (((hd _).trans e).trans (hd _).symm)⟩
  · rintro ⟨c, hc, hne⟩
    exact ⟨c, (hw c).mpr hc, fun e => hne (((hd _).symm.trans e).trans (hd _))⟩

/-- Regimes with the same core have the same demands, under every stake. -/
theorem demand_of_sameCore {r s : RungRegime} (h : SameCore r s) (S : Stake) (i j : Nat) :
    Demand S r i j ↔ Demand S s i j := by
  have hs := separable_of_sameCore h i j
  have hc : collapsed r i j ↔ collapsed s i j := by
    rw [collapsed_iff_not_separable, collapsed_iff_not_separable, hs]
  have hh : honour r (S i j) i j ↔ honour s (S i j) i j := by
    cases S i j with
    | apart => exact hs
    | same => exact hc
    | free => exact Iff.rfl
  unfold Demand
  rw [h.1]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, fun x => c (hh.mpr x)⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, fun x => c (hh.mp x)⟩⟩

/-! ## 3. One step: three kinds are inert, three are not -/

/-- A context on a form past the admitted ones reads no instance as derivable in a
well-formed regime. -/
theorem not_derivable_of_new_form {r : RungRegime} (hw : wf r) {f : Nat} (args : List Nat)
    (hf : r.forms.length ≤ f) : ¬ derivableRung r (f, args) := by
  intro h
  cases h with
  | inl hm => exact Nat.not_lt_of_ge hf (hw.1 (f, args) hm).1
  | inr hm => exact Nat.not_lt_of_ge hf (hw.2.1 f hm)

/-- Appending a form to a well-formed regime changes no separability. -/
theorem separable_addForm {r : RungRegime} (hw : wf r) (a d d' : Nat) :
    separable { r with forms := r.forms ++ [a] } d d' ↔ separable r d d' := by
  constructor
  · rintro ⟨c, hc, hne⟩
    cases Nat.lt_or_ge c.form r.forms.length with
    | inl hlt =>
      refine ⟨c, ⟨hlt, ?_, hc.2.2.1, hc.2.2.2⟩, hne⟩
      have h2 := hc.2.1
      rw [getD_append_lt r.forms a hlt] at h2
      exact h2
    | inr hge =>
      exact absurd ⟨fun x => absurd x (not_derivable_of_new_form hw _ hge),
        fun x => absurd x (not_derivable_of_new_form hw _ hge)⟩ hne
  · rintro ⟨c, hc, hne⟩
    refine ⟨c, ⟨?_, ?_, hc.2.2.1, hc.2.2.2⟩, hne⟩
    · show c.form < (r.forms ++ [a]).length
      rw [List.length_append]
      exact Nat.lt_of_lt_of_le hc.1 (Nat.le_add_right _ _)
    · show c.slots.length = (r.forms ++ [a]).getD c.form 0
      rw [getD_append_lt r.forms a hc.1]
      exact hc.2.1

/-- The event kinds that leave every demand alone: supply, impose, admitForm. -/
def InertEvent : RungEvent → Prop
  | .supply _ => True
  | .impose _ _ => True
  | .admitForm _ => True
  | _ => False

/-- An accepted inert event from a well-formed regime changes no demand of any stake. -/
theorem demand_inert_step {r r' : RungRegime} {e : RungEvent} (hw : wf r) (he : InertEvent e)
    (h : stepRung r e = some r') (S : Stake) (i j : Nat) :
    Demand S r' i j ↔ Demand S r i j := by
  rcases step_cases h with ⟨_, rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨a, rfl, _, rfl⟩ |
    ⟨_, _, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, _, rfl, _, rfl⟩
  · exact Iff.rfl
  · exact False.elim he
  · have hs := separable_addForm hw a i j
    have hc : collapsed { r with forms := r.forms ++ [a] } i j ↔ collapsed r i j := by
      rw [collapsed_iff_not_separable, collapsed_iff_not_separable, hs]
    have hh : honour { r with forms := r.forms ++ [a] } (S i j) i j ↔ honour r (S i j) i j := by
      cases S i j with
      | apart => exact hs
      | same => exact hc
      | free => exact Iff.rfl
    unfold Demand
    exact ⟨fun ⟨x, y, z⟩ => ⟨x, y, fun w => z (hh.mpr w)⟩,
      fun ⟨x, y, z⟩ => ⟨x, y, fun w => z (hh.mp w)⟩⟩
  · exact False.elim he
  · exact False.elim he
  · exact (demand_of_sameCore ⟨rfl, rfl, rfl, rfl⟩ S i j)

/-- Without well-formedness the form step is not inert: a stray instance on form `0`
(`RungIso.strayInstance`) becomes readable once form `0` is admitted, and the apart-labelled
pair `(0, 1)` stops being a demand. -/
theorem admitForm_needs_wf :
    ¬ wf strayInstance ∧
    stepRung strayInstance (.admitForm 1) = some ⟨2, [1], [(0, [0])], [], []⟩ ∧
    Demand allApartStake strayInstance 0 1 ∧
    ¬ Demand allApartStake ⟨2, [1], [(0, [0])], [], []⟩ 0 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_⟩
    rintro ⟨c, hc, _⟩
    exact Nat.not_lt_zero _ hc.1
  · rintro ⟨_, _, hno⟩
    refine hno ⟨⟨0, [none]⟩, ⟨by decide, by decide, by decide, ?_⟩, ?_⟩
    · intro s hs
      cases hs with
      | head => trivial
      | tail _ hm => cases hm
    · intro e
      have h1 : derivableRung ⟨2, [1], [(0, [0])], [], []⟩ (plugCtx ⟨0, [none]⟩ 0) := by decide
      exact absurd (e.mp h1) (by decide)

/-- Datum admission is not inert: from one datum the regime `⟨1, [], [], [], []⟩`, an
accepted `admitDatum` creates the demand of `allApartStake` at `(0, 1)`. -/
theorem admitDatum_not_inert :
    wf ⟨1, [], [], [], []⟩ ∧
    stepRung ⟨1, [], [], [], []⟩ .admitDatum = some ⟨2, [], [], [], []⟩ ∧
    ¬ Demand allApartStake ⟨1, [], [], [], []⟩ 0 1 ∧
    Demand allApartStake ⟨2, [], [], [], []⟩ 0 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rintro ⟨_, hj, _⟩
    exact Nat.lt_irrefl _ hj
  · exact apart_demand_of_no_forms rfl (by decide) (by decide) (by decide)

/-- Rule admission is not inert: on two data and one unary form with one instance, the
pair `(0, 1)` is separated and carries no demand of `allApartStake`; after
`admitRuleAll 0` it is collapsed and does. -/
theorem admitRuleAll_not_inert :
    wf ⟨2, [1], [(0, [0])], [], []⟩ ∧
    stepRung ⟨2, [1], [(0, [0])], [], []⟩ (.admitRuleAll 0) =
      some ⟨2, [1], [(0, [0])], [0], []⟩ ∧
    ¬ Demand allApartStake ⟨2, [1], [(0, [0])], [], []⟩ 0 1 ∧
    Demand allApartStake ⟨2, [1], [(0, [0])], [0], []⟩ 0 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rintro ⟨_, _, hno⟩
    refine hno ⟨⟨0, [none]⟩, ⟨by decide, by decide, by decide, ?_⟩, ?_⟩
    · intro s hs
      cases hs with
      | head => trivial
      | tail _ hm => cases hm
    · intro e
      have h1 : derivableRung ⟨2, [1], [(0, [0])], [], []⟩ (plugCtx ⟨0, [none]⟩ 0) := by decide
      exact absurd (e.mp h1) (by decide)
  · refine ⟨by decide, by decide, ?_⟩
    rintro ⟨c, hc, hne⟩
    have hf : c.form = 0 := by
      have h := hc.1
      have h' : c.form < 1 := h
      omega
    exact hne ⟨fun _ => Or.inr (by rw [show (plugCtx c 1).1 = c.form from rfl, hf]; decide),
      fun _ => Or.inr (by rw [show (plugCtx c 0).1 = c.form from rfl, hf]; decide)⟩

/-- Instance admission is not inert: on two data and one unary form with nothing admitted,
`(0, 1)` is a demand of `allApartStake`; after `admitInst 0 [0]` it is separated and no
longer one. -/
theorem admitInst_not_inert :
    wf ⟨2, [1], [], [], []⟩ ∧
    stepRung ⟨2, [1], [], [], []⟩ (.admitInst 0 [0]) = some ⟨2, [1], [(0, [0])], [], []⟩ ∧
    Demand allApartStake ⟨2, [1], [], [], []⟩ 0 1 ∧
    ¬ Demand allApartStake ⟨2, [1], [(0, [0])], [], []⟩ 0 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact (demand_iff_apart_of_no_insts rfl (by decide) (by decide)).mpr (by decide)
  · rintro ⟨_, _, hno⟩
    refine hno ⟨⟨0, [none]⟩, ⟨by decide, by decide, by decide, ?_⟩, ?_⟩
    · intro s hs
      cases hs with
      | head => trivial
      | tail _ hm => cases hm
    · intro e
      have h1 : derivableRung ⟨2, [1], [(0, [0])], [], []⟩ (plugCtx ⟨0, [none]⟩ 0) := by decide
      exact absurd (e.mp h1) (by decide)

/-! ## 4. Replay of inert histories -/

/-- Every regime an inert history reaches from a well-formed base has exactly the base's
demands, under every stake. -/
theorem demands_replay_inert (h : List RungEvent) :
    ∀ {b r : RungRegime}, (∀ e ∈ h, InertEvent e) → wf b → replayRung h b = some r →
      ∀ (S : Stake) (i j : Nat), Demand S r i j ↔ Demand S b i j := by
  induction h with
  | nil =>
    intro b r _ _ hr S i j
    have e : b = r := Option.some.inj hr
    rw [← e]
  | cons e es ih =>
    intro b r hin hb hr S i j
    simp only [replayRung, List.foldlM] at hr
    cases hs : stepRung b e with
    | none => rw [hs] at hr; cases hr
    | some u =>
      rw [hs] at hr
      have hin' : ∀ x ∈ es, InertEvent x := fun x hx => hin x (List.mem_cons_of_mem _ hx)
      exact (ih hin' (wf_step hb hs) hr S i j).trans
        (demand_inert_step hb (hin e (List.mem_cons_self ..)) hs S i j)

/-- The prefix of an inert history of length `k` reaches a regime carrying a demand exactly
when it reaches a regime at all and the base carries one. -/
theorem demandAt_inert_run (S : Stake) {base : RungRegime} {h : List RungEvent}
    (hin : ∀ e ∈ h, InertEvent e) (hb : wf base) (k : Nat) :
    DemandAt S base h k ↔ (∃ r, stateAt h base k = some r) ∧ HasDemand S base := by
  have hin' : ∀ e ∈ h.take k, InertEvent e := fun e he => hin e (List.mem_of_mem_take he)
  constructor
  · rintro ⟨r, hs, i, j, hij⟩
    exact ⟨⟨r, hs⟩, i, j, (demands_replay_inert (h.take k) hin' hb hs S i j).mp hij⟩
  · rintro ⟨⟨r, hs⟩, i, j, hij⟩
    exact ⟨r, hs, i, j, (demands_replay_inert (h.take k) hin' hb hs S i j).mpr hij⟩

/-- A prefix one longer is the prefix followed by at most one event. -/
theorem take_succ_split (h : List RungEvent) (k : Nat) :
    ∃ t, t.length ≤ 1 ∧ h.take (k + 1) = h.take k ++ t := by
  induction h generalizing k with
  | nil => exact ⟨[], Nat.zero_le _, by simp only [List.take_nil]; rfl⟩
  | cons e es ih =>
    cases k with
    | zero => exact ⟨[e], Nat.le_refl _, rfl⟩
    | succ k =>
      obtain ⟨t, ht, he⟩ := ih k
      exact ⟨t, ht, by rw [List.take_succ_cons, List.take_succ_cons, he]; rfl⟩

/-- If a prefix reaches a regime, every shorter prefix does. -/
theorem stateAt_pred_some {h : List RungEvent} {base r : RungRegime} {k : Nat}
    (hs : stateAt h base (k + 1) = some r) : ∃ r0, stateAt h base k = some r0 := by
  unfold stateAt at hs ⊢
  obtain ⟨t, _, ht⟩ := take_succ_split h k
  rw [ht, replay_append] at hs
  cases hk : replayRung (h.take k) base with
  | none => rw [hk] at hs; cases hs
  | some r0 => exact ⟨r0, rfl⟩

/-- Along an inert accepted history from a well-formed base, no successor index
`k + 1` is the first-demand index of the prefix demand predicate. -/
theorem no_first_demand_under_inert_run (S : Stake) {base : RungRegime} {h : List RungEvent}
    (hin : ∀ e ∈ h, InertEvent e) (hb : wf base) (n k : Nat) :
    ¬ IsFirstDemandIndex (DemandAt S base h) n (k + 1) := by
  apply successor_first_demand_not_inert
  intro hk
  obtain ⟨⟨r, hs⟩, hd⟩ := (demandAt_inert_run S hin hb (k + 1)).mp hk
  exact (demandAt_inert_run S hin hb k).mpr ⟨stateAt_pred_some hs, hd⟩

/-- Along an inert accepted history from a well-formed base, a first-demand index can only
be `0`, and then the base itself carries the demand. -/
theorem first_demand_index_zero (S : Stake) {base : RungRegime} {h : List RungEvent}
    (hin : ∀ e ∈ h, InertEvent e) (hb : wf base) {n k : Nat}
    (hf : IsFirstDemandIndex (DemandAt S base h) n k) : k = 0 ∧ HasDemand S base := by
  cases k with
  | zero => exact ⟨rfl, ((demandAt_inert_run S hin hb 0).mp hf.2.1).2⟩
  | succ k => exact absurd hf (no_first_demand_under_inert_run S hin hb n k)

/-- The source's `no_demand_is_first_under_an_inert_run`, in its own form: from a
well-formed base with no demand under a declared stake, no regime an accepted inert history
reaches carries a demand. -/
theorem no_demand_is_first_under_an_inert_run (S : Stake) (h : List RungEvent)
    {base r : RungRegime} (hall : ∀ e ∈ h, InertEvent e) (hwf : wf base)
    (hquiet : ∀ i j, ¬ Demand S base i j) (hr : replayRung h base = some r)
    (i j : Nat) : ¬ Demand S r i j :=
  fun hd => hquiet i j ((demands_replay_inert h hall hwf hr S i j).mp hd)

/-- Run-level fixture for the well-formedness of the base: from `strayInstance` (not
well formed) under the all-`same` stake, the inert history `[admitForm 1]` has first-demand
index `1`, a successor index, so `no_first_demand_under_inert_run` and
`first_demand_index_zero` fail without `wf`. -/
theorem run_needs_wf_fixture :
    (∀ e ∈ [RungEvent.admitForm 1], InertEvent e) ∧ ¬ wf strayInstance ∧
    IsFirstDemandIndex (DemandAt (fun _ _ => StakeLabel.same) strayInstance
      [.admitForm 1]) 1 1 := by
  refine ⟨?_, by decide, Nat.le_refl _, ⟨⟨2, [1], [(0, [0])], [], []⟩, by decide, 0, 1, ?_⟩, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rw [he]
    trivial
  · refine ⟨by decide, by decide, fun hs => ?_⟩
    have h1 : derivableRung ⟨2, [1], [(0, [0])], [], []⟩ (plugCtx ⟨0, [none]⟩ 0) := by decide
    have hc : wfCtx ⟨2, [1], [(0, [0])], [], []⟩ ⟨0, [none]⟩ := by
      refine ⟨by decide, by decide, by decide, ?_⟩
      intro sl hsl
      cases hsl with
      | head => trivial
      | tail _ hm => cases hm
    exact absurd ((hs ⟨0, [none]⟩ hc).mp h1) (by decide)
  · intro j hj ⟨r, hs, i, j', _, _, hno⟩
    have hz : j = 0 := by omega
    rw [hz] at hs
    have e : stateAt [RungEvent.admitForm 1] strayInstance 0 = some strayInstance := by decide
    rw [e] at hs
    have hr : strayInstance = r := Option.some.inj hs
    rw [← hr] at hno
    refine hno (fun c hc => ?_)
    exact absurd hc.1 (Nat.not_lt_zero _)

/-- Instance: from `baseR2L` the history supply, admitForm, impose reaches a regime with
the demand of `allApartStake` at `(0, 1)` the base has; first-demand index `0`. -/
theorem inert_run_instance :
    ∃ r, replayRung [.supply 3, .admitForm 1, .impose 0 1] baseR2L = some r ∧
      (∀ i j, Demand allApartStake r i j ↔ Demand allApartStake baseR2L i j) ∧
      Demand allApartStake r 0 1 ∧
      IsFirstDemandIndex
        (DemandAt allApartStake baseR2L [.supply 3, .admitForm 1, .impose 0 1]) 3 0 := by
  have hin : ∀ e ∈ [RungEvent.supply 3, .admitForm 1, .impose 0 1], InertEvent e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> trivial
  have hb : wf baseR2L := by decide
  have hr : replayRung [.supply 3, .admitForm 1, .impose 0 1] baseR2L =
      some ⟨2, [1], [], [], [(0, 1)]⟩ := by decide
  have hd : Demand allApartStake baseR2L 0 1 :=
    apart_demand_of_no_forms rfl (by decide) (by decide) (by decide)
  refine ⟨_, hr, demands_replay_inert _ hin hb hr _, ?_, ?_⟩
  · exact (demands_replay_inert _ hin hb hr allApartStake 0 1).mpr hd
  · refine ⟨Nat.zero_le _, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    exact ⟨baseR2L, rfl, 0, 1, hd⟩

/-- A non-inert history has a successor first-demand index: two `admitDatum` events from
genesis give first-demand index `2` under `allApartStake`. The inertness hypothesis of
`no_first_demand_under_inert_run` is needed. -/
theorem datum_run_first_demand_two :
    IsFirstDemandIndex
      (DemandAt allApartStake genesisRegime [.admitDatum, .admitDatum]) 2 2 := by
  refine ⟨Nat.le_refl _, ⟨⟨2, [], [], [], []⟩, by decide, 0, 1,
    apart_demand_of_no_forms rfl (by decide) (by decide) (by decide)⟩, ?_⟩
  intro j hj ⟨r, hs, hd⟩
  match j, hj with
  | 0, _ =>
    have e : stateAt [.admitDatum, .admitDatum] genesisRegime 0 = some genesisRegime := by decide
    rw [e] at hs
    exact no_demand_below_two allApartStake (r := r) (by rw [← Option.some.inj hs]; decide) hd
  | 1, _ =>
    have e : stateAt [.admitDatum, .admitDatum] genesisRegime 1 =
        some ⟨1, [], [], [], []⟩ := by decide
    rw [e] at hs
    exact no_demand_below_two allApartStake (r := r) (by rw [← Option.some.inj hs]; decide) hd

end WitnessedDifference.StakeDemandInertia
