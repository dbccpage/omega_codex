import PrimitiveDifference
import WdpReasoning.WitnessedReasoning

/-!
# The Aleph: a mistake-driven learner grown from the bare mark `<>`

AuthorityEffect: None. GenesisEffect: None.

Non-normative overview: this module docstring is a navigation index only. The
elaborated Lean declarations below and the exhaustive machine-generated closing
`#print axioms` ledger (one entry per named declaration in
`AnomalonCosmos.TheAleph`) are the sole normative record.

Lean core only (no Mathlib). Two imported modules supply reused results:

* `PrimitiveDifference` (`fm/lean/AnomalonCosmos/PrimitiveDifference.lean`):
  `Irrefl`, `irrefl_witness_ne`, `S2`, `counterpart`, `difference`, `Push`,
  `identified_witness_violates_irrefl`.
* `WdpReasoning.WitnessedReasoning`
  (`fm/lean/AnomalonCosmos/WdpReasoning/WitnessedReasoning.lean`):
  `report_collision`, `processing_preserves_collision`,
  `inert_seed_derives_nothing`, `constant_question_needs_no_injective_report`.

Material from `atlas/papers/000_anomalon_cosmos` is not on this Lake path. The
parts used here are restated, with the source declaration named at each use:
`ANA-001-SN/lean4/SnCarrier.lean`, `SnTheorems.lean` (empty S(0) carrier,
active obstruction count versus cumulative history ledger, retained pair,
typed `NON_DESCENT`), and `ANA-002-MSSN/education/lean4/MssnObstructionDetector.lean`
(the four-gate obstruction predicate `obstP` and residual retention).

Why restated and not imported (checked at commit `605af36f`): `import` resolves
only modules that Lake can build from a `lean_lib` root or glob in
`fm/lean/lakefile.toml`. The atlas files lie outside every `srcDir`. The
in-tree copies `AnomalonCosmos/U1/19L57G1/SnCarrier.lean`, `SnTheorems.lean`
and `Archive/MssnObstructionDetector.lean` are not roots of any library, no
`.olean` for them exists under `.lake/build`, `lake build
+MssnObstructionDetector` reports `unknown module`, and the S(n) copies import
`Imported.PreGenesisToMssn.*`, which no registered `srcDir` provides. Importing
any of them needs a `lakefile.toml` edit, which this Lean-only slice does not
make.

## Terms of this file

A result here has force only on the terms written into its statement. The
recurring rows are:

* **Host Lean structure:** All of Lean's host type theory and finite data
  (`Type`, `Prop`, `=`, functions, `Empty` as the carrier of `Bare`, `Bool`
  report channels, `List`, `Option`, `Fin`, `Nat`, `Int`, `DecidableEq`, and
  kernel `decide` evaluation), together with the two imported modules above and
  §17's factored integer parameters (`rs = 5040`, `d₁ = 5043`, `v/c = 3/5`), are
  supplied host terms rather than structures grown inside the file.
* `T : Terms H A` supplies a total, unpriced answer/correction key `T.need : H → A`
  and a lesson former `T.lesson` with the global separation row `T.separates`.
  The need is the question being answered; it is not produced inside the file,
  and every mistake budget or obstruction count is relative to that supplied
  `need`.
* **Refusal-first primacy (§11 vs. §5):** §11's cover-free pool learner
  (`poolLearn`) is the general transition law: when no pool feature separates a
  witnessed collision, it emits the typed refusal `PoolVerdict.refused`, retains
  the pair once as a residual, and continues. §5's `Terms.separates` (`learn`)
  and `Terms.ofPool` (`cover`) are refusal-free special cases
  (`learn_eq_refusal_free_poolLearn`, `ofPool_never_refuses`,
  `poolLive_eq_live_ofPool`).
* `W : List H` is a finite listing of the occasions. The listing is a term,
  not a container discovered by the learner. The acting learner of §7 reads
  `T.need` of any listed occasion it consults, so there the listing is a
  labelled listing. The remembering agent of §9 does not: its reply is read
  from its own memory of met and corrected occasions (`reply`,
  `reply_from_memory`), and the step reads the need only at the present
  occasion, as the correction after the reply (`meet_reads_need_only_here`).
  For §9 the listing serves only to count obstructions and unmet occasions.
* An encounter stream (`List (H × H)` or `List H`) is supplied. Level 01 of
  ANA-000-PREGEN records that the bare regime has no endogenous demand
  generator; this file keeps that: with no encounter, nothing moves
  (`live_nil`, `bare_derives_nothing`).

## The two rules

Every transition of the learner is one of
1. `Rule.removeObstruction`: a witnessed collision stops being a collision;
2. `Rule.addStructure`: a feature (or a retained ledger entry) is added.

`steps T σ e : List Rule` lists the rules one learning step enacts, and each
label is tied to its effect: `steps_nil_noop`, `steps_add_iff`,
`steps_remove_iff`.

The file shows in this model that rule 1 is never enacted alone: re-reading
the old report cannot remove a collision (`removal_needs_structure`), while
one separating added feature removes it and adds no new collision
(`addStructure_separating_removes`, `addStructure_no_new_collision`).

## What this file supports

* The witnessed irreflexive difference `report a = report b ∧ need a ≠ need b`
  is irreflexive, symmetric, has distinct ends, blocks every decoder, and is
  exactly a loop created by pushing need-apartness through the report
  (`push_irrefl_iff_no_collision`). On a finite listing a decoder exists iff
  no collision exists (`decoder_iff_no_collision`).
* A declared ladder of added structures (§3, specified over host `Bool`, `Nat`,
  `Int`, and `Fin`): apartness, distinctness, distinguishability, identity,
  zero, next, previous (with typed refusal), cardinality, ordinality, add,
  multiply, signed difference (removing the subtraction obstruction), ratio
  (removing the division obstruction), modulus as retained residual, operate
  (fold), vector, scalar, tensor (with the rank-one obstruction and its removal
  by sums).
* A learner `Aleph` whose only update is: on a collision, add a separating
  feature and retain the witness; otherwise do nothing. In this model:
  - confirmations change nothing (`learn_confirmation`);
  - each mistake is resolved and stays resolved; no update creates a new
    collision (`learn_resolves`, `live_no_new_mistake`, `live_resolves`);
  - the whole feature list is regenerated from the retained mistakes alone
    (`live_selfProduced`, `repair_after_damage`);
  - on a finite listing, ledger length plus active obstruction count never
    increases (`live_potential`), so the number of retained mistakes is at
    most the initial obstruction count (`mistake_budget`);
  - the acting learner answers from its own memory; a wrong answer yields a
    witnessed collision built from its own memory item
    (`wrong_answer_is_mistake`), and the number of wrong answers in any
    practice run is at most the initial obstruction count
    (`wrongs_le_obstructions`);
  - from one state, acting on a wrong answer leaves strictly fewer
    obstructions than acting on a right one (`mistake_teaches_more`);
  - the learner adds structure only under positive active pressure, and the
    addition resolves the witnessed pair (`lift_only_under_pressure`, compare
    MSS-N `candidateLiftCondition`).
* S(n) crosswalk: each mistake is a lift one stage up; the retraction returns
  the previous learner (`retract_learn_mistake`), is refused at `<>`
  (`retract_bare`, compare typed `NON_DESCENT`), and the old report is read
  back from the new one (`old_report_readback`, the Old-Image Law).
* MSS-N crosswalk: a retained, protected, non-separated pair (the four-gate
  shape of `obstP`) never occurs along a run from `<>`
  (`live_no_retained_obstruction`).
* A pool-based lesson former whose lesson reads no need: its features are
  drawn from the pool (`ofPool_features_from_pool`), and on the four-occasion
  world a pool whose first separator does not follow the need costs one more
  mistake than the oracle lesson (`receipt_pool`).
* The remembering agent (§9). Its reply is a remembered correction or a typed
  refusal (`reply_from_memory`); a wrong reply is a witnessed collision with a
  remembered occasion and the step is then one learning step on that pair
  (`meet_cases`). Along any practice run on listed occasions the ledger grows
  by exactly the wrong replies, and wrong replies plus remaining obstructions
  are at most the starting obstructions (`drill_sound`); refusals plus unmet
  occasions never increase (`drill_refusals_le`), so refusals are at most the
  listing length from `<>`. A wrong reply leaves strictly fewer obstructions
  than a right one, and a refusal adds no feature (`wrong_reply_teaches_more`).
* `aleph_autopoietic`: for the run of the remembering agent from `<>`, the
  conjunction of self-production, repair from the ledger, no retained
  obstruction, ledger = wrong replies, the mistake budget, the refusal bound
  and memory soundness. "Autopoietic" names this conjunction and nothing more.
* Need-class bound (§10): with the oracle lesson, a non-empty ledger satisfies
  `ledger.length + 1 ≤ C.length` for any list `C` covering the needs of the
  listing (`byNeed_ledger_le_classes`, `drill_byNeed_ledger_le_classes`).
* Pool learner without `cover` (§11, general refusal-first step): it never
  creates a collision, resolves every encountered pair the pool separates,
  retains every other encountered collision (`poolLive_encountered`); each
  residual stays an active obstruction in the four-gate shape
  (`poolSound_residual_active`); resolved mistakes plus residuals are at most
  the collisions at `<>` (`poolLive_budget`), and resolved mistakes are at most
  `pool.length` via distinct first-separator indices (`poolLive_ledger_le_pool`,
  `ofPool_ledger_le_pool`); with `cover` or `T.separates` it specializes to §5
  (`ofPool_never_refuses`, `learn_eq_refusal_free_poolLearn`,
  `poolLive_eq_live_ofPool`).
* Liar detection and self-reference (§13): conflicting claims on the same
  occasion break `MemSound` for every `Terms` without reading the need
  (`memoryConflict_breaks_memSound`), while an injective systematic relabeling
  preserves all internal collisions (`consistent_relabel_same_collisions`).
  Single-occasion self-negation is uninhabited on `Bool`
  (`no_bool_self_negation`), whereas a stage-indexed Liar runs without
  contradiction as either a retained `PoolVerdict.refused` residual or a
  stage-separated `.resolved` step (`stratified_liar_refused`,
  `stratified_liar_resolved`).
* Mind without brain, flow, placebo, and nocebo (§14): `Mind` carries only
  `(Aleph H, memory, belief)` with no physical carrier, and transporting
  features along `e : H₁ → H₂` preserves reports and collisions
  (`mind_substrate_invariance`). `classifyFlow` partitions verdict streams into
  `boredom`, `flow`, and `overwhelm`. On belief-coupled needs (`BeliefWorld`),
  changing belief alone (with zero added or erased features) strictly lowers
  active obstructions (`placebo_strictly_reduces_obstructions`) or strictly
  raises them (`nocebo_strictly_increases_obstructions`), while leaving
  belief-independent needs unchanged (`no_placebo_without_belief_coupling`).
* Belief games and Nash equilibrium (§15): in an exact potential game over
  belief profiles (`IsExactPotentialGame`), strict unilateral best responses
  lower the potential (`best_response_lowers_potential`) and potential
  minimizers are pure Nash equilibria (`potential_min_is_nash`). A two-actor
  belief coordination game is an exact potential game
  (`beliefCoord_is_exact_potential`) carrying both an optimal `(trust, trust)`
  Nash equilibrium (`allTrust_is_nash`) and a suboptimal `(doubt, doubt)`
  social-nocebo Nash trap (`social_nocebo_nash_trap`).
* Single person versus crowd (§16): pooling member features and ledgers
  (`crowdAleph`) makes joint crowd collisions coincide with a single `Aleph`
  (`crowd_joint_collision_iff`), preserving `SelfProduced` and ledger repair
  after member loss (`crowd_selfProduced`, `crowd_survives_member_damage`).
  Conversely, a group diverges from a single person in three mechanized ways:
  emergent distributed decoding (`crowd_decodes_while_every_member_obstructed`),
  blindness of any vote over individual answers where pooled reports decode
  (`answer_vote_blind_where_report_pooling_decodes`), and deadlock under
  conflicting needs or unilateral belief traps (`divergent_needs_no_shared_action`,
  `social_nocebo_nash_trap`).
* Relativistic spaceship rendezvous, relative velocity, and vacuum speed bound
  (§17, on explicit clock and vacuum `Terms`): distances and the two rules alone
  do not force clock inequality (`distance_alone_does_not_force_dilation`). On
  the cleared-denominator exterior Schwarzschild term `dtau² r = dt² (r − rs)`
  (`rs < r₁ < r₀`, `r ≤ rs` refused by `horizon_or_inside_refused`), deeper
  stay strictly slows elapsed ticks (`gravitational_dilation_strict`). Supplying
  step velocity with invariant vacuum ceiling `c` gives antisymmetric relative
  velocity (`relVelNum_antisymm`), refuses superluminal proper-time witnesses
  (`vacuum_superluminal_no_proper_time`, contrasting `galilean_breaks_c_bound`),
  and preserves `|v_rel| ≤ c` under Einstein composition via
  `einstein_rel_vel_sq_identity` (`rel_velocity_not_gt_c`). For the radial climb
  `rs < r₁ = ρ₀ < ρ₁ < ⋯ < ρ_N = r₀`, an `N`-step piecewise-monotone radial
  quadrature sum encloses every admissible piecewise climb
  (`mesh_encloses_piecewise_climb`), tightens monotonically under arbitrary mesh
  refinement (`submesh_tightens_ticks`, `n_step_tightens_two_endpoint`), satisfies
  an exact telescoping error bound (`mesh_gap_telescopes`), and reaches arbitrary
  sub-tick precision `1 / E` as subdivisions refine
  (`radial_mesh_arbitrarily_tight`). In the two-ship black-hole `'G'` rendezvous
  (`state_1 → state_2`, `ship_1` at `d₁` from `'G'` traveling `d₁` at `v/c = 3/5`
  to co-locate with `ship_0`), refining from `N = 1` (`[164, 4756]`, width `4592`)
  through `N = 2, 3, 4, 8, 16, 41, 123` (`rendezvous_quadrature_refinement_ladder`)
  tightens transit ticks to `[3567, 3605]` (width `38`), giving `t_ship_0 = 34945`
  versus `t_ship_1 ∈ [4567, 4605]` (`7 * t_ship_1 < t_ship_0`,
  `spaceship_rendezvous_dilation`); at co-location their equal position+velocity
  snapshot and unequal clocks form an `Aleph` `Collision` resolved in one
  Rule-2/Rule-1 step by adding worldline history
  (`colocated_ships_collide_without_history`, `worldline_feature_resolves_ships`).
* Second-order pool growth from retained residuals (§18): starting from `<>`
  with an empty feature pool `pool = []`, promoting retained residual pairs via
  §3's distinctness/identity rung (`mintResidualFeature`, using host
  `DecidableEq H` and reading no `need`) turns `.refused` pairs into `.resolved`,
  grows `pool` by one separator per epoch, and strictly reduces active `gaps`
  until no residual remains (`promoteResidual_resolves_and_drops_gaps`,
  `secondOrderEpoch_progress`, `receipt_climb_from_empty_pool`).

## What this file does not support

* No claim about large language models, real agents, human psychology,
  neuroscience, clinical placebo/nocebo trials, empirical sociology, or
  deriving general/special relativity from `<>` without supplied metric/clock
  `Terms`. Every construction (`Mind`, `FlowZone`, `BeliefWorld`,
  `IsNashEquilibrium`, `crowdAleph`, `schwarzschildVelFits`, `checkVacuumStep`,
  `GrowingPoolAleph`) is a bounded finite mathematical model on declared `Terms`.
* "Learns more from mistakes" is a design property of the update rule plus
  the strict-decrease theorems above; it is not derived from the two rules.
* `Terms.byNeed` is an oracle lesson: its feature reads the need at every
  occasion, so its one-mistake receipt is an upper reference, not evidence of
  generalization. `Terms.ofPool` is the need-free lesson former.
* The atlas S(n) and MSS-N declarations are restated, not imported (reason in
  the header above); the crosswalk theorems are shape matches, not machine
  links.
* The remembering agent still receives the unpriced, total correction `T.need x`
  from its terms, and its lesson former `T.lesson` may read the need (as
  `byNeed` does). Only the reply is need-free. The need-class bound (§10) is
  established for the oracle lesson, while the pool learners (§5 `Terms.ofPool`
  and §11 `poolLive`) are bounded by `pool.length` (`poolLive_ledger_le_pool`,
  `ofPool_ledger_le_pool`).
* `aleph_autopoietic` does not show that the agent produces its own need,
  listing, stream, pool or lesson former; all of these are terms. Even §18's
  empty-pool climb still relies on host `DecidableEq H`, `DecidableEq A`, the
  post-encounter collision check against `need`, and the supplied stream.
* All of Lean's host types and evaluation primitives (`Empty` for `Bare`,
  `Bool`, `Fin`, `List`, `Option`, `Nat`, `Int`, `DecidableEq`, and kernel
  `decide`), not only `Nat` and `Int` after the `Tally` crosswalk
  (`Tally.toNat_ofNat`, `Tally.ofNat_toNat`), are host terms; this file does
  not rebuild them.
* No sample-complexity or out-of-sample generalization bound beyond
  `byNeed_ledger_nodup` (distinct left-end need classes) and
  `poolLive_ledger_le_pool` (distinct first-separator indices in `pool`).

## Narrowest defensible claim

Given a need, a separating lesson former, a finite listing of occasions and a
supplied encounter stream, a learner that adds structure only on witnessed
report/need collisions removes each such collision permanently, never
introduces one, is reconstructible from its retained mistakes, and makes at
most as many wrong answers as there were initial collisions. The same holds
for an agent that replies only from its own memory of corrected occasions,
whose ledger then counts exactly its wrong replies.

## Next test

Extend §18's residual-driven feature synthesis from point-identity indicators
(`decide (h = r.1)`) to algebraic/compositional combinators over existing pool
features (and variable-velocity per-leg climbs `(p_k, q_k)` in §17); and
register an S(n) or MSS-N module in `lakefile.toml` (outside this slice) so the
crosswalks can become imports.
-/

namespace AnomalonCosmos.TheAleph

/-! ## 0. The bare mark `<>` -/

/-- The S(0) carrier: the bare mark `<>`, read as a carrier, has no elements.
The token `<>` is one presentation; it is not an element (compare
`SnTheorems.ground_presentation_vs_carrier` and `SnTheorems.ground_carrier_empty`
in `atlas/papers/000_anomalon_cosmos/ANA-001-SN/lean4/SnTheorems.lean`). -/
abbrev Bare : Type := Empty

/-- Nothing is required on `<>`: every property of its elements holds vacuously. -/
theorem bare_nothing_required (P : Bare → Prop) : ∀ h, P h :=
  fun h => nomatch h

/-- No difference is witnessed on `<>`. -/
theorem bare_no_witness (r : Bare → Bare → Prop) : ¬ ∃ a b, r a b :=
  fun ⟨a, _, _⟩ => nomatch a

/-- Every relation on `<>` is irreflexive, vacuously. -/
theorem bare_every_relation_irrefl (r : Bare → Bare → Prop) :
    OmegaCodex.PrimitiveDifference.Irrefl r :=
  fun x => nomatch x

/-- No rule fires from nothing: the empty theory derives no atom
(reuse of `WitnessedReasoning.inert_seed_derives_nothing`). -/
theorem bare_derives_nothing {Atom : Type} (a : Atom) :
    ¬ WitnessedReasoning.Derivable (WitnessedReasoning.EmptyTheory Atom) a :=
  WitnessedReasoning.inert_seed_derives_nothing a

/-- A constant question needs no report structure at all
(reuse of `WitnessedReasoning.constant_question_needs_no_injective_report`). -/
theorem bare_constant_question_decodes {H R A : Type} (report : H → R) (answer : A) :
    ∃ decode : R → A, ∀ h, decode (report h) = answer :=
  WitnessedReasoning.constant_question_needs_no_injective_report report answer

/-! ## 1. The two rules -/

/-- The only two kinds of transition allowed in this file. -/
inductive Rule where
  | removeObstruction
  | addStructure
  deriving DecidableEq, Repr

theorem two_rules_distinct : Rule.removeObstruction ≠ Rule.addStructure := by
  decide

/-! ## 2. The witnessed irreflexive difference -/

section Collision

variable {H R A : Type}

/-- Two occasions with the same report and different needed answers. -/
def Collision (report : H → R) (need : H → A) (a b : H) : Prop :=
  report a = report b ∧ need a ≠ need b

instance instDecidableCollision [DecidableEq R] [DecidableEq A]
    (report : H → R) (need : H → A) (a b : H) :
    Decidable (Collision report need a b) :=
  inferInstanceAs (Decidable (report a = report b ∧ need a ≠ need b))

theorem collision_irrefl (report : H → R) (need : H → A) :
    OmegaCodex.PrimitiveDifference.Irrefl (Collision report need) :=
  fun _ h => h.2 rfl

theorem collision_symm {report : H → R} {need : H → A} {a b : H}
    (h : Collision report need a b) : Collision report need b a :=
  ⟨h.1.symm, fun e => h.2 e.symm⟩

/-- The two ends of a witnessed collision are distinct
(reuse of `PrimitiveDifference.irrefl_witness_ne`). -/
theorem collision_ends_distinct {report : H → R} {need : H → A} {a b : H}
    (h : Collision report need a b) : a ≠ b :=
  OmegaCodex.PrimitiveDifference.irrefl_witness_ne (collision_irrefl report need) h

/-- A witnessed collision blocks every decoder from report to need
(reuse of `WitnessedReasoning.report_collision`). -/
theorem collision_blocks_decoder {report : H → R} {need : H → A} {a b : H}
    (h : Collision report need a b) :
    ¬ ∃ decode : R → A, ∀ x, decode (report x) = need x :=
  WitnessedReasoning.report_collision report need h.1 h.2

/-- Rule 1 alone is powerless: any re-reading `g` of the old report keeps the
collision (reuse of `WitnessedReasoning.processing_preserves_collision`). -/
theorem removal_needs_structure {R' : Type} (g : R → R')
    {report : H → R} {need : H → A} {a b : H}
    (h : Collision report need a b) : Collision (fun x => g (report x)) need a b :=
  ⟨WitnessedReasoning.processing_preserves_collision report g h.1, h.2⟩

/-- Need-apartness: the irreflexive difference supplied by the question. -/
def NeedApart (need : H → A) (x y : H) : Prop := need x ≠ need y

theorem needApart_irrefl (need : H → A) :
    OmegaCodex.PrimitiveDifference.Irrefl (NeedApart need) :=
  fun _ h => h rfl

/-- The obstruction is a loop: pushing need-apartness through a report stays
irreflexive exactly when the report has no collision. This joins
`PrimitiveDifference.Push` with the decoder criterion. -/
theorem push_irrefl_iff_no_collision (report : H → R) (need : H → A) :
    OmegaCodex.PrimitiveDifference.Irrefl
        (OmegaCodex.PrimitiveDifference.Push (NeedApart need) report) ↔
      ∀ a b, ¬ Collision report need a b := by
  constructor
  · intro hi a b hc
    exact OmegaCodex.PrimitiveDifference.identified_witness_violates_irrefl
      (r := NeedApart need) hc.2 report hc.1 hi
  · intro hno r ⟨a, b, hab, ha, hb⟩
    exact hno a b ⟨ha.trans hb.symm, hab⟩

end Collision

/-! ### Finite decoder criterion -/

section Decoder

variable {H R A : Type} [DecidableEq R]

/-- Unified report lookup: first item in `entries` whose projected occasion has
report `r` (shared by `decodeOn`, `consult`, and `recall`). -/
def lookupByReport {E : Type} (proj : E → H) (report : H → R)
    (entries : List E) (r : R) : Option E :=
  entries.find? (fun e => decide (report (proj e) = r))

theorem lookupByReport_spec {E : Type} {proj : E → H} {report : H → R}
    {entries : List E} {r : R} {e : E}
    (h : lookupByReport proj report entries r = some e) :
    e ∈ entries ∧ report (proj e) = r :=
  ⟨List.mem_of_find?_eq_some h,
    of_decide_eq_true
      (List.find?_some (p := fun y : E => decide (report (proj y) = r)) h)⟩

theorem lookupByReport_none {E : Type} {proj : E → H} {report : H → R}
    {entries : List E} {r : R}
    (h : lookupByReport proj report entries r = none) :
    ∀ e ∈ entries, report (proj e) ≠ r := by
  intro e he heq
  unfold lookupByReport at h
  rw [List.find?_eq_none] at h
  exact h e he (decide_eq_true heq)

theorem lookupByReport_some_of_mem {E : Type} {proj : E → H} {report : H → R}
    {entries : List E} {e₀ : E} (he₀ : e₀ ∈ entries) :
    ∃ e, lookupByReport proj report entries (report (proj e₀)) = some e := by
  cases hf : lookupByReport proj report entries (report (proj e₀)) with
  | none => exact absurd rfl (lookupByReport_none hf e₀ he₀)
  | some e => exact ⟨e, rfl⟩

/-- Read back an answer by consulting the first listed occasion with the same report. -/
def decodeOn (W : List H) (report : H → R) (need : H → A) (fallback : A) (r : R) : A :=
  ((lookupByReport id report W r).map need).getD fallback

theorem decoder_of_no_collision [DecidableEq A] (W : List H) (hW : ∀ h, h ∈ W)
    (report : H → R) (need : H → A) (fallback : A)
    (hno : ∀ a b, ¬ Collision report need a b) :
    ∀ x, decodeOn W report need fallback (report x) = need x := by
  intro x
  obtain ⟨h, hf⟩ := lookupByReport_some_of_mem (proj := id) (report := report) (hW x)
  change lookupByReport id report W (report x) = some h at hf
  unfold decodeOn
  rw [hf]
  exact Decidable.byContradiction (fun hne => hno h x ⟨(lookupByReport_spec hf).2, hne⟩)

/-- On a finite listing, a decoder exists iff no witnessed collision exists. -/
theorem decoder_iff_no_collision [DecidableEq A] (W : List H) (hW : ∀ h, h ∈ W)
    (report : H → R) (need : H → A) (fallback : A) :
    (∃ decode : R → A, ∀ x, decode (report x) = need x) ↔
      ∀ a b, ¬ Collision report need a b := by
  constructor
  · intro hd a b hc
    exact collision_blocks_decoder hc hd
  · intro hno
    exact ⟨decodeOn W report need fallback,
      decoder_of_no_collision W hW report need fallback hno⟩

end Decoder

/-! ## 3. The declared ladder of added structure

The declarations in this section (`Tally`, `Signed`, `Ratio`, `operate`, `Vec`)
are host-backed specifications written over Lean's `Bool`, `Nat`, `Int`, and
`Fin` (reusing host `Nat.add`, `Nat.mul`, `Nat.div_add_mod`, and `Nat.mod_lt`
after the `Tally.toNat`/`ofNat` crosswalk). They exhibit the obstruction-and-
extension pattern adjacent to the learner rather than structures autonomously
synthesized by `learn`. The learner contacts this ladder via `card_ledger_learn`
(§5) and via §18 (`SecondOrderPoolGrowth`), where retained residuals mint
point-identity separators from `<>` and an empty initial pool `[]`. -/

section Ladder

open OmegaCodex.PrimitiveDifference in
/-- Apartness: the first added structure is one irreflexive witnessed difference
with two ends (`S2` on a two-position presentation). -/
theorem rung_apartness : Irrefl S2 ∧ S2 false true :=
  ⟨S2_irrefl, by decide⟩

open OmegaCodex.PrimitiveDifference in
/-- Distinctness: the witness forces distinct ends. -/
theorem rung_distinctness : false ≠ true :=
  irrefl_witness_ne S2_irrefl (show S2 false true by decide)

open OmegaCodex.PrimitiveDifference in
/-- Distinguishability: a classifier reads the apartness exactly. -/
theorem rung_distinguishability (x y : Bool) : difference x y = true ↔ S2 x y :=
  difference_correct x y

open OmegaCodex.PrimitiveDifference in
/-- Identity: the counterpart has no fixed participant, and composing it with
itself returns each participant, so identity is recovered from the difference. -/
theorem rung_identity :
    (∀ x, counterpart x ≠ x) ∧ (∀ x, counterpart (counterpart x) = x) :=
  ⟨counterpart_ne, counterpart_involution⟩

/-- Zero and next: tallies of marks. -/
inductive Tally where
  | zero : Tally
  | next : Tally → Tally
  deriving DecidableEq, Repr

namespace Tally

def toNat : Tally → Nat
  | zero => 0
  | next t => t.toNat + 1

def ofNat : Nat → Tally
  | 0 => zero
  | n + 1 => next (ofNat n)

theorem toNat_ofNat : ∀ n, (ofNat n).toNat = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (toNat_ofNat n)

theorem ofNat_toNat : ∀ t, ofNat t.toNat = t
  | zero => rfl
  | next t => congrArg next (ofNat_toNat t)

theorem next_ne_zero (t : Tally) : next t ≠ zero := by
  intro h; cases h

theorem next_inj {s t : Tally} (h : next s = next t) : s = t := by
  cases h; rfl

/-- Previous, with a typed refusal at zero (compare `NON_DESCENT` in
`ANA-001-SN/lean4/SnSyntax.lean`). -/
def prev : Tally → Option Tally
  | zero => none
  | next t => some t

theorem prev_next (t : Tally) : prev (next t) = some t := rfl

theorem prev_zero_refused : prev zero = none := rfl

/-- The previous-of-zero obstruction: no tally has zero as its next. -/
theorem no_predecessor_of_zero : ¬ ∃ t, next t = zero :=
  fun ⟨t, h⟩ => next_ne_zero t h

/-- Cardinality: count a list by tallies. -/
def card {α : Type} : List α → Tally
  | [] => zero
  | _ :: l => next (card l)

theorem toNat_card {α : Type} : ∀ l : List α, (card l).toNat = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (toNat_card l)

/-- The first apartness has two ends. -/
theorem card_two_ends : card [false, true] = next (next zero) := rfl

/-- Ordinality: `before` is a strict order, itself an irreflexive difference. -/
def before (a b : Tally) : Prop := a.toNat < b.toNat

theorem before_irrefl : OmegaCodex.PrimitiveDifference.Irrefl before :=
  fun x h => Nat.lt_irrefl x.toNat h

theorem before_next (t : Tally) : before t (next t) := Nat.lt_succ_self t.toNat

theorem before_ne {a b : Tally} (h : before a b) : a ≠ b :=
  OmegaCodex.PrimitiveDifference.irrefl_witness_ne before_irrefl h

/-- Add: repeat `next`. -/
def add : Tally → Tally → Tally
  | a, zero => a
  | a, next b => next (add a b)

/-- Multiply: repeat `add`. -/
def mul : Tally → Tally → Tally
  | _, zero => zero
  | a, next b => add (mul a b) a

theorem toNat_add (a : Tally) : ∀ b, (add a b).toNat = a.toNat + b.toNat
  | zero => rfl
  | next b => by
    show (add a b).toNat + 1 = a.toNat + (b.toNat + 1)
    rw [toNat_add a b]
    omega

theorem toNat_mul (a : Tally) : ∀ b, (mul a b).toNat = a.toNat * b.toNat
  | zero => rfl
  | next b => by
    show (add (mul a b) a).toNat = a.toNat * (b.toNat + 1)
    rw [toNat_add, toNat_mul a b, Nat.mul_add, Nat.mul_one]

/-- The subtraction obstruction: no tally plus one is zero. -/
theorem subtraction_obstruction : ¬ ∃ x : Tally, add x (next zero) = zero :=
  fun ⟨x, h⟩ => next_ne_zero (add x zero) h

end Tally

/-- Subtract: a signed difference is a retained pair of tallies, read as
`pos - neg`. The pair is itself a witnessed difference of two counts. -/
structure Signed where
  pos : Tally
  neg : Tally
  deriving DecidableEq, Repr

namespace Signed

def same (d e : Signed) : Prop := d.pos.toNat + e.neg.toNat = e.pos.toNat + d.neg.toNat

def add (d e : Signed) : Signed := ⟨Tally.add d.pos e.pos, Tally.add d.neg e.neg⟩

def ofTally (t : Tally) : Signed := ⟨t, .zero⟩

def toInt (d : Signed) : Int := (d.pos.toNat : Int) - (d.neg.toNat : Int)

theorem same_iff_toInt (d e : Signed) : same d e ↔ d.toInt = e.toInt := by
  unfold same toInt
  constructor <;> intro h <;> omega

/-- The subtraction obstruction is removed: `⟨0, 1⟩ + 1` is the same as `0`. -/
theorem subtraction_obstruction_removed :
    same (add ⟨.zero, .next .zero⟩ (ofTally (.next .zero))) (ofTally .zero) := by
  unfold same
  decide

end Signed

/-- Divide: a ratio is a numerator with a positive denominator. -/
structure Ratio where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Ratio

def same (p q : Ratio) : Prop := p.num * (q.den : Int) = q.num * (p.den : Int)

def ofInt (z : Int) : Ratio := ⟨z, 1, Nat.one_pos⟩

def scaleInt (z : Int) (p : Ratio) : Ratio := ⟨z * p.num, p.den, p.den_pos⟩

/-- The division obstruction: no integer doubles to one. -/
theorem division_obstruction : ¬ ∃ x : Int, 2 * x = 1 := by
  intro ⟨x, h⟩
  omega

/-- The division obstruction is removed: twice one half is the same as one. -/
theorem division_obstruction_removed :
    same (scaleInt 2 ⟨1, 2, by decide⟩) (ofInt 1) := by
  unfold same
  decide

end Ratio

/-- Modulus: a refused exact division keeps its residual (compare residual
retention in the MSS-N obstruction material). -/
theorem residual_retained (n d : Nat) : d * (n / d) + n % d = n :=
  Nat.div_add_mod n d

theorem residual_bounded (n d : Nat) (hd : 0 < d) : n % d < d :=
  Nat.mod_lt n hd

theorem exact_iff_no_residual (n d : Nat) : d ∣ n ↔ n % d = 0 :=
  ⟨Nat.mod_eq_zero_of_dvd, Nat.dvd_of_mod_eq_zero⟩

theorem seven_by_two_keeps_residual : 7 % 2 = 1 ∧ ¬ (2 ∣ 7) :=
  ⟨rfl, fun h => absurd ((exact_iff_no_residual 7 2).mp h) (by decide)⟩

/-- Operate: fold any operation over a list. -/
def operate {α : Type} (op : α → α → α) (unit : α) : List α → α
  | [] => unit
  | x :: xs => op x (operate op unit xs)

theorem operate_append {α : Type} (op : α → α → α) (unit : α)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (left_unit : ∀ x, op unit x = x) :
    ∀ l₁ l₂ : List α, operate op unit (l₁ ++ l₂) =
      op (operate op unit l₁) (operate op unit l₂)
  | [], l₂ => (left_unit _).symm
  | x :: xs, l₂ => by
    show op x (operate op unit (xs ++ l₂)) = op (op x (operate op unit xs)) (operate op unit l₂)
    rw [operate_append op unit assoc left_unit xs l₂, assoc]

/-- Vector, scalar, tensor over integer coordinates. -/
abbrev Vec (n : Nat) : Type := Fin n → Int

namespace Vec

def add {n : Nat} (u v : Vec n) : Vec n := fun i => u i + v i

def scale {n : Nat} (c : Int) (v : Vec n) : Vec n := fun i => c * v i

def tensor {m n : Nat} (u : Vec m) (v : Vec n) : Fin m → Fin n → Int :=
  fun i j => u i * v j

theorem scale_mul {n : Nat} (a b : Int) (v : Vec n) :
    scale (a * b) v = scale a (scale b v) :=
  funext fun i => Int.mul_assoc a b (v i)

theorem scale_add {n : Nat} (c : Int) (u v : Vec n) :
    scale c (add u v) = add (scale c u) (scale c v) :=
  funext fun i => Int.mul_add c (u i) (v i)

theorem tensor_add_left {m n : Nat} (u u' : Vec m) (v : Vec n) :
    tensor (add u u') v = fun i j => tensor u v i j + tensor u' v i j :=
  funext fun i => funext fun j => Int.add_mul (u i) (u' i) (v j)

theorem tensor_scale_left {m n : Nat} (c : Int) (u : Vec m) (v : Vec n) :
    tensor (scale c u) v = fun i j => c * tensor u v i j :=
  funext fun i => funext fun j => Int.mul_assoc c (u i) (v j)

/-- The 2 × 2 identity pattern. -/
def idMat : Fin 2 → Fin 2 → Int := fun i j => if i.val = j.val then 1 else 0

/-- The tensor obstruction: the identity pattern is not one tensor product. -/
theorem tensor_obstruction : ¬ ∃ u v : Vec 2, tensor u v = idMat := by
  intro ⟨u, v, h⟩
  have h00 : u 0 * v 0 = 1 := congrFun (congrFun h 0) 0
  have h01 : u 0 * v 1 = 0 := congrFun (congrFun h 0) 1
  have h11 : u 1 * v 1 = 1 := congrFun (congrFun h 1) 1
  rcases Int.mul_eq_zero.mp h01 with hu | hv
  · rw [hu, Int.zero_mul] at h00
    exact absurd h00 (by decide)
  · rw [hv, Int.mul_zero] at h11
    exact absurd h11 (by decide)

def e0 : Vec 2 := fun i => if i.val = 0 then 1 else 0
def e1 : Vec 2 := fun i => if i.val = 1 then 1 else 0

/-- The tensor obstruction is removed by adding structure: a sum of tensors. -/
theorem tensor_obstruction_removed (i j : Fin 2) :
    idMat i j = tensor e0 e0 i j + tensor e1 e1 i j := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl

end Vec

end Ladder

/-! ## 4. Reports as lists of added features -/

section Features

variable {H A : Type}

/-- The report produced by a list of features. -/
def readout : List (H → Bool) → H → List Bool
  | [], _ => []
  | f :: fs, h => f h :: readout fs h

theorem readout_cons (f : H → Bool) (fs : List (H → Bool)) (h : H) :
    readout (f :: fs) h = f h :: readout fs h := rfl

/-- Adding a feature never creates a collision. -/
theorem refine_no_new_collision {f : H → Bool} {fs : List (H → Bool)}
    {need : H → A} {x y : H}
    (h : Collision (readout (f :: fs)) need x y) : Collision (readout fs) need x y := by
  obtain ⟨hr, hn⟩ := h
  rw [readout_cons, readout_cons] at hr
  exact ⟨(List.cons.inj hr).2, hn⟩

/-- A separating feature removes the collision it separates. -/
theorem separating_feature_removes {f : H → Bool} {fs : List (H → Bool)}
    {need : H → A} {a b : H} (hf : f a ≠ f b) :
    ¬ Collision (readout (f :: fs)) need a b := by
  intro ⟨hr, _⟩
  rw [readout_cons, readout_cons] at hr
  exact hf (List.cons.inj hr).1

/-- Features that all agree on a pair give equal reports on it. -/
theorem readout_eq_of_agree {a b : H} :
    ∀ {fs : List (H → Bool)}, (∀ f ∈ fs, f a = f b) → readout fs a = readout fs b
  | [], _ => rfl
  | f :: fs, h => by
    rw [readout_cons, readout_cons, h f (List.Mem.head fs),
      readout_eq_of_agree (fun g hg => h g (List.mem_cons_of_mem f hg))]

/-- Equal reports agree on every listed feature. -/
theorem readout_mem_eq {f : H → Bool} :
    ∀ {fs : List (H → Bool)} {x y : H}, f ∈ fs → readout fs x = readout fs y → f x = f y
  | [], _, _, hm, _ => nomatch hm
  | g :: gs, x, y, hm, hr => by
    rw [readout_cons, readout_cons] at hr
    cases hm with
    | head => exact (List.cons.inj hr).1
    | tail _ h' => exact readout_mem_eq h' (List.cons.inj hr).2

end Features

/-! ## 5. Terms and the refusal-free learner

`T : Terms H A` supplies a total, unpriced answer key `T.need : H → A` together
with a global `separates` promise. In the file's refusal-first architecture,
§11's `poolLearn` (which emits `PoolVerdict.refused` when separability fails) is
the general transition law, and `learn` below is its zero-refusal special case
(`learn_eq_refusal_free_poolLearn`, `ofPool_never_refuses`). All mistake budgets
and obstruction counts are relative to the supplied `T.need`. -/

/-- The terms the learner works on: a need and a lesson former whose lesson
for a witnessed pair separates that pair. -/
structure Terms (H A : Type) where
  need : H → A
  lesson : H → H → H → Bool
  separates : ∀ a b, need a ≠ need b → lesson a b a ≠ lesson a b b

/-- An oracle lesson: "has the same need as the left end". Its feature reads
the need at every occasion it is applied to, so a learner using it carries the
answer inside its report. It serves as an upper reference only. -/
def Terms.byNeed {H A : Type} [DecidableEq A] (need : H → A) : Terms H A where
  need := need
  lesson := fun a _ h => decide (need h = need a)
  separates := fun _ _ hne h =>
    hne (of_decide_eq_true (h.symm.trans (decide_eq_true rfl))).symm

/-- A memorizing lesson: "is the left end" (uses the identity rung). -/
def Terms.byIdentity {H A : Type} [DecidableEq H] (need : H → A) : Terms H A where
  need := need
  lesson := fun a _ h => decide (h = a)
  separates := fun _ _ hne h =>
    hne (congrArg need (of_decide_eq_true (h.symm.trans (decide_eq_true rfl))).symm)

/-- The first feature in a supplied pool that separates `a` from `b`. -/
def firstSeparator {H : Type} (pool : List (H → Bool)) (a b : H) : Option (H → Bool) :=
  pool.find? (fun f => f a != f b)

theorem firstSeparator_ne {H : Type} {pool : List (H → Bool)} {a b : H} {f : H → Bool}
    (h : firstSeparator pool a b = some f) : f a ≠ f b := by
  unfold firstSeparator at h
  have hb : (f a != f b) = true := List.find?_some (p := fun g : H → Bool => g a != g b) h
  intro he
  rw [he] at hb
  simp at hb

theorem firstSeparator_exists {H : Type} {pool : List (H → Bool)} {a b : H}
    (h : ∃ f ∈ pool, f a ≠ f b) : ∃ f, firstSeparator pool a b = some f := by
  cases hf : firstSeparator pool a b with
  | none =>
    obtain ⟨f, hm, hne⟩ := h
    unfold firstSeparator at hf
    rw [List.find?_eq_none] at hf
    exact absurd (bne_iff_ne.mpr hne) (hf f hm)
  | some g => exact ⟨g, rfl⟩

/-- The lesson read off a pool: the first separating pool feature. -/
def poolLesson {H : Type} (pool : List (H → Bool)) (a b : H) : H → Bool :=
  match firstSeparator pool a b with
  | some f => f
  | none => fun _ => false

theorem poolLesson_sep {H : Type} {pool : List (H → Bool)} {a b : H}
    (h : ∃ f ∈ pool, f a ≠ f b) :
    poolLesson pool a b ∈ pool ∧ poolLesson pool a b a ≠ poolLesson pool a b b := by
  obtain ⟨f, hf⟩ := firstSeparator_exists h
  unfold poolLesson
  rw [hf]
  exact ⟨List.mem_of_find?_eq_some hf, firstSeparator_ne hf⟩

/-- A need-free lesson former: the lesson is the first pool feature that
separates the witnessed pair. The `cover` row is a term: every need-distinct
pair is separated by some pool feature. -/
def Terms.ofPool {H A : Type} (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b) : Terms H A where
  need := need
  lesson := poolLesson pool
  separates := fun a b hne => (poolLesson_sep (cover a b hne)).2

/-- The pool lesson does not depend on the need: two different needs over the
same pool give the same lesson former. -/
theorem ofPool_lesson_reads_no_need {H A B : Type} (pool : List (H → Bool))
    (need₁ : H → A) (need₂ : H → B)
    (c₁ : ∀ a b, need₁ a ≠ need₁ b → ∃ f ∈ pool, f a ≠ f b)
    (c₂ : ∀ a b, need₂ a ≠ need₂ b → ∃ f ∈ pool, f a ≠ f b) :
    (Terms.ofPool need₁ pool c₁).lesson = (Terms.ofPool need₂ pool c₂).lesson :=
  rfl

/-- The learner: added features, and the retained ledger of witnessed mistakes
(most recent first). -/
structure Aleph (H : Type) where
  features : List (H → Bool)
  ledger : List (H × H)

namespace Aleph

variable {H A : Type}

/-- The learner at `<>`: no feature, no retained mistake. -/
def bare : Aleph H := ⟨[], []⟩

def report (σ : Aleph H) (h : H) : List Bool := readout σ.features h

/-- Rule 2 on features. -/
def addStructure (f : H → Bool) (σ : Aleph H) : Aleph H :=
  { σ with features := f :: σ.features }

/-- Rule 2 on history: retain a witness. -/
def retain (e : H × H) (σ : Aleph H) : Aleph H :=
  { σ with ledger := e :: σ.ledger }

theorem bare_report (h : H) : (bare : Aleph H).report h = [] := rfl

theorem retain_report (e : H × H) (σ : Aleph H) : (retain e σ).report = σ.report := rfl

end Aleph

open Aleph

/-- General stream-invariant transport over `List.foldl` (shared by `live`,
`drill`, and `poolLive`). -/
theorem foldl_preserves {S E : Type} (step : S → E → S) (Allowed : E → Prop)
    (Inv : S → Prop) (hstep : ∀ s e, Allowed e → Inv s → Inv (step s e)) :
    ∀ (es : List E), (∀ e ∈ es, Allowed e) → ∀ s, Inv s → Inv (es.foldl step s)
  | [], _, _, hs => hs
  | e :: es, hall, s, hs =>
    foldl_preserves step Allowed Inv hstep es
      (fun d hd => hall d (List.mem_cons_of_mem e hd))
      (step s e) (hstep s e (hall e (List.Mem.head es)) hs)

/-- General transitive-relation transport along `List.foldl` (shared across
potentials, non-creation of collisions, and residual monotonicity). -/
theorem foldl_rel {S E : Type} (step : S → E → S) (Allowed : E → Prop)
    (Rel : S → S → Prop) (hrefl : ∀ s, Rel s s)
    (htrans : ∀ a b c, Rel a b → Rel b c → Rel a c)
    (hstep : ∀ s e, Allowed e → Rel s (step s e)) :
    ∀ (es : List E), (∀ e ∈ es, Allowed e) → ∀ s, Rel s (es.foldl step s)
  | [], _, s => hrefl s
  | e :: es, hall, s =>
    htrans s (step s e) _
      (hstep s e (hall e (List.Mem.head es)))
      (foldl_rel step Allowed Rel hrefl htrans hstep es
        (fun d hd => hall d (List.mem_cons_of_mem e hd)) (step s e))

section Learner

variable {H A : Type} [DecidableEq A]

/-- A mistake of the learner: a witnessed collision of its report with the need. -/
def Mistake (T : Terms H A) (σ : Aleph H) (a b : H) : Prop :=
  Collision σ.report T.need a b

instance instDecidableMistake (T : Terms H A) (σ : Aleph H) (a b : H) :
    Decidable (Mistake T σ a b) :=
  instDecidableCollision σ.report T.need a b

omit [DecidableEq A] in
/-- On `<>` no mistake can occur: there is nothing to need. -/
theorem bare_world_no_mistake (T : Terms Bare A) (σ : Aleph Bare) (a b : Bare) :
    ¬ Mistake T σ a b :=
  nomatch a

omit [DecidableEq A] in
theorem addStructure_no_new_collision (T : Terms H A) (f : H → Bool) (σ : Aleph H)
    {x y : H} (h : Mistake T (addStructure f σ) x y) : Mistake T σ x y :=
  refine_no_new_collision h

omit [DecidableEq A] in
/-- Rule 1 enacted by rule 2: a separating added feature removes the collision. -/
theorem addStructure_separating_removes (T : Terms H A) (f : H → Bool) (σ : Aleph H)
    {a b : H} (hf : f a ≠ f b) : ¬ Mistake T (addStructure f σ) a b :=
  separating_feature_removes hf

/-- The learning step. A confirmation leaves the learner unchanged; a mistake
adds the separating lesson and retains the witness. -/
def learn (T : Terms H A) (σ : Aleph H) (e : H × H) : Aleph H :=
  if Mistake T σ e.1 e.2 then retain e (addStructure (T.lesson e.1 e.2) σ) else σ

/-- Run the learner over a supplied encounter stream. -/
def live (T : Terms H A) (σ : Aleph H) (es : List (H × H)) : Aleph H :=
  es.foldl (learn T) σ

theorem live_nil (T : Terms H A) (σ : Aleph H) : live T σ [] = σ := rfl

theorem live_preserves (T : Terms H A) (Allowed : H × H → Prop) (P : Aleph H → Prop)
    (hP : ∀ σ e, Allowed e → P σ → P (learn T σ e))
    (es : List (H × H)) (hes : ∀ e ∈ es, Allowed e) {σ : Aleph H} (h0 : P σ) :
    P (live T σ es) :=
  foldl_preserves (learn T) Allowed P hP es hes σ h0

theorem learn_confirmation (T : Terms H A) (σ : Aleph H) (e : H × H)
    (h : ¬ Mistake T σ e.1 e.2) : learn T σ e = σ := by
  unfold learn
  rw [if_neg h]

theorem learn_mistake (T : Terms H A) (σ : Aleph H) (e : H × H)
    (h : Mistake T σ e.1 e.2) :
    learn T σ e = retain e (addStructure (T.lesson e.1 e.2) σ) := by
  unfold learn
  rw [if_pos h]

/-- Canonical two-way splitter for `learn`: either confirmation (`¬ Mistake`
and no change) or mistake (`Mistake`, lesson + witness added, collision removed). -/
theorem learn_cases (T : Terms H A) (σ : Aleph H) (e : H × H) :
    (¬ Mistake T σ e.1 e.2 ∧ learn T σ e = σ) ∨
      (Mistake T σ e.1 e.2 ∧
        learn T σ e = retain e (addStructure (T.lesson e.1 e.2) σ) ∧
        ¬ Mistake T (learn T σ e) e.1 e.2) := by
  by_cases hm : Mistake T σ e.1 e.2
  · refine Or.inr ⟨hm, learn_mistake T σ e hm, ?_⟩
    rw [learn_mistake T σ e hm]
    exact addStructure_separating_removes T _ σ (T.separates e.1 e.2 hm.2)
  · exact Or.inl ⟨hm, learn_confirmation T σ e hm⟩

/-- Every step is either nothing, or rule 2 (add the lesson, retain the
witness) followed by rule 1 (the witnessed collision is gone). -/
theorem learn_two_rules (T : Terms H A) (σ : Aleph H) (e : H × H) :
    learn T σ e = σ ∨
      (Mistake T σ e.1 e.2 ∧
        learn T σ e = retain e (addStructure (T.lesson e.1 e.2) σ) ∧
        ¬ Mistake T (learn T σ e) e.1 e.2) :=
  (learn_cases T σ e).elim (fun h => Or.inl h.2) Or.inr

/-- Rule-tag projection of `learn_cases`: add the lesson, retain the witness
(both rule 2), and remove the witnessed collision (rule 1); empty on confirmation. -/
def steps (T : Terms H A) (σ : Aleph H) (e : H × H) : List Rule :=
  if Mistake T σ e.1 e.2 then [.addStructure, .addStructure, .removeObstruction] else []

/-- After a step, the encountered pair is not a mistake. -/
theorem learn_resolves (T : Terms H A) (σ : Aleph H) (e : H × H) :
    ¬ Mistake T (learn T σ e) e.1 e.2 := by
  rcases learn_cases T σ e with ⟨hm, he⟩ | ⟨_, _, hr⟩
  · rw [he]; exact hm
  · exact hr

/-- No label, no change. -/
theorem steps_nil_noop (T : Terms H A) (σ : Aleph H) (e : H × H)
    (h : steps T σ e = []) : learn T σ e = σ := by
  rcases learn_cases T σ e with ⟨_, he⟩ | ⟨hm, _, _⟩
  · exact he
  · unfold steps at h; rw [if_pos hm] at h; cases h

/-- The `addStructure` label is present exactly when one feature and one
ledger entry are added. -/
theorem steps_add_iff (T : Terms H A) (σ : Aleph H) (e : H × H) :
    Rule.addStructure ∈ steps T σ e ↔
      ((learn T σ e).features.length = σ.features.length + 1 ∧
        (learn T σ e).ledger.length = σ.ledger.length + 1) := by
  unfold steps
  rcases learn_cases T σ e with ⟨hm, he⟩ | ⟨hm, he, _⟩
  · rw [if_neg hm, he]
    exact ⟨(fun h => nomatch h), fun h => absurd h.1 (by omega)⟩
  · rw [if_pos hm, he]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => by decide⟩

/-- The `removeObstruction` label is present exactly when the encountered pair
was a collision before the step and is not one after it. -/
theorem steps_remove_iff (T : Terms H A) (σ : Aleph H) (e : H × H) :
    Rule.removeObstruction ∈ steps T σ e ↔
      (Mistake T σ e.1 e.2 ∧ ¬ Mistake T (learn T σ e) e.1 e.2) := by
  unfold steps
  rcases learn_cases T σ e with ⟨hm, _⟩ | ⟨hm, _, hr⟩
  · rw [if_neg hm]
    exact ⟨(fun h => nomatch h), fun h => absurd h.1 hm⟩
  · rw [if_pos hm]
    exact ⟨fun _ => ⟨hm, hr⟩, fun _ => by decide⟩

/-- A step never creates a mistake. -/
theorem learn_no_new_mistake (T : Terms H A) (σ : Aleph H) (e : H × H) {x y : H}
    (h : Mistake T (learn T σ e) x y) : Mistake T σ x y := by
  rcases learn_cases T σ e with ⟨_, he⟩ | ⟨_, he, _⟩
  · rw [he] at h; exact h
  · rw [he] at h; exact addStructure_no_new_collision T _ σ h

theorem live_no_new_mistake (T : Terms H A) (es : List (H × H)) :
    ∀ (σ : Aleph H) {x y : H}, Mistake T (live T σ es) x y → Mistake T σ x y :=
  fun σ _ _ =>
    foldl_rel (learn T) (fun _ => True)
      (fun a b => Mistake T b _ _ → Mistake T a _ _)
      (fun _ => id) (fun _ _ _ hab hbc h => hab (hbc h))
      (fun s e _ => learn_no_new_mistake T s e) es (fun _ _ => trivial) σ

/-- Every encountered pair is resolved at the end, and stays resolved. -/
theorem live_resolves (T : Terms H A) (es : List (H × H)) :
    ∀ (σ : Aleph H) (e : H × H), e ∈ es → ¬ Mistake T (live T σ es) e.1 e.2 := by
  induction es with
  | nil => intro _ _ he; nomatch he
  | cons d es ih =>
    intro σ e he
    cases he with
    | head => exact fun h => learn_resolves T σ d (live_no_new_mistake T es _ h)
    | tail _ h' => exact ih (learn T σ d) e h'

/-! ### Self-production and repair -/

/-- The features are exactly the lessons of the retained mistakes. -/
def SelfProduced (T : Terms H A) (σ : Aleph H) : Prop :=
  σ.features = σ.ledger.map (fun e => T.lesson e.1 e.2)

omit [DecidableEq A] in
theorem bare_selfProduced (T : Terms H A) : SelfProduced T (bare : Aleph H) := rfl

theorem learn_selfProduced (T : Terms H A) {σ : Aleph H} (h : SelfProduced T σ)
    (e : H × H) : SelfProduced T (learn T σ e) := by
  rcases learn_cases T σ e with ⟨_, he⟩ | ⟨_, he, _⟩
  · rw [he]; exact h
  · rw [he]
    show T.lesson e.1 e.2 :: σ.features = (e :: σ.ledger).map (fun e => T.lesson e.1 e.2)
    rw [List.map_cons, h]

theorem live_selfProduced (T : Terms H A) (es : List (H × H)) :
    ∀ {σ : Aleph H}, SelfProduced T σ → SelfProduced T (live T σ es) :=
  fun h => live_preserves T (fun _ => True) (SelfProduced T)
    (fun _ e _ hs => learn_selfProduced T hs e) es (fun _ _ => trivial) h

/-- Rebuild a learner from a ledger alone. -/
def rebuild (T : Terms H A) (ledger : List (H × H)) : Aleph H :=
  ⟨ledger.map (fun e => T.lesson e.1 e.2), ledger⟩

omit [DecidableEq A] in
theorem rebuild_of_selfProduced (T : Terms H A) {σ : Aleph H} (h : SelfProduced T σ) :
    rebuild T σ.ledger = σ := by
  obtain ⟨fs, led⟩ := σ
  change fs = led.map _ at h
  subst h
  rfl

/-- Self-maintenance: whatever damage leaves the ledger intact, rebuilding from
the retained mistakes returns the learner. -/
theorem repair_after_damage (T : Terms H A) (es : List (H × H))
    (damaged : Aleph H) (same : damaged.ledger = (live T bare es).ledger) :
    rebuild T damaged.ledger = live T bare es := by
  rw [same]
  exact rebuild_of_selfProduced T (live_selfProduced T es (bare_selfProduced T))

/-- Every retained entry is a witnessed irreflexive need difference, and is
resolved in the current learner. -/
def LedgerSound (T : Terms H A) (σ : Aleph H) : Prop :=
  ∀ e ∈ σ.ledger, T.need e.1 ≠ T.need e.2 ∧ ¬ Mistake T σ e.1 e.2

theorem learn_ledgerSound (T : Terms H A) {σ : Aleph H} (h : LedgerSound T σ)
    (e : H × H) : LedgerSound T (learn T σ e) := by
  rcases learn_cases T σ e with ⟨_, he⟩ | ⟨hm, he, hr⟩
  · rw [he]; exact h
  · intro d hd
    have hd' : d ∈ e :: σ.ledger := by rw [he] at hd; exact hd
    cases hd' with
    | head => exact ⟨hm.2, hr⟩
    | tail _ hold =>
      exact ⟨(h d hold).1, fun hl => (h d hold).2 (learn_no_new_mistake T σ e hl)⟩

theorem live_ledgerSound (T : Terms H A) (es : List (H × H)) :
    ∀ {σ : Aleph H}, LedgerSound T σ → LedgerSound T (live T σ es) :=
  fun h => live_preserves T (fun _ => True) (LedgerSound T)
    (fun _ e _ hs => learn_ledgerSound T hs e) es (fun _ _ => trivial) h

omit [DecidableEq A] in
theorem bare_ledgerSound (T : Terms H A) : LedgerSound T (bare : Aleph H) :=
  fun _ he => nomatch he

/-! ### S(n) crosswalk: lift, retraction, Old-Image Law -/

/-- Retraction one stage down: drop the latest lesson and its witness. At `<>`
it is refused (compare `SnCarrier.retractionDownMap` and its typed
`nonDescent` in `ANA-001-SN/lean4/SnCarrier.lean`). -/
def retract (σ : Aleph H) : Option (Aleph H) :=
  match σ.features, σ.ledger with
  | _ :: fs, _ :: led => some ⟨fs, led⟩
  | _, _ => none

omit [DecidableEq A] in
theorem retract_bare : retract (bare : Aleph H) = none := rfl

/-- A mistake lifts the learner one stage; the retraction returns it. -/
theorem retract_learn_mistake (T : Terms H A) (σ : Aleph H) (e : H × H)
    (h : Mistake T σ e.1 e.2) : retract (learn T σ e) = some σ := by
  rw [learn_mistake T σ e h]
  rfl

/-- Old-Image Law: after a lift, the old report is read back from the new one. -/
theorem old_report_readback (T : Terms H A) (σ : Aleph H) (e : H × H)
    (h : Mistake T σ e.1 e.2) (x : H) :
    ((learn T σ e).report x).tail = σ.report x := by
  rw [learn_mistake T σ e h]
  rfl

/-! ### MSS-N crosswalk: the four-gate obstruction shape -/

/-- The four-gate shape of `MssnObstruction.obstP` restated for the learner:
retained (in the ledger), protected (the needs differ), declared (the feature
list is the declared observation), and zero (the observation does not separate
the pair). -/
def RetainedObstruction (T : Terms H A) (σ : Aleph H) (a b : H) : Prop :=
  (a, b) ∈ σ.ledger ∧ T.need a ≠ T.need b ∧ σ.report a = σ.report b

omit [DecidableEq A] in
theorem retainedObstruction_iff (T : Terms H A) (σ : Aleph H) (a b : H) :
    RetainedObstruction T σ a b ↔ ((a, b) ∈ σ.ledger ∧ Mistake T σ a b) :=
  ⟨fun ⟨r, p, z⟩ => ⟨r, z, p⟩, fun ⟨r, z, p⟩ => ⟨r, p, z⟩⟩

omit [DecidableEq A] in
theorem ledgerSound_no_retained_obstruction (T : Terms H A) {σ : Aleph H}
    (h : LedgerSound T σ) (a b : H) : ¬ RetainedObstruction T σ a b :=
  fun ⟨r, p, z⟩ => (h (a, b) r).2 ⟨z, p⟩

/-- Along any run from `<>`, no retained pair is an active obstruction. -/
theorem live_no_retained_obstruction (T : Terms H A) (es : List (H × H)) (a b : H) :
    ¬ RetainedObstruction T (live T bare es) a b :=
  ledgerSound_no_retained_obstruction T (live_ledgerSound T es (bare_ledgerSound T)) a b

/-! ### The need-free pool lesson -/

omit [DecidableEq A] in
/-- Residual retention: if no pool feature separates a need-distinct pair,
any learner built from that pool keeps the pair as an obstruction. Adding
structure from the pool cannot remove it. -/
theorem pool_gap_retained (T : Terms H A) (pool : List (H → Bool)) (σ : Aleph H)
    (hσ : ∀ f ∈ σ.features, f ∈ pool) {a b : H}
    (gap : ∀ f ∈ pool, f a = f b) (hne : T.need a ≠ T.need b) : Mistake T σ a b :=
  ⟨readout_eq_of_agree (fun f hf => gap f (hσ f hf)), hne⟩

/-- A pool learner run from `<>` only ever holds pool features. -/
theorem ofPool_features_from_pool (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b) (es : List (H × H)) :
    ∀ f ∈ (live (Terms.ofPool need pool cover) bare es).features, f ∈ pool := by
  intro f hf
  have hs := live_selfProduced (Terms.ofPool need pool cover) es (bare_selfProduced _)
  have hl := live_ledgerSound (Terms.ofPool need pool cover) es (bare_ledgerSound _)
  unfold SelfProduced at hs
  rw [hs] at hf
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
  exact (poolLesson_sep (cover e.1 e.2 (hl e he).1)).1

/-- Cardinality of the learner's history advances only on mistakes. -/
theorem card_ledger_learn (T : Terms H A) (σ : Aleph H) (e : H × H) :
    Tally.card (learn T σ e).ledger =
      if Mistake T σ e.1 e.2 then Tally.next (Tally.card σ.ledger) else Tally.card σ.ledger := by
  rcases learn_cases T σ e with ⟨hm, he⟩ | ⟨hm, he, _⟩
  · rw [if_neg hm, he]
  · rw [if_pos hm, he]; rfl

/-! ### The oracle lesson does not repeat a need class -/

theorem byNeed_no_repeat_class (need : H → A) {σ : Aleph H}
    (hσ : SelfProduced (Terms.byNeed need) σ) {x y : H}
    (hm : Mistake (Terms.byNeed need) σ x y) :
    ∀ e ∈ σ.ledger, need x ≠ need e.1 := by
  intro e he hx
  have hf : (fun h => decide (need h = need e.1)) ∈ σ.features := by
    rw [hσ]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hxy := readout_mem_eq hf hm.1
  have hy : need y = need e.1 :=
    of_decide_eq_true (hxy.symm.trans (decide_eq_true hx))
  exact hm.2 (hx.trans hy.symm)

theorem learn_byNeed_nodup (need : H → A) {σ : Aleph H}
    (h : SelfProduced (Terms.byNeed need) σ ∧ (σ.ledger.map (fun e => need e.1)).Nodup)
    (d : H × H) :
    SelfProduced (Terms.byNeed need) (learn (Terms.byNeed need) σ d) ∧
      ((learn (Terms.byNeed need) σ d).ledger.map (fun e => need e.1)).Nodup := by
  refine ⟨learn_selfProduced _ h.1 d, ?_⟩
  rcases learn_cases (Terms.byNeed need) σ d with ⟨_, he⟩ | ⟨hm, he, _⟩
  · rw [he]; exact h.2
  · rw [he]
    show ((d :: σ.ledger).map (fun e => need e.1)).Nodup
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, h.2⟩
    obtain ⟨e, he', heq⟩ := List.mem_map.mp hmem
    exact byNeed_no_repeat_class need h.1 hm e he' heq.symm

theorem byNeed_ledger_nodup (need : H → A) (es : List (H × H)) :
    ((live (Terms.byNeed need) bare es).ledger.map (fun e => need e.1)).Nodup :=
  (live_preserves (Terms.byNeed need) (fun _ => True)
    (fun σ => SelfProduced (Terms.byNeed need) σ ∧ (σ.ledger.map (fun e => need e.1)).Nodup)
    (fun _ d _ h => learn_byNeed_nodup need h d)
    es (fun _ _ => trivial) ⟨bare_selfProduced _, List.nodup_nil⟩).2

end Learner

/-! ## 6. A finite listing: obstruction count and the mistake budget -/

section Finite

variable {H A : Type}

def pairsWith (V W : List H) : List (H × H) :=
  V.foldr (fun a acc => W.map (fun b => (a, b)) ++ acc) []

theorem pairsWith_cons (v : H) (vs W : List H) :
    pairsWith (v :: vs) W = W.map (fun b => (v, b)) ++ pairsWith vs W := rfl

theorem mem_pairsWith {V W : List H} {a b : H} (ha : a ∈ V) (hb : b ∈ W) :
    (a, b) ∈ pairsWith V W := by
  induction V with
  | nil => nomatch ha
  | cons v vs ih =>
    rw [pairsWith_cons]
    cases ha with
    | head => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b, hb, rfl⟩))
    | tail _ h => exact List.mem_append.mpr (Or.inr (ih h))

theorem filter_length_le {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, q x = true → p x = true) →
      (l.filter q).length ≤ (l.filter p).length
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have ih := filter_length_le p q xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx : q x = true → p x = true := h x (List.Mem.head xs)
    cases hq : q x with
    | false =>
      cases hp : p x with
      | false => simp only [List.filter_cons, hq, hp]; exact ih
      | true => simp only [List.filter_cons, hq, hp]; simp; omega
    | true =>
      have hpx : p x = true := hx hq
      simp only [List.filter_cons, hq, hpx]; simp; omega

theorem filter_length_lt {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, q x = true → p x = true) →
      (∃ x ∈ l, p x = true ∧ q x = false) →
      (l.filter q).length < (l.filter p).length
  | [], _, ⟨_, hx, _⟩ => nomatch hx
  | x :: xs, h, ⟨y, hy, hpy, hqy⟩ => by
    have hle := filter_length_le p q xs (fun z hz => h z (List.mem_cons_of_mem x hz))
    have hx : q x = true → p x = true := h x (List.Mem.head xs)
    cases hy with
    | head =>
      simp only [List.filter_cons, hpy, hqy]; simp; omega
    | tail _ hy' =>
      have hlt := filter_length_lt p q xs (fun z hz => h z (List.mem_cons_of_mem x hz))
        ⟨y, hy', hpy, hqy⟩
      cases hq : q x with
      | false =>
        cases hp : p x with
        | false => simp only [List.filter_cons, hq, hp]; exact hlt
        | true => simp only [List.filter_cons, hq, hp]; simp; omega
      | true =>
        have hpx : p x = true := hx hq
        simp only [List.filter_cons, hq, hpx]; simp; omega

theorem length_pos_of_mem_filter {α : Type} (p : α → Bool) {l : List α} {x : α}
    (hx : x ∈ l) (hp : p x = true) : 0 < (l.filter p).length :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, hp⟩)

/-- Predicate-parameterized pair census over `W × W` (shared by `obstructions`
in §6 and `gaps` in §11). -/
def pairCensus (rel : H → H → Prop) [∀ a b, Decidable (rel a b)] (W : List H) : Nat :=
  ((pairsWith W W).filter (fun e => decide (rel e.1 e.2))).length

theorem pairCensus_le (rel₁ rel₂ : H → H → Prop)
    [∀ a b, Decidable (rel₁ a b)] [∀ a b, Decidable (rel₂ a b)] (W : List H)
    (himp : ∀ a b, rel₂ a b → rel₁ a b) :
    pairCensus rel₂ W ≤ pairCensus rel₁ W :=
  filter_length_le _ _ _ (fun _ _ hq => decide_eq_true (himp _ _ (of_decide_eq_true hq)))

theorem pairCensus_lt (rel₁ rel₂ : H → H → Prop)
    [∀ a b, Decidable (rel₁ a b)] [∀ a b, Decidable (rel₂ a b)] (W : List H)
    (himp : ∀ a b, rel₂ a b → rel₁ a b)
    {e : H × H} (hW : e.1 ∈ W ∧ e.2 ∈ W) (h1 : rel₁ e.1 e.2) (h2 : ¬ rel₂ e.1 e.2) :
    pairCensus rel₂ W < pairCensus rel₁ W :=
  filter_length_lt _ _ _
    (fun _ _ hq => decide_eq_true (himp _ _ (of_decide_eq_true hq)))
    ⟨e, mem_pairsWith hW.1 hW.2, decide_eq_true h1, decide_eq_false h2⟩

theorem pairCensus_pos (rel : H → H → Prop) [∀ a b, Decidable (rel a b)]
    (W : List H) (e : H × H) (hW : e.1 ∈ W ∧ e.2 ∈ W) (he : rel e.1 e.2) :
    0 < pairCensus rel W := by
  unfold pairCensus
  exact length_pos_of_mem_filter (fun d => decide (rel d.1 d.2))
    (mem_pairsWith hW.1 hW.2) (decide_eq_true he)

variable [DecidableEq A]

/-- Active obstruction count relative to supplied `T.need` on finite listing `W`
(compare `activeObstructions` versus `cumulativeHistory` in
`ANA-001-SN/lean4/SnCarrier.lean`). -/
def obstructions (T : Terms H A) (W : List H) (σ : Aleph H) : Nat :=
  pairCensus (Mistake T σ) W

theorem obstructions_learn_le (T : Terms H A) (W : List H) (σ : Aleph H) (e : H × H) :
    obstructions T W (learn T σ e) ≤ obstructions T W σ :=
  pairCensus_le (Mistake T σ) (Mistake T (learn T σ e)) W
    (fun _ _ => learn_no_new_mistake T σ e)

theorem obstructions_learn_lt (T : Terms H A) (W : List H) (σ : Aleph H) (e : H × H)
    (hW : e.1 ∈ W ∧ e.2 ∈ W) (hm : Mistake T σ e.1 e.2) :
    obstructions T W (learn T σ e) < obstructions T W σ :=
  pairCensus_lt (Mistake T σ) (Mistake T (learn T σ e)) W
    (fun _ _ => learn_no_new_mistake T σ e) hW hm (learn_resolves T σ e)

/-- Ledger length plus active obstructions does not increase in one step. -/
theorem learn_potential (T : Terms H A) (W : List H) (σ : Aleph H) (e : H × H)
    (hW : e.1 ∈ W ∧ e.2 ∈ W) :
    (learn T σ e).ledger.length + obstructions T W (learn T σ e) ≤
      σ.ledger.length + obstructions T W σ := by
  rcases learn_cases T σ e with ⟨_, he⟩ | ⟨hm, he, _⟩
  · rw [he]; exact Nat.le_refl _
  · have hlt := obstructions_learn_lt T W σ e hW hm
    have hl : (learn T σ e).ledger.length = σ.ledger.length + 1 := by rw [he]; rfl
    omega

theorem live_potential (T : Terms H A) (W : List H) (es : List (H × H))
    (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    ∀ σ : Aleph H, (live T σ es).ledger.length + obstructions T W (live T σ es) ≤
      σ.ledger.length + obstructions T W σ :=
  foldl_rel (learn T) (fun e => e.1 ∈ W ∧ e.2 ∈ W)
    (fun a b => b.ledger.length + obstructions T W b ≤ a.ledger.length + obstructions T W a)
    (fun _ => Nat.le_refl _) (fun _ _ _ hab hbc => Nat.le_trans hbc hab)
    (fun s e he => learn_potential T W s e he) es hes

/-- The mistake budget (relative to supplied `T.need` and listing `W`): the
learner retains at most as many mistakes as there were obstructions at `<>`. -/
theorem mistake_budget (T : Terms H A) (W : List H) (es : List (H × H))
    (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    (live T bare es).ledger.length ≤ obstructions T W bare := by
  have h := live_potential T W es hes bare
  have h0 : (bare : Aleph H).ledger.length = 0 := rfl
  omega

/-- The learner adds structure only under positive active pressure, and the
addition resolves the witnessed pair (compare
`MssnObstruction.candidateLiftCondition`, which asks for positive pressure and
a resolving edit). -/
theorem lift_only_under_pressure (T : Terms H A) (W : List H) (σ : Aleph H) (e : H × H)
    (hW : e.1 ∈ W ∧ e.2 ∈ W) (hl : learn T σ e ≠ σ) :
    0 < obstructions T W σ ∧ ¬ Mistake T (learn T σ e) e.1 e.2 := by
  have hm : Mistake T σ e.1 e.2 :=
    Decidable.byContradiction (fun hn => hl (learn_confirmation T σ e hn))
  exact ⟨pairCensus_pos (Mistake T σ) W e hW hm, learn_resolves T σ e⟩

/-- A complete curriculum leaves a learner whose report decodes the need. -/
theorem complete_curriculum_decodes (T : Terms H A) (W : List H) (hW : ∀ h, h ∈ W)
    (fallback : A) (es : List (H × H)) (hes : ∀ a b, (a, b) ∈ es) (σ : Aleph H) :
    ∃ decode : List Bool → A, ∀ x, decode ((live T σ es).report x) = T.need x :=
  (decoder_iff_no_collision W hW _ T.need fallback).mpr
    (fun a b => live_resolves T es σ (a, b) (hes a b))

/-! ## 7. The acting learner: answers, wrong answers, and practice -/

/-- The learner consults its listing: the first listed occasion with the same report. -/
def consult (W : List H) (σ : Aleph H) (x : H) : Option H :=
  lookupByReport id σ.report W (σ.report x)

/-- Its answer, read off the consulted occasion. `none` is a typed refusal. -/
def answer (T : Terms H A) (W : List H) (σ : Aleph H) (x : H) : Option A :=
  (consult W σ x).map T.need

/-- Act on an occasion: when corrected, learn from the pair (consulted, actual). -/
def act (T : Terms H A) (W : List H) (σ : Aleph H) (x : H) : Aleph H :=
  match consult W σ x with
  | some h => learn T σ (h, x)
  | none => σ

theorem consult_some (W : List H) (σ : Aleph H) {x : H} (hx : x ∈ W) :
    ∃ h, consult W σ x = some h :=
  lookupByReport_some_of_mem (proj := id) (report := σ.report) hx

theorem consult_spec {W : List H} {σ : Aleph H} {x h : H} (hc : consult W σ x = some h) :
    σ.report h = σ.report x ∧ h ∈ W :=
  ⟨(lookupByReport_spec hc).2, (lookupByReport_spec hc).1⟩

omit [DecidableEq A] in
/-- A wrong answer is a witnessed collision between the learner's own memory
item and the occasion it answered. -/
theorem wrong_answer_is_mistake (T : Terms H A) (W : List H) (σ : Aleph H) {x : H}
    (hx : x ∈ W) (hwrong : answer T W σ x ≠ some (T.need x)) :
    ∃ h, consult W σ x = some h ∧ Mistake T σ h x := by
  obtain ⟨h, hc⟩ := consult_some W σ hx
  refine ⟨h, hc, (consult_spec hc).1, ?_⟩
  intro hn
  apply hwrong
  unfold answer
  rw [hc]
  exact congrArg some hn

theorem right_answer_act_noop (T : Terms H A) (W : List H) (σ : Aleph H) {x : H}
    (hright : answer T W σ x = some (T.need x)) : act T W σ x = σ := by
  unfold act
  unfold answer at hright
  cases hc : consult W σ x with
  | none => rfl
  | some h =>
    rw [hc] at hright
    have hn : T.need h = T.need x := Option.some.inj hright
    exact learn_confirmation T σ (h, x) (fun hm => hm.2 hn)

theorem act_improves_on_wrong (T : Terms H A) (W : List H) (σ : Aleph H) {x : H}
    (hx : x ∈ W) (hwrong : answer T W σ x ≠ some (T.need x)) :
    obstructions T W (act T W σ x) < obstructions T W σ := by
  obtain ⟨h, hc, hm⟩ := wrong_answer_is_mistake T W σ hx hwrong
  unfold act
  rw [hc]
  exact obstructions_learn_lt T W σ (h, x) ⟨(consult_spec hc).2, hx⟩ hm

/-- From one state, acting on a wrong answer leaves strictly fewer obstructions
than acting on a right answer. -/
theorem mistake_teaches_more (T : Terms H A) (W : List H) (σ : Aleph H) {x x' : H}
    (hx : x ∈ W) (hwrong : answer T W σ x ≠ some (T.need x))
    (hright : answer T W σ x' = some (T.need x')) :
    obstructions T W (act T W σ x) < obstructions T W (act T W σ x') := by
  rw [right_answer_act_noop T W σ hright]
  exact act_improves_on_wrong T W σ hx hwrong

/-- With no active obstruction, every listed answer is right. -/
theorem all_right_of_no_obstruction (T : Terms H A) (W : List H) (σ : Aleph H)
    (h0 : obstructions T W σ = 0) {x : H} (hx : x ∈ W) :
    answer T W σ x = some (T.need x) := by
  refine Decidable.byContradiction (fun hwrong => ?_)
  obtain ⟨h, hc, hm⟩ := wrong_answer_is_mistake T W σ hx hwrong
  have hpos := pairCensus_pos (Mistake T σ) W (h, x) ⟨(consult_spec hc).2, hx⟩ hm
  unfold obstructions at h0
  omega

theorem act_selfProduced (T : Terms H A) (W : List H) {σ : Aleph H}
    (h : SelfProduced T σ) (x : H) : SelfProduced T (act T W σ x) := by
  unfold act
  cases consult W σ x with
  | none => exact h
  | some y => exact learn_selfProduced T h (y, x)

/-- Practice over a supplied stream of occasions. -/
def practice (T : Terms H A) (W : List H) : Aleph H → List H → Aleph H
  | σ, [] => σ
  | σ, x :: xs => practice T W (act T W σ x) xs

/-- Count the wrong answers given during practice. -/
def practiceWrongs (T : Terms H A) (W : List H) : Aleph H → List H → Nat
  | _, [] => 0
  | σ, x :: xs =>
    (if answer T W σ x = some (T.need x) then 0 else 1) +
      practiceWrongs T W (act T W σ x) xs

/-- Mistake-bounded practice (relative to supplied `T.need` and listing `W`):
the learner gives at most as many wrong answers as there were obstructions when
practice began. -/
theorem wrongs_le_obstructions (T : Terms H A) (W : List H) (xs : List H)
    (hxs : ∀ x ∈ xs, x ∈ W) :
    ∀ σ : Aleph H, practiceWrongs T W σ xs ≤ obstructions T W σ := by
  induction xs with
  | nil => intro σ; exact Nat.zero_le _
  | cons x xs ih =>
    intro σ
    have hx : x ∈ W := hxs x (List.Mem.head xs)
    have ih' := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)) (act T W σ x)
    show (if answer T W σ x = some (T.need x) then 0 else 1) +
      practiceWrongs T W (act T W σ x) xs ≤ obstructions T W σ
    by_cases hr : answer T W σ x = some (T.need x)
    · rw [if_pos hr]
      have he := right_answer_act_noop T W σ hr
      rw [he] at ih' ⊢
      omega
    · rw [if_neg hr]
      have hlt := act_improves_on_wrong T W σ hx hr
      omega

end Finite

/-! ## 8. Receipts on a four-occasion world

Occasions `Fin 4`, need = parity. The receipts record what was checked by
kernel evaluation (`decide`). The oracle lesson spends one mistake, the
need-free pool lesson two, and the memorizing lesson three. Both end with zero active obstructions while
the ledger stays non-empty (the active count and the cumulative ledger are
independent, as in `SnTheorems.dual_ledger_independence_at_stage_4`). -/

section Receipts

/-- Agent execution mode recorded in the unified `RunReceipt` schema. -/
inductive AgentMode where
  | listingConsult
  | memoryOnly
  deriving DecidableEq, Repr

/-- Unified receipt schema across §8 (`listingConsult`) and §12 (`memoryOnly`). -/
structure RunReceipt where
  mode : AgentMode
  occasions : Nat
  wrongs : Nat
  refusals : Nat
  mistakesRetained : Nat
  obstructionsBefore : Nat
  obstructionsAfter : Nat
  deriving DecidableEq, Repr

/-- The record of what was checked against the terms (§7 listing-consult mode). -/
structure Receipt where
  occasions : Nat
  wrongAnswers : Nat
  mistakesRetained : Nat
  obstructionsBefore : Nat
  obstructionsAfter : Nat
  deriving DecidableEq, Repr

def Receipt.toRunReceipt (r : Receipt) : RunReceipt :=
  ⟨.listingConsult, r.occasions, r.wrongAnswers, 0,
    r.mistakesRetained, r.obstructionsBefore, r.obstructionsAfter⟩

def world4 : List (Fin 4) := [0, 1, 2, 3]

theorem world4_complete : ∀ h : Fin 4, h ∈ world4 := by decide

def parity (h : Fin 4) : Nat := h.val % 2

def practiceReceipt (T : Terms (Fin 4) Nat) (xs : List (Fin 4)) : Receipt :=
  ⟨xs.length, practiceWrongs T world4 bare xs,
    (practice T world4 bare xs).ledger.length,
    obstructions T world4 bare, obstructions T world4 (practice T world4 bare xs)⟩

def twoPasses : List (Fin 4) := world4 ++ world4

theorem receipt_byNeed :
    practiceReceipt (Terms.byNeed parity) twoPasses = ⟨8, 1, 1, 8, 0⟩ := by
  decide

theorem receipt_byIdentity :
    practiceReceipt (Terms.byIdentity parity) twoPasses = ⟨8, 3, 3, 8, 0⟩ := by
  decide

/-- A two-feature pool: "is zero" and "is odd". Its first separator for the
pair `(0, 1)` is "is zero", which does not follow parity. -/
def isZero (h : Fin 4) : Bool := decide (h.val = 0)

def isOdd (h : Fin 4) : Bool := decide (h.val % 2 = 1)

def pool4 : List (Fin 4 → Bool) := [isZero, isOdd]

theorem pool4_covers : ∀ a b : Fin 4, parity a ≠ parity b → ∃ f ∈ pool4, f a ≠ f b := by
  decide

theorem receipt_pool :
    practiceReceipt (Terms.ofPool parity pool4 pool4_covers) twoPasses = ⟨8, 2, 2, 8, 0⟩ := by
  decide

theorem receipt_all_right_after_practice :
    ∀ x ∈ world4,
      answer (Terms.byNeed parity) world4 (practice (Terms.byNeed parity) world4 bare twoPasses) x =
        some (parity x) := by
  decide

end Receipts

/-! ## 9. The remembering agent: replies from its own memory only

The acting learner of §7 reads `T.need` of any listed occasion it consults.
The agent below replies only from its own memory: the occasions it has met,
each with the correction it received. Its reply takes no need and no listing
as input (`reply`). After the reply, the correction of the present occasion
(`T.need x`) is read; no other occasion's need is read
(`meet_reads_need_only_here`). An empty recall is a typed refusal, counted
apart from wrong replies. -/

section Memory

variable {H A : Type}

/-- The acting learner with its own memory of met and corrected occasions. -/
structure Agent (H A : Type) where
  self : Aleph H
  memory : List (H × A)

/-- The agent at `<>`: no feature, no retained mistake, no memory. -/
def Agent.start : Agent H A := ⟨bare, []⟩

/-- Recall the most recently remembered occasion whose current report matches. -/
def recall (σ : Aleph H) (mem : List (H × A)) (x : H) : Option (H × A) :=
  lookupByReport Prod.fst σ.report mem (σ.report x)

/-- The reply is a remembered correction; `none` is a typed refusal. Its inputs
are the agent and the occasion only. -/
def reply (s : Agent H A) (x : H) : Option A :=
  (recall s.self s.memory x).map Prod.snd

/-- One refusal is counted when the recall is empty. -/
def refusedAt (s : Agent H A) (x : H) : Nat :=
  match reply s x with
  | some _ => 0
  | none => 1

theorem recall_spec {σ : Aleph H} {mem : List (H × A)} {x : H} {m : H × A}
    (h : recall σ mem x = some m) : m ∈ mem ∧ σ.report m.1 = σ.report x :=
  lookupByReport_spec h

theorem recall_none {σ : Aleph H} {mem : List (H × A)} {x : H}
    (h : recall σ mem x = none) : ∀ m ∈ mem, σ.report m.1 ≠ σ.report x :=
  lookupByReport_none h

/-- Every reply is a remembered correction of an occasion with the same report. -/
theorem reply_from_memory {s : Agent H A} {x : H} {a : A} (h : reply s x = some a) :
    ∃ m ∈ s.memory, m.2 = a ∧ s.self.report m.1 = s.self.report x := by
  unfold reply at h
  cases hr : recall s.self s.memory x with
  | none => rw [hr] at h; cases h
  | some m =>
    rw [hr] at h
    obtain ⟨hm, hrep⟩ := recall_spec hr
    exact ⟨m, hm, Option.some.inj h, hrep⟩

/-- A remembered occasion is never refused. -/
theorem reply_ne_none_of_mem {s : Agent H A} {x : H} {a : A} (h : (x, a) ∈ s.memory) :
    reply s x ≠ none := by
  intro hn
  unfold reply at hn
  cases hr : recall s.self s.memory x with
  | none => exact recall_none hr (x, a) h rfl
  | some m => rw [hr] at hn; cases hn

/-- Every memory item lies on the listing and carries the correction it received. -/
def MemSound (T : Terms H A) (W : List H) (mem : List (H × A)) : Prop :=
  ∀ m ∈ mem, m.1 ∈ W ∧ m.2 = T.need m.1

theorem memSound_start (T : Terms H A) (W : List H) :
    MemSound T W (Agent.start : Agent H A).memory :=
  fun _ h => nomatch h

variable [DecidableEq A]

/-- Meet an occasion, reply, then receive its correction `T.need x`.
* refusal: remember the occasion (rule 2 on memory);
* right reply: nothing changes;
* wrong reply from memory item `m`: add the lesson for `(m.1, x)`, retain that
  witness, and remember the occasion (rule 2); the witnessed collision is then
  gone (rule 1). -/
def meet (T : Terms H A) (s : Agent H A) (x : H) : Agent H A :=
  match recall s.self s.memory x with
  | none => ⟨s.self, (x, T.need x) :: s.memory⟩
  | some m =>
    if m.2 = T.need x then s
    else ⟨retain (m.1, x) (addStructure (T.lesson m.1 x) s.self), (x, T.need x) :: s.memory⟩

/-- `meet` reads the terms only through the lesson former and the need of the
present occasion: two terms that agree there give the same step, whatever
their needs at every other occasion. -/
theorem meet_reads_need_only_here (T T' : Terms H A) (s : Agent H A) (x : H)
    (hl : T.lesson = T'.lesson) (hx : T.need x = T'.need x) :
    meet T s x = meet T' s x := by
  unfold meet
  rw [hl, hx]

/-- One wrong reply is counted when the remembered correction differs from
the correction received. -/
def wrongAt (T : Terms H A) (s : Agent H A) (x : H) : Nat :=
  match reply s x with
  | some a => if a = T.need x then 0 else 1
  | none => 0

theorem meet_refusal (T : Terms H A) (s : Agent H A) {x : H} (h : reply s x = none) :
    meet T s x = ⟨s.self, (x, T.need x) :: s.memory⟩ := by
  unfold reply at h
  unfold meet
  cases hr : recall s.self s.memory x with
  | none => rfl
  | some m => rw [hr] at h; cases h

/-- The three cases of a step on a sound memory. A wrong reply is a witnessed
collision between a remembered occasion and the present one, and the step is
then exactly one learning step on that pair. -/
theorem meet_cases (T : Terms H A) (W : List H) (s : Agent H A) (x : H)
    (hs : MemSound T W s.memory) :
    (reply s x = none ∧ meet T s x = ⟨s.self, (x, T.need x) :: s.memory⟩) ∨
    (reply s x = some (T.need x) ∧ meet T s x = s) ∨
    (∃ m : H × A, reply s x = some m.2 ∧ m.2 ≠ T.need x ∧ m.1 ∈ W ∧
      Mistake T s.self m.1 x ∧
      meet T s x = ⟨learn T s.self (m.1, x), (x, T.need x) :: s.memory⟩) := by
  unfold reply meet
  cases hr : recall s.self s.memory x with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some m =>
    obtain ⟨hm, hrep⟩ := recall_spec hr
    by_cases he : m.2 = T.need x
    · refine Or.inr (Or.inl ⟨congrArg some he, ?_⟩)
      show (if m.2 = T.need x then s else _) = s
      rw [if_pos he]
    · have hmis : Mistake T s.self m.1 x := ⟨hrep, fun hn => he ((hs m hm).2.trans hn)⟩
      refine Or.inr (Or.inr ⟨m, rfl, he, (hs m hm).1, hmis, ?_⟩)
      show (if m.2 = T.need x then s else _) = _
      rw [if_neg he, learn_mistake T s.self (m.1, x) hmis]

theorem meet_right (T : Terms H A) (W : List H) (s : Agent H A) {x : H}
    (hs : MemSound T W s.memory) (h : reply s x = some (T.need x)) : meet T s x = s := by
  rcases meet_cases T W s x hs with ⟨hr, _⟩ | ⟨_, he⟩ | ⟨m, hr, hne, _⟩
  · rw [hr] at h; cases h
  · exact he
  · rw [hr] at h; exact absurd (Option.some.inj h) hne

/-- One step: memory stays sound, the ledger grows by exactly the wrong-reply
count, and each wrong reply costs at least one active obstruction. -/
theorem meet_step (T : Terms H A) (W : List H) (s : Agent H A) {x : H}
    (hs : MemSound T W s.memory) (hx : x ∈ W) :
    MemSound T W (meet T s x).memory ∧
    (meet T s x).self.ledger.length = s.self.ledger.length + wrongAt T s x ∧
    wrongAt T s x + obstructions T W (meet T s x).self ≤ obstructions T W s.self := by
  have hcons : MemSound T W ((x, T.need x) :: s.memory) := by
    intro m hm
    cases hm with
    | head => exact ⟨hx, rfl⟩
    | tail _ h => exact hs m h
  rcases meet_cases T W s x hs with ⟨hr, he⟩ | ⟨hr, he⟩ | ⟨m, hr, hne, hmW, hmis, he⟩
  · have hw : wrongAt T s x = 0 := by simp [wrongAt, hr]
    rw [he, hw]
    exact ⟨hcons, rfl, (Nat.le_of_eq (Nat.zero_add _))⟩
  · have hw : wrongAt T s x = 0 := by simp [wrongAt, hr]
    rw [he, hw]
    exact ⟨hs, rfl, (Nat.le_of_eq (Nat.zero_add _))⟩
  · have hw : wrongAt T s x = 1 := by simp [wrongAt, hr, hne]
    rw [he, hw]
    refine ⟨hcons, ?_, ?_⟩
    · show (learn T s.self (m.1, x)).ledger.length = _
      rw [learn_mistake T s.self (m.1, x) hmis]
      rfl
    · have hlt := obstructions_learn_lt T W s.self (m.1, x) ⟨hmW, hx⟩ hmis
      show 1 + obstructions T W (learn T s.self (m.1, x)) ≤ _
      omega

/-- From one state, a wrong reply leaves strictly fewer active obstructions
than a right reply, and a refusal leaves the features and ledger unchanged. -/
theorem wrong_reply_teaches_more (T : Terms H A) (W : List H) (s : Agent H A) {x x' y : H}
    (hs : MemSound T W s.memory) (hx : x ∈ W) (hwrong : wrongAt T s x = 1)
    (hright : reply s x' = some (T.need x')) (hrefuse : reply s y = none) :
    obstructions T W (meet T s x).self < obstructions T W (meet T s x').self ∧
      (meet T s y).self = s.self := by
  refine ⟨?_, by rw [meet_refusal T s hrefuse]⟩
  rw [meet_right T W s hs hright]
  have h := (meet_step T W s hs hx).2.2
  omega

/-- Practice from the agent's own memory over a supplied stream of occasions. -/
def drill (T : Terms H A) (s : Agent H A) (xs : List H) : Agent H A :=
  xs.foldl (meet T) s

def drillWrongs (T : Terms H A) : Agent H A → List H → Nat
  | _, [] => 0
  | s, x :: xs => wrongAt T s x + drillWrongs T (meet T s x) xs

def drillRefusals (T : Terms H A) : Agent H A → List H → Nat
  | _, [] => 0
  | s, x :: xs => refusedAt s x + drillRefusals T (meet T s x) xs

/-- Mistake-bounded practice from memory (relative to supplied `T.need` and
listing `W`): the ledger grows by exactly the number of wrong replies, and
wrong replies plus remaining obstructions never exceed the obstructions present
when practice began. -/
theorem drill_sound (T : Terms H A) (W : List H) (xs : List H) (hxs : ∀ x ∈ xs, x ∈ W) :
    ∀ s : Agent H A, MemSound T W s.memory →
      MemSound T W (drill T s xs).memory ∧
      (drill T s xs).self.ledger.length = s.self.ledger.length + drillWrongs T s xs ∧
      drillWrongs T s xs + obstructions T W (drill T s xs).self ≤ obstructions T W s.self := by
  induction xs with
  | nil => intro s hs; exact ⟨hs, rfl, (Nat.le_of_eq (Nat.zero_add _))⟩
  | cons x xs ih =>
    intro s hs
    have hx : x ∈ W := hxs x (List.Mem.head xs)
    obtain ⟨h1, h2, h3⟩ := meet_step T W s hs hx
    obtain ⟨k1, k2, k3⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)) (meet T s x) h1
    refine ⟨k1, ?_, ?_⟩
    · show (drill T (meet T s x) xs).self.ledger.length =
        s.self.ledger.length + (wrongAt T s x + drillWrongs T (meet T s x) xs)
      omega
    · show wrongAt T s x + drillWrongs T (meet T s x) xs +
        obstructions T W (drill T (meet T s x) xs).self ≤ _
      omega

/-- Any property of the features and ledger kept by every learning step on
listed pairs is kept along practice from memory (via `foldl_preserves`). -/
theorem drill_preserves (T : Terms H A) (W : List H) (P : Aleph H → Prop)
    (hP : ∀ σ e, e.1 ∈ W → e.2 ∈ W → P σ → P (learn T σ e))
    (xs : List H) (hxs : ∀ x ∈ xs, x ∈ W) :
    ∀ s : Agent H A, MemSound T W s.memory → P s.self → P (drill T s xs).self := by
  intro s hs h0
  exact (foldl_preserves (meet T) (· ∈ W)
    (fun st => MemSound T W st.memory ∧ P st.self)
    (fun st x hx ⟨hm, hp⟩ => by
      refine ⟨(meet_step T W st hm hx).1, ?_⟩
      rcases meet_cases T W st x hm with ⟨_, he⟩ | ⟨_, he⟩ | ⟨m, _, _, hmW, _, he⟩
      · rw [he]; exact hp
      · rw [he]; exact hp
      · rw [he]; exact hP st.self (m.1, x) hmW hx hp)
    xs hxs s ⟨hs, h0⟩).2

/-! ### Refusals are bounded by the unremembered occasions -/

variable [DecidableEq H]

/-- Listed occasions not yet remembered. -/
def unmet (W : List H) (mem : List (H × A)) : Nat :=
  (W.filter (fun h => !(mem.any (fun m => decide (m.1 = h))))).length

omit [DecidableEq A] in
theorem unmet_nil (W : List H) : unmet W ([] : List (H × A)) = W.length := by
  simp [unmet]

omit [DecidableEq A] in
theorem unmet_cons_le (W : List H) (mem : List (H × A)) (y : H × A) :
    unmet W (y :: mem) ≤ unmet W mem :=
  filter_length_le _ _ W (fun h _ hq => by
    simp only [List.any_cons, Bool.not_or, Bool.and_eq_true] at hq
    exact hq.2)

theorem meet_refusal_step (T : Terms H A) (W : List H) (s : Agent H A) {x : H} (hx : x ∈ W) :
    refusedAt s x + unmet W (meet T s x).memory ≤ unmet W s.memory := by
  unfold refusedAt reply meet
  cases hr : recall s.self s.memory x with
  | none =>
    show 1 + unmet W ((x, T.need x) :: s.memory) ≤ unmet W s.memory
    have hnot : s.memory.any (fun m => decide (m.1 = x)) = false := by
      rw [List.any_eq_false]
      intro m hm hmx
      have hmx' : m.1 = x := of_decide_eq_true hmx
      exact recall_none hr m hm (by rw [hmx'])
    have hlt : unmet W ((x, T.need x) :: s.memory) < unmet W s.memory := by
      unfold unmet
      refine filter_length_lt _ _ W ?_ ⟨x, hx, ?_, ?_⟩
      · intro h _ hq
        simp only [List.any_cons, Bool.not_or, Bool.and_eq_true] at hq
        exact hq.2
      · simp only [hnot, Bool.not_false]
      · simp
    omega
  | some m =>
    show 0 + unmet W (if m.2 = T.need x then s else _).memory ≤ unmet W s.memory
    by_cases he : m.2 = T.need x
    · rw [if_pos he]; omega
    · rw [if_neg he]
      have := unmet_cons_le W s.memory (x, T.need x)
      show 0 + unmet W ((x, T.need x) :: s.memory) ≤ _
      omega

theorem drill_refusals_le (T : Terms H A) (W : List H) (xs : List H) (hxs : ∀ x ∈ xs, x ∈ W) :
    ∀ s : Agent H A, drillRefusals T s xs + unmet W (drill T s xs).memory ≤ unmet W s.memory := by
  induction xs with
  | nil => intro s; exact (Nat.le_of_eq (Nat.zero_add _))
  | cons x xs ih =>
    intro s
    have h1 := meet_refusal_step T W s (hxs x (List.Mem.head xs))
    have h2 := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)) (meet T s x)
    show refusedAt s x + drillRefusals T (meet T s x) xs + unmet W (drill T (meet T s x) xs).memory ≤ _
    omega

/-! ### The autopoietic bundle -/

/-- **Autopoietic run from `<>`**, in the bounded sense of this file. For the
remembering agent started at `<>` and practised on any supplied stream of
listed occasions:

* self-production: its features are exactly the lessons of its own retained
  mistakes (`SelfProduced`);
* self-maintenance: any damage that leaves the ledger intact is repaired by
  rebuilding from that ledger;
* no retained pair is an active obstruction (the MSS-N four-gate shape);
* self-improvement from mistakes: the ledger length equals the number of wrong
  replies, and wrong replies plus remaining obstructions are at most the
  obstructions at `<>`, so each wrong reply removes at least one obstruction;
* refusals are at most the number of listed occasions, and memory stays sound.

What this supports: the update rule of `meet` has these closure properties on
supplied finite data. What it does not support: that the agent produces its
own need, listing, encounter stream or lesson former (all are terms here); any
claim about real agents or language models; or a definition of autopoiesis
beyond the conjunction stated. -/
theorem aleph_autopoietic (T : Terms H A) (W : List H) (xs : List H)
    (hxs : ∀ x ∈ xs, x ∈ W) :
    SelfProduced T (drill T Agent.start xs).self ∧
    (∀ damaged : Aleph H, damaged.ledger = (drill T Agent.start xs).self.ledger →
        rebuild T damaged.ledger = (drill T Agent.start xs).self) ∧
    (∀ a b, ¬ RetainedObstruction T (drill T Agent.start xs).self a b) ∧
    (drill T Agent.start xs).self.ledger.length = drillWrongs T Agent.start xs ∧
    drillWrongs T Agent.start xs + obstructions T W (drill T Agent.start xs).self ≤
      obstructions T W bare ∧
    drillRefusals T Agent.start xs ≤ W.length ∧
    MemSound T W (drill T Agent.start xs).memory := by
  have hs0 := memSound_start (A := A) T W
  obtain ⟨hmem, hled, hob⟩ := drill_sound T W xs hxs Agent.start hs0
  have hsp : SelfProduced T (drill T Agent.start xs).self :=
    drill_preserves T W (SelfProduced T) (fun _ e _ _ h => learn_selfProduced T h e)
      xs hxs Agent.start hs0 (bare_selfProduced T)
  have hls : LedgerSound T (drill T Agent.start xs).self :=
    drill_preserves T W (LedgerSound T) (fun _ e _ _ h => learn_ledgerSound T h e)
      xs hxs Agent.start hs0 (bare_ledgerSound T)
  have href := drill_refusals_le T W xs hxs Agent.start
  have hu : unmet W (Agent.start : Agent H A).memory = W.length := unmet_nil W
  have h0 : (Agent.start : Agent H A).self.ledger.length = 0 := rfl
  refine ⟨hsp, fun d hd => ?_, ledgerSound_no_retained_obstruction T hls, by omega, hob,
    by omega, hmem⟩
  rw [hd]
  exact rebuild_of_selfProduced T hsp

end Memory

/-! ## 10. The ledger of the oracle lesson is bounded by the need classes -/

/-- A duplicate-free list inside another is no longer than it (decidable
equality; stated here so that the bounds below use no `Classical.choice`). -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₁ ⊆ l₂ → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, l₂, hn, hs => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    have hsub : l ⊆ l₂.filter (fun b => b != a) := fun b hb =>
      List.mem_filter.mpr ⟨hs (List.mem_cons_of_mem a hb),
        bne_iff_ne.mpr (fun h => ha (h ▸ hb))⟩
    have ih := nodup_length_le_of_subset hl hsub
    have hall : l₂.filter (fun _ => true) = l₂ := List.filter_eq_self.mpr (fun _ _ => rfl)
    have hlt := filter_length_lt (fun _ => true) (fun b => b != a) l₂ (fun _ _ _ => rfl)
      ⟨a, hs (List.Mem.head l), rfl, bne_self_eq_false a⟩
    rw [hall] at hlt
    show l.length + 1 ≤ l₂.length
    omega

section NeedClasses

variable {H A : Type} [DecidableEq A]

/-- Invariant of `Terms.byNeed`: self-produced, distinct left-end need classes
in the ledger, listed left ends, and (once the ledger is non-empty) a listed
occasion whose class is outside the ledger. -/
def ClassInv (need : H → A) (W : List H) (σ : Aleph H) : Prop :=
  SelfProduced (Terms.byNeed need) σ ∧
  (σ.ledger.map (fun e => need e.1)).Nodup ∧
  (∀ e ∈ σ.ledger, e.1 ∈ W) ∧
  (σ.ledger = [] ∨ ∃ y ∈ W, ∀ e ∈ σ.ledger, need y ≠ need e.1)

theorem classInv_bare (need : H → A) (W : List H) : ClassInv need W (bare : Aleph H) :=
  ⟨bare_selfProduced _, List.nodup_nil, (fun _ h => nomatch h), Or.inl rfl⟩

theorem classInv_learn (need : H → A) (W : List H) {σ : Aleph H} (h : ClassInv need W σ)
    (e : H × H) (h1 : e.1 ∈ W) (h2 : e.2 ∈ W) :
    ClassInv need W (learn (Terms.byNeed need) σ e) := by
  obtain ⟨hs, hn, hw, hy⟩ := h
  have hs' := learn_selfProduced (Terms.byNeed need) hs e
  rcases learn_cases (Terms.byNeed need) σ e with ⟨_, he⟩ | ⟨hm, he, _⟩
  · rw [he]; exact ⟨hs, hn, hw, hy⟩
  · rw [he] at hs' ⊢
    refine ⟨hs', ?_, ?_, ?_⟩
    · show ((e :: σ.ledger).map (fun e => need e.1)).Nodup
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, hn⟩
      obtain ⟨d, hd, heq⟩ := List.mem_map.mp hmem
      exact byNeed_no_repeat_class need hs hm d hd heq.symm
    · intro d hd
      have hd' : d ∈ e :: σ.ledger := hd
      cases hd' with
      | head => exact h1
      | tail _ h' => exact hw d h'
    · refine Or.inr ⟨e.2, h2, ?_⟩
      intro d hd
      have hd' : d ∈ e :: σ.ledger := hd
      cases hd' with
      | head => exact fun heq => hm.2 heq.symm
      | tail _ h' => exact byNeed_no_repeat_class need hs (collision_symm hm) d h'

/-- Under the invariant, a non-empty ledger is shorter than any list `C`
covering the need classes of the listing: `ledger.length + 1 ≤ C.length`. -/
theorem classInv_ledger_bound (need : H → A) (W : List H) {σ : Aleph H}
    (h : ClassInv need W σ) (C : List A) (hC : ∀ x ∈ W, need x ∈ C) :
    σ.ledger = [] ∨ σ.ledger.length + 1 ≤ C.length := by
  obtain ⟨_, hn, hw, hy⟩ := h
  rcases hy with h0 | ⟨y, hyW, hy⟩
  · exact Or.inl h0
  · right
    have hnd : (need y :: σ.ledger.map (fun e => need e.1)).Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, hn⟩
      obtain ⟨d, hd, heq⟩ := List.mem_map.mp hmem
      exact hy d hd heq.symm
    have hsub : (need y :: σ.ledger.map (fun e => need e.1)) ⊆ C := by
      intro a ha
      cases ha with
      | head => exact hC y hyW
      | tail _ h' =>
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h'
        exact hC d.1 (hw d hd)
    have hle := nodup_length_le_of_subset hnd hsub
    simpa using hle

theorem live_classInv (need : H → A) (W : List H) (es : List (H × H))
    (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    ∀ σ : Aleph H, ClassInv need W σ → ClassInv need W (live (Terms.byNeed need) σ es) :=
  fun _ h => live_preserves (Terms.byNeed need) (fun e => e.1 ∈ W ∧ e.2 ∈ W)
    (ClassInv need W) (fun _ e he hc => classInv_learn need W hc e he.1 he.2) es hes h

/-- Pair learner with the oracle lesson: the retained mistakes are fewer than
the need classes of the listing. -/
theorem byNeed_ledger_le_classes (need : H → A) (W : List H) (es : List (H × H))
    (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) (C : List A) (hC : ∀ x ∈ W, need x ∈ C) :
    (live (Terms.byNeed need) bare es).ledger = [] ∨
      (live (Terms.byNeed need) bare es).ledger.length + 1 ≤ C.length :=
  classInv_ledger_bound need W (live_classInv need W es hes bare (classInv_bare need W)) C hC

/-- Remembering agent with the oracle lesson: the same class bound. -/
theorem drill_byNeed_ledger_le_classes (need : H → A) (W : List H) (xs : List H)
    (hxs : ∀ x ∈ xs, x ∈ W) (C : List A) (hC : ∀ x ∈ W, need x ∈ C) :
    (drill (Terms.byNeed need) Agent.start xs).self.ledger = [] ∨
      (drill (Terms.byNeed need) Agent.start xs).self.ledger.length + 1 ≤ C.length :=
  classInv_ledger_bound need W
    (drill_preserves (Terms.byNeed need) W (ClassInv need W)
      (fun _ e h1 h2 h => classInv_learn need W h e h1 h2) xs hxs Agent.start
      (memSound_start _ W) (classInv_bare need W)) C hC

end NeedClasses

/-! ## 11. The refusal-first pool learner (without the `cover` row)

This section states the general transition law of the file. The learner takes a
supplied `need` and a supplied `pool`, with no global separation promise. On a
witnessed collision it adds the first separating pool feature if one exists;
otherwise it emits the typed refusal `PoolVerdict.refused`, retains the pair
once as a residual obstruction, and continues. §5's `learn` and `Terms.ofPool`
arise as the refusal-free special cases (`learn_eq_refusal_free_poolLearn`,
`ofPool_never_refuses`, `poolLive_eq_live_ofPool`). -/

section PoolResidual

variable {H A : Type} [DecidableEq A]

/-- The verdict of one pool step. `refused` is the typed refusal: a witnessed
need-distinct pair that no pool feature separates. -/
inductive PoolVerdict where
  | confirmed
  | resolved
  | refused
  deriving DecidableEq, Repr

/-- Features, ledger, and the retained residual obstructions. -/
structure PoolAleph (H : Type) where
  self : Aleph H
  residual : List (H × H)

def PoolAleph.start : PoolAleph H := ⟨bare, []⟩

theorem firstSeparator_none {pool : List (H → Bool)} {a b : H}
    (h : firstSeparator pool a b = none) : ∀ f ∈ pool, f a = f b := by
  intro f hf
  unfold firstSeparator at h
  rw [List.find?_eq_none] at h
  have hb := h f hf
  exact Decidable.byContradiction (fun hne => hb (bne_iff_ne.mpr hne))

def poolVerdict (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H) (e : H × H) :
    PoolVerdict :=
  if Collision σ.self.report need e.1 e.2 then
    match firstSeparator pool e.1 e.2 with
    | some _ => .resolved
    | none => .refused
  else .confirmed

/-- Active collisions of the pool learner on a finite listing (via shared `pairCensus`). -/
def gaps (need : H → A) (W : List H) (σ : PoolAleph H) : Nat :=
  pairCensus (Collision σ.self.report need) W

variable [DecidableEq H]

/-- Retain a residual pair once. -/
def addResidual (σ : PoolAleph H) (e : H × H) : PoolAleph H :=
  if e ∈ σ.residual then σ else ⟨σ.self, e :: σ.residual⟩

def poolLearn (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H) (e : H × H) :
    PoolAleph H :=
  if Collision σ.self.report need e.1 e.2 then
    match firstSeparator pool e.1 e.2 with
    | some f => ⟨retain e (addStructure f σ.self), σ.residual⟩
    | none => addResidual σ e
  else σ

def poolLive (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H)
    (es : List (H × H)) : PoolAleph H :=
  es.foldl (poolLearn need pool) σ

theorem poolLive_preserves (need : H → A) (pool : List (H → Bool))
    (Allowed : H × H → Prop) (P : PoolAleph H → Prop)
    (hP : ∀ σ e, Allowed e → P σ → P (poolLearn need pool σ e))
    (es : List (H × H)) (hes : ∀ e ∈ es, Allowed e) {σ : PoolAleph H} (h0 : P σ) :
    P (poolLive need pool σ es) :=
  foldl_preserves (poolLearn need pool) Allowed P hP es hes σ h0

def poolVerdicts (need : H → A) (pool : List (H → Bool)) :
    PoolAleph H → List (H × H) → List PoolVerdict
  | _, [] => []
  | σ, e :: es => poolVerdict need pool σ e :: poolVerdicts need pool (poolLearn need pool σ e) es

theorem addResidual_self (σ : PoolAleph H) (e : H × H) : (addResidual σ e).self = σ.self := by
  unfold addResidual
  split <;> rfl

theorem addResidual_residual (σ : PoolAleph H) (e : H × H) {r : H × H} :
    r ∈ (addResidual σ e).residual ↔ r = e ∨ r ∈ σ.residual := by
  unfold addResidual
  split
  next h => exact ⟨Or.inr, fun hr => hr.elim (fun he => by rw [he]; exact h) id⟩
  next => exact List.mem_cons

theorem addResidual_nodup (σ : PoolAleph H) (e : H × H) (h : σ.residual.Nodup) :
    (addResidual σ e).residual.Nodup := by
  unfold addResidual
  split
  next => exact h
  next hn => exact List.nodup_cons.mpr ⟨hn, h⟩

/-- The three cases of a pool step, each tied to its verdict. -/
theorem poolLearn_cases (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H) (e : H × H) :
    (¬ Collision σ.self.report need e.1 e.2 ∧ poolVerdict need pool σ e = .confirmed ∧
        poolLearn need pool σ e = σ) ∨
    (Collision σ.self.report need e.1 e.2 ∧ poolVerdict need pool σ e = .resolved ∧
        ∃ f ∈ pool, f e.1 ≠ f e.2 ∧
          poolLearn need pool σ e = ⟨retain e (addStructure f σ.self), σ.residual⟩) ∨
    (Collision σ.self.report need e.1 e.2 ∧ poolVerdict need pool σ e = .refused ∧
        (∀ f ∈ pool, f e.1 = f e.2) ∧ poolLearn need pool σ e = addResidual σ e) := by
  unfold poolVerdict poolLearn
  by_cases hc : Collision σ.self.report need e.1 e.2
  · simp only [if_pos hc]
    cases hf : firstSeparator pool e.1 e.2 with
    | some f =>
      exact Or.inr (Or.inl ⟨hc, rfl, f, List.mem_of_find?_eq_some hf, firstSeparator_ne hf, rfl⟩)
    | none => exact Or.inr (Or.inr ⟨hc, rfl, firstSeparator_none hf, rfl⟩)
  · refine Or.inl ⟨hc, ?_, ?_⟩ <;> simp only [if_neg hc]

/-- The typed refusal is emitted exactly on a witnessed collision that no pool
feature separates. -/
theorem poolVerdict_refused_iff (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H)
    (e : H × H) :
    poolVerdict need pool σ e = .refused ↔
      Collision σ.self.report need e.1 e.2 ∧ ∀ f ∈ pool, f e.1 = f e.2 := by
  rcases poolLearn_cases need pool σ e with ⟨hc, hv, _⟩ | ⟨hc, hv, f, hf, hne, _⟩ | ⟨hc, hv, gap, _⟩
  · rw [hv]; exact ⟨(fun h => nomatch h), fun h => absurd h.1 hc⟩
  · rw [hv]; exact ⟨(fun h => nomatch h), fun h => absurd (h.2 f hf) hne⟩
  · rw [hv]; exact ⟨fun _ => ⟨hc, gap⟩, fun _ => rfl⟩

theorem poolLearn_no_new_collision (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H)
    (e : H × H) {x y : H} (h : Collision (poolLearn need pool σ e).self.report need x y) :
    Collision σ.self.report need x y := by
  rcases poolLearn_cases need pool σ e with ⟨_, _, he⟩ | ⟨_, _, f, _, _, he⟩ | ⟨_, _, _, he⟩
  · rw [he] at h; exact h
  · rw [he] at h; exact refine_no_new_collision (f := f) (fs := σ.self.features) h
  · rw [he, addResidual_self] at h; exact h

theorem poolLearn_resolves (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H)
    (e : H × H) (hsep : ∃ f ∈ pool, f e.1 ≠ f e.2) :
    ¬ Collision (poolLearn need pool σ e).self.report need e.1 e.2 := by
  rcases poolLearn_cases need pool σ e with ⟨hc, _, he⟩ | ⟨_, _, f, _, hf, he⟩ | ⟨_, _, gap, _⟩
  · rw [he]; exact hc
  · rw [he]; exact separating_feature_removes (fs := σ.self.features) hf
  · obtain ⟨f, hf, hne⟩ := hsep
    exact absurd (gap f hf) hne

/-- After a step the encountered pair is resolved or retained as a residual. -/
theorem poolLearn_encountered (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H)
    (e : H × H) :
    ¬ Collision (poolLearn need pool σ e).self.report need e.1 e.2 ∨
      e ∈ (poolLearn need pool σ e).residual := by
  rcases poolLearn_cases need pool σ e with ⟨hc, _, he⟩ | ⟨_, _, f, _, hf, he⟩ | ⟨_, _, _, he⟩
  · rw [he]; exact Or.inl hc
  · rw [he]; exact Or.inl (separating_feature_removes (fs := σ.self.features) hf)
  · rw [he]; exact Or.inr ((addResidual_residual σ e).mpr (Or.inl rfl))

theorem poolLearn_residual_mono (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H)
    (e : H × H) {r : H × H} (hr : r ∈ σ.residual) : r ∈ (poolLearn need pool σ e).residual := by
  rcases poolLearn_cases need pool σ e with ⟨_, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, he⟩
  · rw [he]; exact hr
  · rw [he]; exact hr
  · rw [he]; exact (addResidual_residual σ e).mpr (Or.inr hr)

theorem poolLive_no_new_collision (need : H → A) (pool : List (H → Bool)) (es : List (H × H)) :
    ∀ (σ : PoolAleph H) {x y : H}, Collision (poolLive need pool σ es).self.report need x y →
      Collision σ.self.report need x y :=
  fun σ _ _ =>
    foldl_rel (poolLearn need pool) (fun _ => True)
      (fun a b => Collision b.self.report need _ _ → Collision a.self.report need _ _)
      (fun _ => id) (fun _ _ _ hab hbc h => hab (hbc h))
      (fun s e _ => poolLearn_no_new_collision need pool s e) es (fun _ _ => trivial) σ

theorem poolLive_residual_mono (need : H → A) (pool : List (H → Bool)) (es : List (H × H)) :
    ∀ (σ : PoolAleph H) {r : H × H}, r ∈ σ.residual → r ∈ (poolLive need pool σ es).residual :=
  fun σ _ =>
    foldl_rel (poolLearn need pool) (fun _ => True)
      (fun a b => _ ∈ a.residual → _ ∈ b.residual)
      (fun _ => id) (fun _ _ _ hab hbc h => hbc (hab h))
      (fun s e _ => poolLearn_residual_mono need pool s e) es (fun _ _ => trivial) σ

/-- The run keeps going after a refusal: at the end, every encountered pair is
either resolved or retained as a residual, and every encountered pair that
the pool can separate is resolved. -/
theorem poolLive_encountered (need : H → A) (pool : List (H → Bool)) (es : List (H × H)) :
    ∀ (σ : PoolAleph H) (e : H × H), e ∈ es →
      (¬ Collision (poolLive need pool σ es).self.report need e.1 e.2 ∨
        e ∈ (poolLive need pool σ es).residual) ∧
      ((∃ f ∈ pool, f e.1 ≠ f e.2) →
        ¬ Collision (poolLive need pool σ es).self.report need e.1 e.2) := by
  induction es with
  | nil => intro _ _ he; nomatch he
  | cons d es ih =>
    intro σ e he
    cases he with
    | head =>
      refine ⟨?_, fun hsep hc => poolLearn_resolves need pool σ d hsep
        (poolLive_no_new_collision need pool es _ hc)⟩
      rcases poolLearn_encountered need pool σ d with h | h
      · exact Or.inl (fun hc => h (poolLive_no_new_collision need pool es _ hc))
      · exact Or.inr (poolLive_residual_mono need pool es _ h)
    | tail _ h' => exact ih (poolLearn need pool σ d) e h'

/-- Pool soundness: pool features only, no repeated residual, and every
residual is a listed, need-distinct pair that no pool feature separates. -/
def PoolSound (need : H → A) (pool : List (H → Bool)) (W : List H) (σ : PoolAleph H) : Prop :=
  (∀ f ∈ σ.self.features, f ∈ pool) ∧ σ.residual.Nodup ∧
  ∀ r ∈ σ.residual, r.1 ∈ W ∧ r.2 ∈ W ∧ need r.1 ≠ need r.2 ∧ ∀ f ∈ pool, f r.1 = f r.2

omit [DecidableEq A] [DecidableEq H] in
theorem poolSound_start (need : H → A) (pool : List (H → Bool)) (W : List H) :
    PoolSound need pool W PoolAleph.start :=
  ⟨(fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h)⟩

theorem poolLearn_sound (need : H → A) (pool : List (H → Bool)) (W : List H) {σ : PoolAleph H}
    (h : PoolSound need pool W σ) (e : H × H) (he1 : e.1 ∈ W) (he2 : e.2 ∈ W) :
    PoolSound need pool W (poolLearn need pool σ e) := by
  obtain ⟨hf, hn, hr⟩ := h
  rcases poolLearn_cases need pool σ e with ⟨_, _, he⟩ | ⟨_, _, f, hfp, _, he⟩ | ⟨hc, _, gap, he⟩
  · rw [he]; exact ⟨hf, hn, hr⟩
  · rw [he]
    refine ⟨?_, hn, hr⟩
    intro g hg
    have hg' : g ∈ f :: σ.self.features := hg
    cases hg' with
    | head => exact hfp
    | tail _ h' => exact hf g h'
  · rw [he]
    refine ⟨?_, addResidual_nodup σ e hn, ?_⟩
    · rw [addResidual_self]; exact hf
    · intro r hmem
      rcases (addResidual_residual σ e).mp hmem with rfl | h'
      · exact ⟨he1, he2, hc.2, gap⟩
      · exact hr r h'

theorem poolLive_sound (need : H → A) (pool : List (H → Bool)) (W : List H) (es : List (H × H))
    (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    ∀ σ : PoolAleph H, PoolSound need pool W σ → PoolSound need pool W (poolLive need pool σ es) :=
  fun _ h => poolLive_preserves need pool (fun e => e.1 ∈ W ∧ e.2 ∈ W)
    (PoolSound need pool W)
    (fun _ e he hs => poolLearn_sound need pool W hs e he.1 he.2) es hes h

omit [DecidableEq A] [DecidableEq H] in
/-- Every retained residual is still an active obstruction: retained, protected
(needs differ), declared (the feature list), and not separated. This inhabits
the four-gate shape of `MssnObstruction.obstP`. -/
theorem poolSound_residual_active (need : H → A) (pool : List (H → Bool)) (W : List H)
    {σ : PoolAleph H} (h : PoolSound need pool W σ) :
    ∀ r ∈ σ.residual, Collision σ.self.report need r.1 r.2 := by
  intro r hr
  obtain ⟨hf, _, hres⟩ := h
  obtain ⟨_, _, hne, gap⟩ := hres r hr
  exact ⟨readout_eq_of_agree (fun f hfm => gap f (hf f hfm)), hne⟩

theorem poolSound_residual_le (need : H → A) (pool : List (H → Bool)) (W : List H)
    {σ : PoolAleph H} (h : PoolSound need pool W σ) : σ.residual.length ≤ gaps need W σ := by
  have hact := poolSound_residual_active need pool W h
  obtain ⟨_, hn, hres⟩ := h
  unfold gaps
  apply nodup_length_le_of_subset hn
  intro r hr
  obtain ⟨h1, h2, _, _⟩ := hres r hr
  exact List.mem_filter.mpr ⟨mem_pairsWith h1 h2, decide_eq_true (hact r hr)⟩

theorem poolLearn_potential (need : H → A) (pool : List (H → Bool)) (W : List H)
    (σ : PoolAleph H) (e : H × H) (hW : e.1 ∈ W ∧ e.2 ∈ W) :
    (poolLearn need pool σ e).self.ledger.length + gaps need W (poolLearn need pool σ e) ≤
      σ.self.ledger.length + gaps need W σ := by
  rcases poolLearn_cases need pool σ e with ⟨_, _, he⟩ | ⟨hc, _, f, hfp, hf, he⟩ | ⟨_, _, _, he⟩
  · rw [he] <;> exact Nat.le_refl _
  · have hlt : gaps need W (poolLearn need pool σ e) < gaps need W σ :=
      pairCensus_lt (Collision σ.self.report need)
        (Collision (poolLearn need pool σ e).self.report need) W
        (fun _ _ => poolLearn_no_new_collision need pool σ e)
        hW hc (poolLearn_resolves need pool σ e ⟨f, hfp, hf⟩)
    rw [he] at hlt ⊢
    show σ.self.ledger.length + 1 + _ ≤ _
    omega
  · have hg : gaps need W (addResidual σ e) = gaps need W σ := by
      unfold gaps pairCensus
      rw [addResidual_self]
    rw [he, hg, addResidual_self] <;> exact Nat.le_refl _

theorem poolLive_potential (need : H → A) (pool : List (H → Bool)) (W : List H)
    (es : List (H × H)) (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    ∀ σ : PoolAleph H, (poolLive need pool σ es).self.ledger.length +
        gaps need W (poolLive need pool σ es) ≤ σ.self.ledger.length + gaps need W σ :=
  foldl_rel (poolLearn need pool) (fun e => e.1 ∈ W ∧ e.2 ∈ W)
    (fun a b => b.self.ledger.length + gaps need W b ≤ a.self.ledger.length + gaps need W a)
    (fun _ => Nat.le_refl _) (fun _ _ _ hab hbc => Nat.le_trans hbc hab)
    (fun s e he => poolLearn_potential need pool W s e he) es hes

/-- Budget without `cover` (relative to supplied `need` and listing `W`):
resolved mistakes plus retained residuals are at most the collisions present at
`<>`. -/
theorem poolLive_budget (need : H → A) (pool : List (H → Bool)) (W : List H)
    (es : List (H × H)) (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    (poolLive need pool PoolAleph.start es).self.ledger.length +
      (poolLive need pool PoolAleph.start es).residual.length ≤
        gaps need W PoolAleph.start := by
  have hp := poolLive_potential need pool W es hes PoolAleph.start
  have hr := poolSound_residual_le need pool W
    (poolLive_sound need pool W es hes _ (poolSound_start need pool W))
  have h0 : (PoolAleph.start : PoolAleph H).self.ledger.length = 0 := rfl
  omega

/-- With the `cover` row, no encounter is ever refused (`PoolVerdict.refused`
is unreachable). -/
theorem ofPool_never_refuses (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (σ : PoolAleph H) (e : H × H) :
    poolVerdict need pool σ e ≠ .refused := by
  intro href
  obtain ⟨hc, gap⟩ := (poolVerdict_refused_iff need pool σ e).mp href
  obtain ⟨f, hf, hne⟩ := cover e.1 e.2 hc.2
  exact hne (gap f hf)

/-- Constitutional primacy of refusal-first `poolLearn`: §5's `learn T σ e` is
the refusal-free special case of `poolLearn` on `[T.lesson e.1 e.2]`, where
`T.separates` rules out `.refused` and leaves `residual` empty. -/
theorem learn_eq_refusal_free_poolLearn (T : Terms H A) (σ : Aleph H) (e : H × H) :
    poolVerdict T.need [T.lesson e.1 e.2] ⟨σ, []⟩ e ≠ .refused ∧
      (poolLearn T.need [T.lesson e.1 e.2] ⟨σ, []⟩ e).self = learn T σ e ∧
      (poolLearn T.need [T.lesson e.1 e.2] ⟨σ, []⟩ e).residual = [] := by
  rcases learn_cases T σ e with ⟨hm, he⟩ | ⟨hm, he, _⟩
  · have hnc : ¬ Collision σ.report T.need e.1 e.2 := hm
    unfold poolVerdict poolLearn
    dsimp only
    rw [if_neg hnc, if_neg hnc, he]
    exact ⟨nofun, rfl, rfl⟩
  · have hc : Collision σ.report T.need e.1 e.2 := hm
    have hsep : (T.lesson e.1 e.2 e.1 != T.lesson e.1 e.2 e.2) = true :=
      bne_iff_ne.mpr (T.separates e.1 e.2 hm.2)
    have hfs : firstSeparator [T.lesson e.1 e.2] e.1 e.2 = some (T.lesson e.1 e.2) := by
      unfold firstSeparator List.find?
      rw [hsep]
    unfold poolVerdict poolLearn
    dsimp only
    rw [if_pos hc, if_pos hc, hfs, he]
    exact ⟨nofun, rfl, rfl⟩

/-- With the `cover` row, the pool learner is the learner of `Terms.ofPool`
and its residual never changes. -/
theorem poolLive_eq_live_ofPool (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b) (es : List (H × H)) :
    ∀ (σ : Aleph H) (r : List (H × H)),
      poolLive need pool ⟨σ, r⟩ es = ⟨live (Terms.ofPool need pool cover) σ es, r⟩ := by
  induction es with
  | nil => intro _ _; rfl
  | cons e es ih =>
    intro σ r
    have step : poolLearn need pool ⟨σ, r⟩ e = ⟨learn (Terms.ofPool need pool cover) σ e, r⟩ := by
      rcases learn_cases (Terms.ofPool need pool cover) σ e with ⟨hm, he⟩ | ⟨hm, he, _⟩
      · have hnc : ¬ Collision σ.report need e.1 e.2 := hm
        unfold poolLearn
        rw [if_neg hnc, he]
      · have hc : Collision σ.report need e.1 e.2 := hm
        obtain ⟨f, hf⟩ := firstSeparator_exists (cover e.1 e.2 hc.2)
        rw [he]
        unfold poolLearn
        rw [if_pos hc]
        show _ = (⟨retain e (addStructure (poolLesson pool e.1 e.2) σ), r⟩ : PoolAleph H)
        unfold poolLesson
        rw [hf]
    unfold poolLive live at ih ⊢
    simp only [List.foldl_cons]
    rw [step]
    exact ih _ r

/-! ### Pool-size ledger bound via distinct first-separator indices -/

def featureAt : List (H → Bool) → Nat → Option (H → Bool)
  | [], _ => none
  | f :: _, 0 => some f
  | _ :: fs, i + 1 => featureAt fs i

def firstSepIdx : List (H → Bool) → H → H → Option Nat
  | [], _, _ => none
  | f :: fs, a, b =>
    if f a != f b then some 0
    else (firstSepIdx fs a b).map (· + 1)

omit [DecidableEq A] [DecidableEq H] in
theorem firstSepIdx_of_firstSeparator (pool : List (H → Bool)) {a b : H} {f : H → Bool}
    (h : firstSeparator pool a b = some f) :
    ∃ i, firstSepIdx pool a b = some i ∧ i < pool.length ∧ featureAt pool i = some f := by
  induction pool with
  | nil => unfold firstSeparator at h; cases h
  | cons g gs ih =>
    unfold firstSeparator List.find? at h
    cases hne : (g a != g b) with
    | true =>
      rw [hne] at h
      injection h with hgf
      subst hgf
      refine ⟨0, ?_, Nat.zero_lt_succ _, rfl⟩
      unfold firstSepIdx
      rw [if_pos hne]
    | false =>
      rw [hne] at h
      obtain ⟨j, hj, hjlt, hjf⟩ := ih h
      refine ⟨j + 1, ?_, Nat.succ_lt_succ hjlt, hjf⟩
      unfold firstSepIdx
      rw [if_neg (by rw [hne]; decide), hj]
      rfl

/-- Index invariant for `poolLearn`: every retained mistake corresponds to a
distinct pool index whose feature is currently held in `σ.self.features`. -/
def PoolIdxInv (pool : List (H → Bool)) (σ : PoolAleph H) : Prop :=
  ∃ idxs : List Nat,
    idxs.length = σ.self.ledger.length ∧
    idxs.Nodup ∧
    (∀ i ∈ idxs, i < pool.length) ∧
    (∀ i ∈ idxs, ∃ f ∈ σ.self.features, featureAt pool i = some f)

omit [DecidableEq A] [DecidableEq H] in
theorem poolIdxInv_start (pool : List (H → Bool)) :
    PoolIdxInv pool (PoolAleph.start : PoolAleph H) :=
  ⟨[], rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem poolLearn_idxInv (need : H → A) (pool : List (H → Bool)) {σ : PoolAleph H}
    (h : PoolIdxInv pool σ) (e : H × H) :
    PoolIdxInv pool (poolLearn need pool σ e) := by
  obtain ⟨idxs, hlen, hnd, hlt, hfeat⟩ := h
  unfold poolLearn
  by_cases hc : Collision σ.self.report need e.1 e.2
  · rw [if_pos hc]
    cases hfs : firstSeparator pool e.1 e.2 with
    | none =>
      refine ⟨idxs, ?_, hnd, hlt, ?_⟩
      · rw [addResidual_self]; exact hlen
      · rw [addResidual_self]; exact hfeat
    | some f =>
      obtain ⟨i, _, hi_lt, hi_feat⟩ := firstSepIdx_of_firstSeparator pool hfs
      have hf_sep : f e.1 ≠ f e.2 := firstSeparator_ne hfs
      have hi_not_mem : i ∉ idxs := by
        intro him
        obtain ⟨g, hg_mem, hg_at⟩ := hfeat i him
        have hgf : g = f := Option.some.inj (hg_at.symm.trans hi_feat)
        subst hgf
        exact hf_sep (readout_mem_eq hg_mem hc.1)
      refine ⟨i :: idxs, ?_, List.nodup_cons.mpr ⟨hi_not_mem, hnd⟩, ?_, ?_⟩
      · show idxs.length + 1 = σ.self.ledger.length + 1
        rw [hlen]
      · intro j hj
        cases hj with
        | head => exact hi_lt
        | tail _ h' => exact hlt j h'
      · intro j hj
        cases hj with
        | head => exact ⟨f, List.Mem.head _, hi_feat⟩
        | tail _ h' =>
          obtain ⟨g, hg, hgat⟩ := hfeat j h'
          exact ⟨g, List.mem_cons_of_mem f hg, hgat⟩
  · rw [if_neg hc]
    exact ⟨idxs, hlen, hnd, hlt, hfeat⟩

/-- The cover-free pool learner retains at most `pool.length` resolved mistakes
along any encounter stream, with no finite-listing requirement and no
`DecidableEq` on functions. -/
theorem poolLive_ledger_le_pool (need : H → A) (pool : List (H → Bool))
    (es : List (H × H)) :
    (poolLive need pool PoolAleph.start es).self.ledger.length ≤ pool.length := by
  obtain ⟨idxs, hlen, hnd, hlt, _⟩ :=
    poolLive_preserves need pool (fun _ => True) (PoolIdxInv pool)
      (fun _ e _ hi => poolLearn_idxInv need pool hi e) es (fun _ _ => trivial)
      (poolIdxInv_start pool)
  have hsub : idxs ⊆ List.range pool.length := fun i hi => List.mem_range.mpr (hlt i hi)
  have hbound := nodup_length_le_of_subset hnd hsub
  rw [List.length_range, hlen] at hbound
  exact hbound

/-- Corollary for `Terms.ofPool`: its ledger length is also bounded by `pool.length`. -/
theorem ofPool_ledger_le_pool (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b) (es : List (H × H)) :
    (live (Terms.ofPool need pool cover) bare es).ledger.length ≤ pool.length := by
  have heq := congrArg (fun p => p.self.ledger.length)
    (poolLive_eq_live_ofPool need pool cover es bare [])
  dsimp only at heq
  rw [← heq]
  exact poolLive_ledger_le_pool need pool es

end PoolResidual

/-! ## 12. Receipts for §9 to §11 on the four-occasion world -/

section Receipts2

structure MemoryReceipt where
  occasions : Nat
  wrongReplies : Nat
  refusals : Nat
  mistakesRetained : Nat
  obstructionsBefore : Nat
  obstructionsAfter : Nat
  deriving DecidableEq, Repr

def MemoryReceipt.toRunReceipt (r : MemoryReceipt) : RunReceipt :=
  ⟨.memoryOnly, r.occasions, r.wrongReplies, r.refusals,
    r.mistakesRetained, r.obstructionsBefore, r.obstructionsAfter⟩

def memoryReceipt (T : Terms (Fin 4) Nat) (xs : List (Fin 4)) : MemoryReceipt :=
  ⟨xs.length, drillWrongs T Agent.start xs, drillRefusals T Agent.start xs,
    (drill T Agent.start xs).self.ledger.length,
    obstructions T world4 bare, obstructions T world4 (drill T Agent.start xs).self⟩

/-- Unified `RunReceipt` comparison across §8 (`listingConsult`) and §12
(`memoryOnly`) on `twoPasses`. -/
theorem receipt_unified_modes :
    (practiceReceipt (Terms.byNeed parity) twoPasses).toRunReceipt =
      ⟨.listingConsult, 8, 1, 0, 1, 8, 0⟩ ∧
    (memoryReceipt (Terms.byNeed parity) twoPasses).toRunReceipt =
      ⟨.memoryOnly, 8, 1, 1, 1, 8, 0⟩ := by
  decide

theorem receipt_memory_byNeed :
    memoryReceipt (Terms.byNeed parity) twoPasses = ⟨8, 1, 1, 1, 8, 0⟩ := by
  decide

theorem receipt_memory_byIdentity :
    memoryReceipt (Terms.byIdentity parity) twoPasses = ⟨8, 3, 1, 3, 8, 0⟩ := by
  decide

theorem receipt_memory_pool :
    memoryReceipt (Terms.ofPool parity pool4 pool4_covers) twoPasses = ⟨8, 2, 1, 2, 8, 0⟩ := by
  decide

/-- After practice from memory, every listed occasion gets the right reply. -/
theorem receipt_memory_all_right :
    ∀ x ∈ world4,
      reply (drill (Terms.byNeed parity) Agent.start twoPasses) x = some (parity x) := by
  decide

/-- The class bound applied: two parity classes, so at most one retained mistake. -/
theorem receipt_memory_classes :
    (drill (Terms.byNeed parity) Agent.start twoPasses).self.ledger = [] ∨
      (drill (Terms.byNeed parity) Agent.start twoPasses).self.ledger.length + 1 ≤
        [0, 1].length :=
  drill_byNeed_ledger_le_classes parity world4 twoPasses (by decide) [0, 1] (by decide)

/-- A one-feature pool with no parity separator for `(1, 2)`. -/
def pool1 : List (Fin 4 → Bool) := [isZero]

def poolStream : List (Fin 4 × Fin 4) := [(1, 2), (0, 1), (1, 2), (0, 2), (2, 3)]

/-- The run continues past each typed refusal: refused, resolved, refused,
confirmed, refused. -/
theorem receipt_pool_verdicts :
    poolVerdicts parity pool1 PoolAleph.start poolStream =
      [.refused, .resolved, .refused, .confirmed, .refused] := by
  decide

/-- Over all listed pairs: one resolved mistake, four retained residuals,
eight collisions at `<>`, four left active (exactly the residuals). -/
theorem receipt_pool_residual :
    ((poolLive parity pool1 PoolAleph.start (pairsWith world4 world4)).self.ledger.length,
      (poolLive parity pool1 PoolAleph.start (pairsWith world4 world4)).residual.length,
      gaps parity world4 PoolAleph.start,
      gaps parity world4 (poolLive parity pool1 PoolAleph.start (pairsWith world4 world4))) =
      (1, 4, 8, 4) := by
  decide

end Receipts2

/-! ## 13. Liar detection, memory conflicts, and self-referential Liar

On declared `Terms`, an informant can fail in two distinct ways:
1. Self-contradiction on one occasion (`hasMemoryConflict`): detectable from
   memory alone because no total `T.need` takes two values at one input.
2. Self-consistent injective relabeling (`consistent_relabel_same_collisions`):
   preserves every internal collision, so detecting it requires an independent
   witness channel in `Terms`.

For "the liar says he is a liar": single-occasion boolean self-negation has no
fixed point (`no_bool_self_negation`), while a two-stage stratified Liar
(`false` = stage 0, `true` = stage 1) runs cleanly as either a retained
`PoolVerdict.refused` residual or a stage-separated `.resolved` step. -/

section Liar

/-- Check whether `(x, a)` contradicts an already-recorded value for `x`. -/
def hasMemoryConflict {H A : Type} [DecidableEq H] [DecidableEq A] :
    List (H × A) → H → A → Bool
  | [], _, _ => false
  | m :: ms, x, a => (decide (m.1 = x) && decide (m.2 ≠ a)) || hasMemoryConflict ms x a

theorem hasMemoryConflict_spec {H A : Type} [DecidableEq H] [DecidableEq A] :
    ∀ {mem : List (H × A)} {x : H} {a : A},
      hasMemoryConflict mem x a = true → ∃ m ∈ mem, m.1 = x ∧ m.2 ≠ a
  | [], _, _, h => by cases h
  | m :: ms, x, a, h => by
    unfold hasMemoryConflict at h
    cases hhead : decide (m.1 = x) && decide (m.2 ≠ a)
    · rw [hhead, Bool.false_or] at h
      obtain ⟨m', hm', heq⟩ := hasMemoryConflict_spec h
      exact ⟨m', List.mem_cons_of_mem m hm', heq⟩
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hhead
      exact ⟨m, List.Mem.head ms, of_decide_eq_true h1, of_decide_eq_true h2⟩

/-- A self-contradicting informant breaks `MemSound` for every `T : Terms H A`,
without reading `T.need`. -/
theorem memoryConflict_breaks_memSound {H A : Type} [DecidableEq H] [DecidableEq A]
    (T : Terms H A) (W : List H) (mem : List (H × A)) (x : H) (a : A)
    (hc : hasMemoryConflict mem x a = true) :
    ¬ MemSound T W ((x, a) :: mem) := by
  intro hsound
  obtain ⟨m, hmem, hmx, hne⟩ := hasMemoryConflict_spec hc
  have hhead : a = T.need x := (hsound (x, a) (List.Mem.head mem)).2
  have htail : m.2 = T.need m.1 := (hsound m (List.mem_cons_of_mem (x, a) hmem)).2
  rw [hmx, ← hhead] at htail
  exact hne htail

/-- An injective systematic relabeling of `need` produces the exact same
internal collisions; catching it requires a second witness channel. -/
theorem consistent_relabel_same_collisions {H R A B : Type} (report : H → R) (need : H → A)
    (π : A → B) (hinj : ∀ u v, π u = π v → u = v) (a b : H) :
    Collision report (fun h => π (need h)) a b ↔ Collision report need a b :=
  ⟨fun ⟨hr, hn⟩ => ⟨hr, fun he => hn (congrArg π he)⟩,
   fun ⟨hr, hn⟩ => ⟨hr, fun he => hn (hinj _ _ he)⟩⟩

/-- Static boolean self-negation has no fixed point. -/
theorem no_bool_self_negation : ¬ ∃ b : Bool, b = !b := by
  rintro ⟨b, h⟩
  cases b <;> cases h

/-- No total feature on any occasion can equal its own negation at `x`. -/
theorem no_self_negating_occasion {H : Type} (x : H) (f : H → Bool) :
    f x ≠ !(f x) :=
  fun h => no_bool_self_negation ⟨f x, h⟩

/-- Two-stage stratified Liar (`false` = stage 0, `true` = stage 1). -/
def liarStageNeed : Bool → Bool := Bool.not

/-- With an empty feature pool, the stratified Liar emits `PoolVerdict.refused`
and retains the pair as a residual without contradiction. -/
theorem stratified_liar_refused :
    poolVerdict liarStageNeed [] PoolAleph.start (false, true) = .refused ∧
      (poolLearn liarStageNeed [] PoolAleph.start (false, true)).residual = [(false, true)] := by
  decide

/-- With a stage separator `[id]`, the stratified Liar resolves cleanly to `0` gaps. -/
theorem stratified_liar_resolved :
    poolVerdict liarStageNeed [id] PoolAleph.start (false, true) = .resolved ∧
      gaps liarStageNeed [false, true]
        (poolLearn liarStageNeed [id] PoolAleph.start (false, true)) = 0 := by
  decide

end Liar

/-! ## 14. Mind without brain, flow, placebo, and nocebo via belief alone

Scope and supplied terms: `Mind` is a three-field record `(Aleph H, memory, belief)`
with no neural or spatial carrier type, and `mind_substrate_invariance` is
pullback commutation of `readout` along `e : H₁ → H₂` (not an emergence claim).
Likewise, `BeliefWorld.need : B → H → A` supplies belief-dependent need as a
declared term: belief alters need here because the world type specifies that
coupling. The mechanized content is that under a declared coupling, shifting
`belief` alone — with zero added or erased features — strictly lowers active
obstructions (`placebo_strictly_reduces_obstructions`) or strictly creates them
(`nocebo_strictly_increases_obstructions`), whereas without belief-need coupling
a belief shift has zero effect (`no_placebo_without_belief_coupling`). -/

section BeliefAndMind

/-- Relational mind state: features/ledger, memory, and belief stance. No
substrate or container type appears. -/
structure Mind (H A B : Type) where
  self : Aleph H
  memory : List (H × A)
  belief : B

/-- Pull a feature list back along a carrier map `e : H₁ → H₂`. -/
def transportFeatures {H₁ H₂ : Type} (e : H₁ → H₂) (fs : List (H₂ → Bool)) :
    List (H₁ → Bool) :=
  fs.map (fun f x => f (e x))

theorem readout_transport {H₁ H₂ : Type} (e : H₁ → H₂) :
    ∀ (fs : List (H₂ → Bool)) (x : H₁),
      readout (transportFeatures e fs) x = readout fs (e x)
  | [], _ => rfl
  | f :: fs, x => by
    unfold transportFeatures
    rw [List.map_cons, readout_cons, readout_cons]
    exact congrArg (List.cons (f (e x))) (readout_transport e fs x)

/-- Substrate invariance: replacing carrier `H₂` by `H₁` via `e` preserves
every report and every collision identically. -/
theorem mind_substrate_invariance {H₁ H₂ A : Type} (e : H₁ → H₂)
    (fs : List (H₂ → Bool)) (need₂ : H₂ → A) (a b : H₁) :
    Collision (readout (transportFeatures e fs)) (fun x => need₂ (e x)) a b ↔
      Collision (readout fs) need₂ (e a) (e b) := by
  unfold Collision
  rw [readout_transport, readout_transport]

/-! ### Flow regimes over verdict streams -/

/-- Three disjoint challenge-capacity regimes of a `PoolVerdict` stream. -/
inductive FlowZone where
  | boredom
  | flow
  | overwhelm
  deriving DecidableEq, Repr

def countVerdict (target : PoolVerdict) : List PoolVerdict → Nat
  | [] => 0
  | v :: vs => (if v = target then 1 else 0) + countVerdict target vs

/-- `boredom`: neither resolution nor refusal; `flow`: at least one resolution
with refusals not exceeding resolutions; `overwhelm`: refusals exceed resolutions. -/
def classifyFlow (vs : List PoolVerdict) : FlowZone :=
  let res := countVerdict .resolved vs
  let ref := countVerdict .refused vs
  if res = 0 ∧ ref = 0 then .boredom
  else if ref ≤ res then .flow
  else .overwhelm

theorem receipt_flow_boredom :
    classifyFlow (poolVerdicts parity pool4 ⟨⟨[isOdd], []⟩, []⟩ [(0, 2), (1, 3)]) =
      .boredom := by
  decide

theorem receipt_flow_active :
    classifyFlow (poolVerdicts parity pool4 PoolAleph.start [(0, 1), (1, 2), (2, 3)]) =
      .flow := by
  decide

theorem receipt_flow_overwhelm :
    classifyFlow (poolVerdicts parity pool1 PoolAleph.start poolStream) =
      .overwhelm := by
  decide

/-! ### Belief-coupled worlds: placebo and nocebo -/

/-- Change belief alone; features, ledger, and memory are untouched. -/
def shiftBelief {H A B : Type} (b' : B) (m : Mind H A B) : Mind H A B :=
  { m with belief := b' }

theorem shiftBelief_keeps_structure {H A B : Type} (b' : B) (m : Mind H A B) :
    (shiftBelief b' m).self = m.self ∧ (shiftBelief b' m).memory = m.memory :=
  ⟨rfl, rfl⟩

/-- A world whose active need depends on the actor's belief `b : B`. -/
structure BeliefWorld (H A B : Type) where
  need : B → H → A
  lesson : B → H → H → H → Bool
  separates : ∀ b x y, need b x ≠ need b y → lesson b x y x ≠ lesson b x y y

def BeliefWorld.termsAt {H A B : Type} (bw : BeliefWorld H A B) (b : B) : Terms H A :=
  ⟨bw.need b, bw.lesson b, bw.separates b⟩

def mindObstructions {H A B : Type} [DecidableEq A]
    (bw : BeliefWorld H A B) (W : List H) (m : Mind H A B) : Nat :=
  obstructions (bw.termsAt m.belief) W m.self

theorem obstructions_congr_need {H A : Type} [DecidableEq A]
    (T₁ T₂ : Terms H A) (W : List H) (σ : Aleph H) (h : T₁.need = T₂.need) :
    obstructions T₁ W σ = obstructions T₂ W σ := by
  have hpred : (fun e : H × H => decide (Mistake T₁ σ e.1 e.2)) =
      (fun e : H × H => decide (Mistake T₂ σ e.1 e.2)) := by
    funext e
    by_cases hm : Mistake T₁ σ e.1 e.2
    · have hm2 : Mistake T₂ σ e.1 e.2 := ⟨hm.1, h ▸ hm.2⟩
      rw [decide_eq_true hm, decide_eq_true hm2]
    · have hm2 : ¬ Mistake T₂ σ e.1 e.2 := fun h2 => hm ⟨h2.1, h ▸ h2.2⟩
      rw [decide_eq_false hm, decide_eq_false hm2]
  unfold obstructions pairCensus
  rw [hpred]

/-- Without belief-need coupling (`bw.need b' = bw.need m.belief`), a pure
belief shift cannot alter obstructions. -/
theorem no_placebo_without_belief_coupling {H A B : Type} [DecidableEq A]
    (bw : BeliefWorld H A B) (W : List H) (m : Mind H A B) (b' : B)
    (huncoupled : bw.need b' = bw.need m.belief) :
    mindObstructions bw W (shiftBelief b' m) = mindObstructions bw W m :=
  obstructions_congr_need (bw.termsAt b') (bw.termsAt m.belief) W m.self huncoupled

inductive Belief2 where
  | doubt
  | trust
  deriving DecidableEq, Repr

/-- Non-constant belief-coupled need on `Fin 4`: under `doubt` the actor faces
parity (`0, 2` vs `1, 3`); under `trust` the demand aligns with distinguishing
`0` from `{1, 2, 3}` (non-constant in both stances). -/
def alignedBeliefNeed4 : Belief2 → Fin 4 → Nat
  | .doubt, h => parity h
  | .trust, h => if h.val = 0 then 1 else 0

def alignedBeliefWorld4 : BeliefWorld (Fin 4) Nat Belief2 where
  need := alignedBeliefNeed4
  lesson := fun b => (Terms.byNeed (alignedBeliefNeed4 b)).lesson
  separates := fun b => (Terms.byNeed (alignedBeliefNeed4 b)).separates

def isZeroMind (b : Belief2) : Mind (Fin 4) Nat Belief2 :=
  ⟨⟨[isZero], []⟩, [], b⟩

/-- Placebo in this finite model: shifting belief from `doubt` to `trust` adds
zero features yet strictly drops active obstructions (from `4` to `0`) on a
non-constant need. -/
theorem placebo_strictly_reduces_obstructions :
    (shiftBelief .trust (isZeroMind .doubt)).self = (isZeroMind .doubt).self ∧
      mindObstructions alignedBeliefWorld4 world4 (shiftBelief .trust (isZeroMind .doubt)) = 0 ∧
      mindObstructions alignedBeliefWorld4 world4 (isZeroMind .doubt) = 4 ∧
      mindObstructions alignedBeliefWorld4 world4 (shiftBelief .trust (isZeroMind .doubt)) <
        mindObstructions alignedBeliefWorld4 world4 (isZeroMind .doubt) :=
  ⟨rfl, by decide⟩

/-- Nocebo in this finite model: shifting belief from `trust` to `doubt` erases
zero features yet strictly creates active obstructions (from `0` to `4`). -/
theorem nocebo_strictly_increases_obstructions :
    (shiftBelief .doubt (isZeroMind .trust)).self = (isZeroMind .trust).self ∧
      mindObstructions alignedBeliefWorld4 world4 (isZeroMind .trust) = 0 ∧
      mindObstructions alignedBeliefWorld4 world4 (shiftBelief .doubt (isZeroMind .trust)) = 4 ∧
      mindObstructions alignedBeliefWorld4 world4 (isZeroMind .trust) <
        mindObstructions alignedBeliefWorld4 world4 (shiftBelief .doubt (isZeroMind .trust)) :=
  ⟨rfl, by decide⟩

end BeliefAndMind

/-! ## 15. Belief-driven multi-actor games, Nash equilibrium, and social nocebo

A collection of `n` actors holds a belief profile `p : Fin n → B`, and each
actor's obstruction cost `cost i p : Nat` depends on beliefs alone. The general
structural content is `best_response_lowers_potential` and
`potential_min_is_nash`: whenever coupled costs carry an exact potential `Φ`,
strict unilateral improvements lower `Φ` and potential minimizers are pure Nash
equilibria. The two-actor `beliefCoordCost` table (`0/6/4/4`) and
`social_nocebo_nash_trap` below are an arithmetic instance on chosen payoff
constants illustrating equilibrium multiplicity; different payoff constants
yield different equilibria under the same potential-game lemmas. -/

section BeliefGames

abbrev Profile (n : Nat) (B : Type) : Type := Fin n → B

def updateProfile {n : Nat} [DecidableEq (Fin n)] {B : Type}
    (p : Profile n B) (i : Fin n) (b : B) : Profile n B :=
  fun j => if j = i then b else p j

/-- Pure Nash equilibrium (cost minimization): no single actor can strictly
lower its own obstruction cost by changing belief unilaterally. -/
def IsNashEquilibrium {n : Nat} {B : Type}
    (cost : Fin n → Profile n B → Nat) (p : Profile n B) : Prop :=
  ∀ (i : Fin n) (b : B), cost i p ≤ cost i (updateProfile p i b)

/-- Exact potential game in `Nat` form (`cost' + Φ = cost + Φ'`, avoiding
truncating subtraction). -/
def IsExactPotentialGame {n : Nat} {B : Type}
    (cost : Fin n → Profile n B → Nat) (Φ : Profile n B → Nat) : Prop :=
  ∀ (i : Fin n) (p : Profile n B) (b : B),
    cost i (updateProfile p i b) + Φ p = cost i p + Φ (updateProfile p i b)

/-- Every strict unilateral improvement strictly lowers the exact potential. -/
theorem best_response_lowers_potential {n : Nat} {B : Type}
    {cost : Fin n → Profile n B → Nat} {Φ : Profile n B → Nat}
    (hpot : IsExactPotentialGame cost Φ) {i : Fin n} {p : Profile n B} {b : B}
    (himp : cost i (updateProfile p i b) < cost i p) :
    Φ (updateProfile p i b) < Φ p := by
  have heq := hpot i p b
  omega

/-- Every local unilateral minimizer of `Φ` (including any global minimizer) is
a pure Nash equilibrium. -/
theorem potential_min_is_nash {n : Nat} {B : Type}
    {cost : Fin n → Profile n B → Nat} {Φ : Profile n B → Nat}
    (hpot : IsExactPotentialGame cost Φ) {p : Profile n B}
    (hmin : ∀ (i : Fin n) (b : B), Φ p ≤ Φ (updateProfile p i b)) :
    IsNashEquilibrium cost p := by
  intro i b
  have heq := hpot i p b
  have hle := hmin i b
  omega

/-! ### Two-actor belief coordination game and social nocebo trap -/

def otherActor (i : Fin 2) : Fin 2 :=
  if i.val = 0 then 1 else 0

/-- Two-actor belief-only obstruction cost: mutual `trust` has `0` cost; lone
`trust` against `doubt` suffers mismatch cost `6`; `doubt` pays defensive
baseline `4` regardless of partner. -/
def beliefCoordCost (i : Fin 2) (p : Profile 2 Belief2) : Nat :=
  match p i, p (otherActor i) with
  | .trust, .trust => 0
  | .trust, .doubt => 6
  | .doubt, .trust => 4
  | .doubt, .doubt => 4

def beliefCoordPotential (p : Profile 2 Belief2) : Nat :=
  match p 0, p 1 with
  | .trust, .trust => 0
  | .trust, .doubt => 4
  | .doubt, .trust => 4
  | .doubt, .doubt => 2

theorem beliefCoord_is_exact_potential :
    IsExactPotentialGame beliefCoordCost beliefCoordPotential := by
  intro i p b
  match i with
  | ⟨0, _⟩ =>
    cases hp0 : p 0 <;> cases hp1 : p 1 <;> cases b <;>
      simp [beliefCoordCost, beliefCoordPotential, updateProfile, otherActor, hp0, hp1]
  | ⟨1, _⟩ =>
    cases hp0 : p 0 <;> cases hp1 : p 1 <;> cases b <;>
      simp [beliefCoordCost, beliefCoordPotential, updateProfile, otherActor, hp0, hp1]

def allTrust : Profile 2 Belief2 := fun _ => .trust
def allDoubt : Profile 2 Belief2 := fun _ => .doubt

theorem allTrust_is_nash : IsNashEquilibrium beliefCoordCost allTrust := by
  intro i b
  match i with
  | ⟨0, _⟩ => cases b <;> simp [beliefCoordCost, updateProfile, otherActor, allTrust]
  | ⟨1, _⟩ => cases b <;> simp [beliefCoordCost, updateProfile, otherActor, allTrust]

theorem allDoubt_is_nash : IsNashEquilibrium beliefCoordCost allDoubt := by
  intro i b
  match i with
  | ⟨0, _⟩ => cases b <;> simp [beliefCoordCost, updateProfile, otherActor, allDoubt]
  | ⟨1, _⟩ => cases b <;> simp [beliefCoordCost, updateProfile, otherActor, allDoubt]

/-- Social nocebo Nash trap: `allDoubt` and `allTrust` are both pure Nash
equilibria, yet every actor pays strictly higher obstruction cost at `allDoubt`
(`4 > 0`). Unilateral 1-actor updates stay trapped at `allDoubt`, whereas a
coordinated/single-agent update moves directly to `allTrust`. -/
theorem social_nocebo_nash_trap :
    IsNashEquilibrium beliefCoordCost allDoubt ∧
      IsNashEquilibrium beliefCoordCost allTrust ∧
      (∀ i : Fin 2, beliefCoordCost i allTrust < beliefCoordCost i allDoubt) := by
  refine ⟨allDoubt_is_nash, allTrust_is_nash, ?_⟩
  intro i
  match i with
  | ⟨0, _⟩ => simp [beliefCoordCost, allTrust, allDoubt]
  | ⟨1, _⟩ => simp [beliefCoordCost, allTrust, allDoubt]

end BeliefGames

/-! ## 16. Single person versus group: when crowds act as organisms and where they diverge

1. **Organismal closure (`crowdAleph`):** Under a shared `need` and pooled
   reports/ledgers, joint crowd collisions coincide with a single `Aleph`,
   preserving `SelfProduced` and ledger repair after member feature loss.
2. **Three separations between a crowd and a single person:**
   - Distributed decoding (`crowd_decodes_while_every_member_obstructed`): each
     member alone has `4` active obstructions on XOR, while their pooled report
     has `0`.
   - Blindness of voting on conclusions (`answer_vote_blind_where_report_pooling_decodes`):
     on `xorWorld`, both members reply `some false` everywhere, so no vote over
     individual answers can decode `xorNeed`, whereas the pooled `crowdAleph`
     decodes every point.
   - Non-organismal conflict (`divergent_needs_no_shared_action` plus
     `social_nocebo_nash_trap`). -/

section CrowdVsPerson

theorem readout_eq_iff_forall {H : Type} (fs : List (H → Bool)) (a b : H) :
    readout fs a = readout fs b ↔ ∀ f ∈ fs, f a = f b :=
  ⟨fun hr _ hf => readout_mem_eq hf hr, readout_eq_of_agree⟩

def flattenFeatures {H : Type} : List (Aleph H) → List (H → Bool)
  | [] => []
  | m :: ms => m.features ++ flattenFeatures ms

def flattenLedger {H : Type} : List (Aleph H) → List (H × H)
  | [] => []
  | m :: ms => m.ledger ++ flattenLedger ms

/-- Pool a list of members into a single collective `Aleph`. -/
def crowdAleph {H : Type} (c : List (Aleph H)) : Aleph H :=
  ⟨flattenFeatures c, flattenLedger c⟩

theorem mem_flattenFeatures {H : Type} {f : H → Bool} :
    ∀ {c : List (Aleph H)}, f ∈ flattenFeatures c ↔ ∃ m ∈ c, f ∈ m.features
  | [] => by simp [flattenFeatures]
  | m :: ms => by
    unfold flattenFeatures
    rw [List.mem_append, mem_flattenFeatures]
    constructor
    · rintro (h | ⟨m', hm', hf⟩)
      · exact ⟨m, List.Mem.head ms, h⟩
      · exact ⟨m', List.mem_cons_of_mem m hm', hf⟩
    · rintro ⟨m', hm', hf⟩
      cases hm' with
      | head => exact Or.inl hf
      | tail _ h' => exact Or.inr ⟨m', h', hf⟩

/-- The pooled `crowdAleph` equates `a` and `b` iff every member equates them. -/
theorem crowd_joint_report_eq_iff {H : Type} (c : List (Aleph H)) (a b : H) :
    (crowdAleph c).report a = (crowdAleph c).report b ↔
      ∀ m ∈ c, m.report a = m.report b := by
  unfold Aleph.report crowdAleph
  dsimp
  rw [readout_eq_iff_forall]
  constructor
  · intro h m hm
    rw [readout_eq_iff_forall]
    intro f hf
    exact h f (mem_flattenFeatures.mpr ⟨m, hm, hf⟩)
  · intro h f hf
    obtain ⟨m, hm, hfm⟩ := mem_flattenFeatures.mp hf
    exact (readout_eq_iff_forall m.features a b).mp (h m hm) f hfm

/-- Joint crowd collisions under a shared `need` coincide with single-`Aleph`
collisions of `crowdAleph c`. -/
theorem crowd_joint_collision_iff {H A : Type} (c : List (Aleph H)) (need : H → A) (a b : H) :
    Collision (crowdAleph c).report need a b ↔
      (∀ m ∈ c, m.report a = m.report b) ∧ need a ≠ need b := by
  unfold Collision
  rw [crowd_joint_report_eq_iff]

/-- If every member is self-produced from its retained mistakes, so is the
pooled `crowdAleph`. -/
theorem crowd_selfProduced {H A : Type} (T : Terms H A) :
    ∀ {c : List (Aleph H)}, (∀ m ∈ c, SelfProduced T m) → SelfProduced T (crowdAleph c)
  | [], _ => rfl
  | m :: ms, h => by
    unfold SelfProduced crowdAleph flattenFeatures flattenLedger
    have hm : m.features = m.ledger.map (fun e => T.lesson e.1 e.2) :=
      h m (List.Mem.head ms)
    have hms : flattenFeatures ms = (flattenLedger ms).map (fun e => T.lesson e.1 e.2) :=
      crowd_selfProduced T (fun m' hm' => h m' (List.mem_cons_of_mem m hm'))
    rw [List.map_append, hm, hms]

/-- Organismal self-repair of a crowd: even if individual member features are
damaged or lost, rebuilding from the pooled ledger restores `crowdAleph c`. -/
theorem crowd_survives_member_damage {H A : Type} (T : Terms H A) (c : List (Aleph H))
    (hc : ∀ m ∈ c, SelfProduced T m) (damagedLedger : List (H × H))
    (hsame : damagedLedger = (crowdAleph c).ledger) :
    rebuild T damagedLedger = crowdAleph c := by
  rw [hsame]
  exact rebuild_of_selfProduced T (crowd_selfProduced T hc)

/-! ### Three mechanized separations between a group and a single person -/

def xorWorld : List (Bool × Bool) :=
  [(false, false), (true, true), (false, true), (true, false)]

def xorNeed (p : Bool × Bool) : Bool :=
  xor p.1 p.2

def actorFst : Aleph (Bool × Bool) := ⟨[Prod.fst], []⟩
def actorSnd : Aleph (Bool × Bool) := ⟨[Prod.snd], []⟩

/-- 1. Emergent distributed decoding: each member alone has `4` active
obstructions on `xorWorld`, while their pooled `crowdAleph` has `0`. -/
theorem crowd_decodes_while_every_member_obstructed :
    obstructions (Terms.byNeed xorNeed) xorWorld actorFst = 4 ∧
      obstructions (Terms.byNeed xorNeed) xorWorld actorSnd = 4 ∧
      obstructions (Terms.byNeed xorNeed) xorWorld (crowdAleph [actorFst, actorSnd]) = 0 := by
  decide

/-- On `xorWorld`, both partial observers individually answer `some false` on
every listed occasion. -/
theorem members_both_answer_constant_false :
    (∀ x ∈ xorWorld, answer (Terms.byNeed xorNeed) xorWorld actorFst x = some false) ∧
      (∀ x ∈ xorWorld, answer (Terms.byNeed xorNeed) xorWorld actorSnd x = some false) := by
  decide

/-- 2. Voting on individual conclusions fails where pooling sensory reports
succeeds: no aggregation function `vote` over the two members' individual
answers can decode `xorNeed` on `xorWorld`, whereas `crowdAleph` answers every
point accurately. -/
theorem answer_vote_blind_where_report_pooling_decodes :
    (¬ ∃ vote : Option Bool → Option Bool → Option Bool,
        ∀ x ∈ xorWorld,
          vote (answer (Terms.byNeed xorNeed) xorWorld actorFst x)
            (answer (Terms.byNeed xorNeed) xorWorld actorSnd x) = some (xorNeed x)) ∧
      (∀ x ∈ xorWorld,
        answer (Terms.byNeed xorNeed) xorWorld (crowdAleph [actorFst, actorSnd]) x =
          some (xorNeed x)) := by
  refine ⟨?_, by decide⟩
  rintro ⟨vote, hvote⟩
  obtain ⟨hfst, hsnd⟩ := members_both_answer_constant_false
  have h00 := hvote (false, false) (by decide)
  have h01 := hvote (false, true) (by decide)
  rw [hfst (false, false) (by decide), hsnd (false, false) (by decide)] at h00
  rw [hfst (false, true) (by decide), hsnd (false, true) (by decide)] at h01
  rw [h00] at h01
  cases h01

/-- 3. Divergent needs: when two members disagree on what occasion `x` needs,
no single shared action satisfies both without error. -/
theorem divergent_needs_no_shared_action {H A : Type} [DecidableEq A]
    (need₁ need₂ : H → A) (x : H) (hdiv : need₁ x ≠ need₂ x) (a : A) :
    a ≠ need₁ x ∨ a ≠ need₂ x := by
  by_cases h1 : a = need₁ x
  · exact Or.inr (fun h2 => hdiv (h1.symm.trans h2))
  · exact Or.inl h1

end CrowdVsPerson

/-! ## 17. Relativistic spaceship encounter, relative velocity, and vacuum bound `v !> c`

Can `aleph.lean` account for gravitational + kinematic time dilation between
`ship_0` (at distance `d₀` from `ship_1`) and `ship_1` (at distance `d₁` from
black hole `'G'`) when `ship_1` travels `d₁` (with `d₀ = d₁`) at subluminal
relative speed `v ≤ c` to co-locate with `ship_0` in `state_2`?

1. **Not from `<>` + distances alone (`distance_alone_does_not_force_dilation`):**
   Without a clock-rate term, a Galilean clock assigns equal readings at
   reunion (`t_ship_0 = t_ship_1`). Relativity is not derived from bare marks.
2. **On supplied exterior Schwarzschild + Lorentzian vacuum `Terms`:**
   - Cleared-denominator Schwarzschild term `dtau² r = dt² (r − rs)` refuses
     `r ≤ rs` (`horizon_or_inside_refused`) and forces `dtau₁ < dtau₀` whenever
     `rs < r₁ < r₀` (`gravitational_dilation_strict`).
   - Vacuum speed ceiling `c`: under `c² dtau² + dx² = c² dt²`, any superluminal
     step `(c · dt)² < dx²` has no proper-time witness
     (`vacuum_superluminal_no_proper_time`). Relative velocity is antisymmetric
     (`relVelNum_antisymm`), and Einstein composition satisfies
     `(c² − u₀ u₁)² − c²(u₁ − u₀)² = (c² − u₀²)(c² − u₁²) ≥ 0`, keeping
     `|v_rel| ≤ c` (`rel_velocity_not_gt_c`), unlike Galilean subtraction
     (`galilean_breaks_c_bound`).
   - **`N`-step piecewise-monotone radial quadrature & tightness:** Partitioning
     `rs < r₁ = ρ₀ < ρ₁ < ⋯ < ρ_N = r₀` into `N` monotone sub-climbs encloses
     elapsed proper ticks (`mesh_encloses_piecewise_climb`), tightens monotonically
     as meshes subdivide (`submesh_tightens_ticks`, `n_step_tightens_two_endpoint`),
     telescopes its upper-minus-lower error (`mesh_gap_telescopes`), and reaches
     arbitrary sub-tick tolerance `1 / E` (`radial_mesh_arbitrarily_tight`).
     Across `N = 1 → 2 → 3 → 4 → 8 → 16 → 41 → 123`
     (`rendezvous_quadrature_refinement_ladder`), the coarse `N = 1` transit
     bracket `[164, 4756]` (width `4592`) tightens to `[3567, 3605]` (width `38`).
   - **Co-location as an `Aleph` `Collision`:** In `state_2`, `ship_0` and
     `ship_1` share current position and rest velocity `(10086, 0)` while their
     clocks satisfy `t_ship_0 = 34945` vs. `t_ship_1 ∈ [4567, 4605]`
     (`7 * t_ship_1 < t_ship_0`). That snapshot collision blocks any
     history-free decoder and is removed in one `learn` step by adding a
     worldline-history feature (`worldline_feature_resolves_ships`). -/

section RelativisticEncounter

/-- Worldline record of a ship at an encounter state: radial distance from `'G'`,
current radial velocity numerator/denominator, cumulative distance traveled in
its history, whether its history visited deep potential near `'G'`, and
accumulated proper clock ticks. -/
structure ShipRecord where
  radiusFromG : Nat
  velNum : Int
  velDen : Nat
  traveledDist : Nat
  visitedDeepPotential : Bool
  properTicks : Nat
  deriving DecidableEq, Repr

/-- Non-forcing witness: under a Galilean clock (`dtau = dt` regardless of
radius or travel), two ships meeting at the same coordinate time record equal
clocks even though one stayed deep near `'G'` and traveled out. -/
def galileanElapsed (dt _radius : Nat) : Nat := dt

theorem distance_alone_does_not_force_dilation (dt r0 r1 : Nat) :
    galileanElapsed dt r0 = galileanElapsed dt r1 :=
  rfl

/-! ### Exterior Schwarzschild clock term (cleared denominators, zero floats) -/

/-- Cleared-denominator exterior Schwarzschild rate (compare
`Reasoning.EncounterClocks.elapsedFits`): outside horizon `rs < r` and subluminal
`p < q` (`|v|/c = p/q`), `dtau² · r · q² = dt² · (r − rs) · (q² − p²)`. -/
def schwarzschildVelFits (rs r p q dt dtau : Nat) : Bool :=
  (0 < rs) && (rs < r) && (p < q) &&
    (dtau * dtau * r * (q * q) == dt * dt * (r - rs) * (q * q - p * p))

/-- At or inside the Schwarzschild horizon (`r ≤ rs`), the exterior clock term
refuses every candidate tick count. -/
theorem horizon_or_inside_refused (rs r p q dt dtau : Nat) (hin : r ≤ rs) :
    schwarzschildVelFits rs r p q dt dtau = false := by
  unfold schwarzschildVelFits
  have hnot : ¬ (rs < r) := by omega
  simp [hnot]

/-- General gravitational time dilation on the supplied static Schwarzschild
term (`p = 0, q = 1`): for any radii `rs < r₁ < r₀` above horizon `0 < rs` and
any `0 < dt`, `dtau₁² r₁ = dt² (r₁ − rs)` and `dtau₀² r₀ = dt² (r₀ − rs)` force
`dtau₁ < dtau₀`. -/
theorem gravitational_dilation_strict {rs r1 r0 dt dtau1 dtau0 : Nat}
    (hrs : 0 < rs) (hr1 : rs < r1) (hr10 : r1 < r0) (hdt : 0 < dt)
    (h1 : dtau1 * dtau1 * r1 = dt * dt * (r1 - rs))
    (h0 : dtau0 * dtau0 * r0 = dt * dt * (r0 - rs)) :
    dtau1 < dtau0 := by
  have hr0 : rs < r0 := Nat.lt_trans hr1 hr10
  have e1 : (r1 - rs) * r0 + rs * r0 = r1 * r0 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hr1)]
  have e0 : (r0 - rs) * r1 + rs * r1 = r1 * r0 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hr0), Nat.mul_comm]
  have hmul : rs * r1 < rs * r0 := Nat.mul_lt_mul_of_pos_left hr10 hrs
  have hrad : (r1 - rs) * r0 < (r0 - rs) * r1 := by omega
  have hdt2 : 0 < dt * dt := Nat.mul_pos hdt hdt
  have hscaled : (dt * dt) * ((r1 - rs) * r0) < (dt * dt) * ((r0 - rs) * r1) :=
    Nat.mul_lt_mul_of_pos_left hrad hdt2
  have lhs_eq : (dtau1 * dtau1) * (r1 * r0) = (dt * dt) * ((r1 - rs) * r0) := by
    rw [← Nat.mul_assoc, h1, Nat.mul_assoc]
  have rhs_eq : (dtau0 * dtau0) * (r1 * r0) = (dt * dt) * ((r0 - rs) * r1) := by
    rw [Nat.mul_comm r1 r0, ← Nat.mul_assoc, h0, Nat.mul_assoc]
  rw [← lhs_eq, ← rhs_eq] at hscaled
  refine Decidable.byContradiction (fun hnot => ?_)
  have hle : dtau0 ≤ dtau1 := by omega
  have hsq : dtau0 * dtau0 ≤ dtau1 * dtau1 := Nat.mul_le_mul hle hle
  have hprod : (dtau0 * dtau0) * (r1 * r0) ≤ (dtau1 * dtau1) * (r1 * r0) :=
    Nat.mul_le_mul_right (r1 * r0) hsq
  omega

/-! ### Vacuum speed ceiling `v !> c` and relative velocity between ships -/

inductive VacuumVerdict where
  | subluminal
  | luminal
  | refusedSuperluminal
  deriving DecidableEq, Repr

/-- Classify a state-to-state transition `(dx, dt)` against vacuum ceiling `c`. -/
def checkVacuumStep (c : Nat) (dx dt : Int) : VacuumVerdict :=
  let cdt := (c : Int) * dt
  if dx * dx < cdt * cdt then .subluminal
  else if dx * dx = cdt * cdt then .luminal
  else .refusedSuperluminal

theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have hneg : 0 ≤ -z := by omega
    have heq : (-z) * (-z) = z * z := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

/-- Superluminal transitions (`(c · dt)² < dx²`) have no integer proper-time
witness under `c² dtau² + dx² = c² dt²`. -/
theorem vacuum_superluminal_no_proper_time (c : Nat) (dx dt : Int)
    (hsup : ((c : Int) * dt) * ((c : Int) * dt) < dx * dx) :
    checkVacuumStep c dx dt = .refusedSuperluminal ∧
      ¬ ∃ dtau : Int, ((c : Int) * dtau) * ((c : Int) * dtau) + dx * dx =
        ((c : Int) * dt) * ((c : Int) * dt) := by
  refine ⟨?_, ?_⟩
  · unfold checkVacuumStep
    dsimp
    have h1 : ¬ (dx * dx < ((c : Int) * dt) * ((c : Int) * dt)) := by omega
    have h2 : ¬ (dx * dx = ((c : Int) * dt) * ((c : Int) * dt)) := by omega
    rw [if_neg h1, if_neg h2]
  · rintro ⟨dtau, h⟩
    have hnn := sq_nonneg_int ((c : Int) * dtau)
    omega

/-- Galilean relative-velocity subtraction breaks the vacuum speed bound `c`:
two subluminal velocities `-3` and `3` (with `c = 5`) have `|3 - (-3)| = 6 > 5`. -/
theorem galilean_breaks_c_bound :
    (-3 : Int) * (-3) ≤ 5 * 5 ∧ (3 : Int) * 3 ≤ 5 * 5 ∧ 5 < (3 : Int) - (-3) := by
  decide

/-- Numerator and denominator of 1+1D Einstein relative velocity
`v_rel = c² (u₁ − u₀) / (c² − u₀ u₁)` between `ship_0` (`u₀`) and `ship_1` (`u₁`). -/
def relVelNum (c u0 u1 : Int) : Int := (c * c) * (u1 - u0)
def relVelDen (c u0 u1 : Int) : Int := c * c - u0 * u1

/-- Relative velocity is antisymmetric between `ship_0` and `ship_1` (swapping
ships negates the relative velocity and preserves the denominator) and vanishes
on a ship relative to itself. -/
theorem relVelNum_antisymm (c u0 u1 : Int) :
    relVelNum c u0 u1 = - relVelNum c u1 u0 ∧
      relVelDen c u0 u1 = relVelDen c u1 u0 ∧
      relVelNum c u0 u0 = 0 := by
  unfold relVelNum relVelDen
  refine ⟨?_, ?_, ?_⟩
  · rw [← Int.mul_neg, Int.neg_sub]
  · rw [Int.mul_comm u0 u1]
  · rw [Int.sub_self, Int.mul_zero]

theorem int_sub_sq (a b : Int) :
    (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

theorem mul_self_mul_comm (u0 u1 : Int) :
    (u0 * u1) * (u0 * u1) = (u0 * u0) * (u1 * u1) := by
  rw [Int.mul_assoc u0 u1 (u0 * u1), ← Int.mul_assoc u1 u0 u1,
    Int.mul_comm u1 u0, Int.mul_assoc u0 u1 u1, ← Int.mul_assoc u0 u0 (u1 * u1)]

/-- Exact polynomial identity behind the relativistic vacuum speed bound:
`(c² − u₀ u₁)² − c² (u₁ − u₀)² = (c² − u₀²)(c² − u₁²)`. -/
theorem einstein_rel_vel_sq_identity (c u0 u1 : Int) :
    relVelDen c u0 u1 * relVelDen c u0 u1 - (c * c) * ((u1 - u0) * (u1 - u0)) =
      (c * c - u0 * u0) * (c * c - u1 * u1) := by
  unfold relVelDen
  let C := c * c
  change (C - u0 * u1) * (C - u0 * u1) - C * ((u1 - u0) * (u1 - u0)) =
    (C - u0 * u0) * (C - u1 * u1)
  have h1 : (C - u0 * u1) * (C - u0 * u1) =
      C * C - C * (u0 * u1) - C * (u0 * u1) + (u0 * u0) * (u1 * u1) := by
    rw [int_sub_sq C (u0 * u1), Int.mul_comm (u0 * u1) C, mul_self_mul_comm u0 u1]
  have h2 : C * ((u1 - u0) * (u1 - u0)) =
      C * (u1 * u1) - C * (u0 * u1) - C * (u0 * u1) + C * (u0 * u0) := by
    rw [int_sub_sq u1 u0, Int.mul_comm u1 u0, Int.mul_add, Int.mul_sub, Int.mul_sub]
  have h3 : (C - u0 * u0) * (C - u1 * u1) =
      C * C - C * (u1 * u1) - C * (u0 * u0) + (u0 * u0) * (u1 * u1) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (u0 * u0) C]
    omega
  rw [h1, h2, h3]
  omega

/-- Vacuum ceiling `v_rel !> c`: whenever `|u₀| ≤ c` and `|u₁| ≤ c`, their
Einstein relative velocity satisfies `|v_rel| ≤ c` (cleared denominators:
`¬ (c² · relVelDen² < relVelNum²)`). -/
theorem rel_velocity_not_gt_c {c u0 u1 : Int}
    (hu0 : u0 * u0 ≤ c * c) (hu1 : u1 * u1 ≤ c * c) :
    ¬ ((c * c) * (relVelDen c u0 u1 * relVelDen c u0 u1) <
        relVelNum c u0 u1 * relVelNum c u0 u1) := by
  have hnn0 : 0 ≤ c * c - u0 * u0 := by omega
  have hnn1 : 0 ≤ c * c - u1 * u1 := by omega
  have hprod : 0 ≤ (c * c - u0 * u0) * (c * c - u1 * u1) := Int.mul_nonneg hnn0 hnn1
  rw [← einstein_rel_vel_sq_identity c u0 u1] at hprod
  have hnum : relVelNum c u0 u1 * relVelNum c u0 u1 =
      (c * c) * ((c * c) * ((u1 - u0) * (u1 - u0))) := by
    unfold relVelNum
    have hcomm := mul_self_mul_comm (c * c) (u1 - u0)
    rw [hcomm, Int.mul_assoc (c * c) (c * c)]
  have hC : 0 ≤ c * c := sq_nonneg_int c
  have hgap : 0 ≤ (c * c) * (relVelDen c u0 u1 * relVelDen c u0 u1 -
      (c * c) * ((u1 - u0) * (u1 - u0))) := Int.mul_nonneg hC hprod
  rw [Int.mul_sub, ← hnum] at hgap
  omega

/-! ### `N`-step piecewise-monotone radial quadrature and mesh-refinement tightness -/

theorem two_mul_sq (x : Nat) : (2 * x) * (2 * x) = 4 * (x * x) := by
  rw [Nat.mul_assoc 2 x (2 * x), ← Nat.mul_assoc x 2 x, Nat.mul_comm x 2,
    Nat.mul_assoc 2 x x, ← Nat.mul_assoc 2 2 (x * x)]

def stepSqrt (n half : Nat) : Nat :=
  let s := 2 * half
  cond (Nat.ble ((s + 1) * (s + 1)) n) (s + 1) s

/-- Constructive base-4 integer floor square root (`O(log n)` steps, zero
`Classical.choice`). -/
def isqrtAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => cond (Nat.beq n 0) 0 (stepSqrt n (isqrtAux k (n / 4)))

theorem stepSqrt_spec (n half : Nat)
    (hlo : half * half ≤ n / 4) (hhi : n / 4 < (half + 1) * (half + 1)) :
    stepSqrt n half * stepSqrt n half ≤ n ∧ n < (stepSqrt n half + 1) * (stepSqrt n half + 1) := by
  have hsq_lo : (2 * half) * (2 * half) ≤ n := by
    rw [two_mul_sq half]; omega
  have hsq_hi : n < (2 * half + 2) * (2 * half + 2) := by
    have heq : 2 * half + 2 = 2 * (half + 1) := by omega
    rw [heq, two_mul_sq (half + 1)]; omega
  unfold stepSqrt
  dsimp only
  cases hmid : Nat.ble ((2 * half + 1) * (2 * half + 1)) n with
  | true =>
    have hle : (2 * half + 1) * (2 * half + 1) ≤ n := Nat.le_of_ble_eq_true hmid
    exact ⟨hle, hsq_hi⟩
  | false =>
    have hgt : ¬ ((2 * half + 1) * (2 * half + 1) ≤ n) :=
      Nat.not_le_of_not_ble_eq_true (by simp [hmid])
    show (2 * half) * (2 * half) ≤ n ∧ n < (2 * half + 1) * (2 * half + 1)
    exact ⟨hsq_lo, by omega⟩

theorem isqrtAux_spec : ∀ (k n : Nat), n < 4 ^ k →
    isqrtAux k n * isqrtAux k n ≤ n ∧ n < (isqrtAux k n + 1) * (isqrtAux k n + 1)
  | 0, n, hlt => by
    have h1 : 4 ^ 0 = 1 := rfl
    have hn : n = 0 := by omega
    subst hn; decide
  | k + 1, n, hlt => by
    unfold isqrtAux
    cases h0 : Nat.beq n 0 with
    | true =>
      have hn : n = 0 := Nat.eq_of_beq_eq_true h0
      subst hn; simp
    | false =>
      show stepSqrt n (isqrtAux k (n / 4)) * stepSqrt n (isqrtAux k (n / 4)) ≤ n ∧
        n < (stepSqrt n (isqrtAux k (n / 4)) + 1) * (stepSqrt n (isqrtAux k (n / 4)) + 1)
      have h0' : n ≠ 0 := fun h => by subst h; cases h0
      have hpow : 4 ^ (k + 1) = 4 ^ k * 4 := Nat.pow_succ 4 k
      have hdiv : n / 4 < 4 ^ k := by omega
      obtain ⟨hlo, hhi⟩ := isqrtAux_spec k (n / 4) hdiv
      exact stepSqrt_spec n (isqrtAux k (n / 4)) hlo hhi

theorem sq_lt_four_pow : ∀ (m : Nat), m * m < 4 ^ m
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k + 3 => by
    have ih := sq_lt_four_pow (k + 2)
    have hstep : (k + 3) * (k + 3) ≤ 4 * ((k + 2) * (k + 2)) := by
      have e1 : (k + 3) * (k + 3) = k * k + 6 * k + 9 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have e2 : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [e1, e2]; omega
    have hpow : 4 ^ (k + 3) = 4 * 4 ^ (k + 2) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- Intermediate radial mesh node `ρ_k` with certified unit-ULP lower and upper
integer rate numerators `(rateLo, rateHi)` at scale `M`. -/
structure MeshNode where
  rho : Nat
  rateLo : Nat
  rateHi : Nat
  deriving DecidableEq, Repr

/-- Certified unit-ULP rate bracket `(a, b)` at resolution `M` for the local
exterior Schwarzschild + Lorentz proper-time rate at radius `r > rs`. -/
def RateBracket (rs p q M r a b : Nat) : Prop :=
  0 < rs ∧ rs < r ∧ p < q ∧ 0 < M ∧
  a * a * (r * (q * q)) ≤ M * M * (r - rs) * (q * q - p * p) ∧
  M * M * (r - rs) * (q * q - p * p) ≤ b * b * (r * (q * q)) ∧
  b ≤ a + 1

def buildNode (fuel rs p q M r : Nat) : MeshNode :=
  let num := M * M * (r - rs) * (q * q - p * p)
  let den := r * (q * q)
  let a := isqrtAux fuel (num / den)
  let b := cond (Nat.beq (a * a * den) num) a (a + 1)
  ⟨r, a, b⟩

theorem sq_lt_of_lt {p q : Nat} (h : p < q) : p * p < q * q :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left p (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_right h (by omega))

theorem le_of_sq_mul_le {a b d : Nat} (hd : 0 < d) (h : a * a * d ≤ b * b * d) : a ≤ b := by
  refine Decidable.byContradiction (fun hnot => ?_)
  have hlt : b + 1 ≤ a := by omega
  have hsq : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul hlt hlt
  have hbb : b * b < (b + 1) * (b + 1) := by
    rw [Nat.add_mul, Nat.mul_add]; omega
  have h1 : b * b * d < (b + 1) * (b + 1) * d := Nat.mul_lt_mul_of_pos_right hbb hd
  have h2 : (b + 1) * (b + 1) * d ≤ a * a * d := Nat.mul_le_mul_right d hsq
  omega

theorem lt_of_sq_mul_lt {a b d : Nat} (h : a * a * d < b * b * d) : a < b := by
  refine Decidable.byContradiction (fun hnot => ?_)
  have hle : b ≤ a := by omega
  have hsq : b * b ≤ a * a := Nat.mul_le_mul hle hle
  have h1 : b * b * d ≤ a * a * d := Nat.mul_le_mul_right d hsq
  omega

theorem rateBracket_order_and_cap {rs p q M r a b : Nat}
    (h : RateBracket rs p q M r a b) : a ≤ b ∧ b ≤ M := by
  obtain ⟨_, _, hpq, hM, hlo, hhi, _⟩ := h
  have hq : 0 < q := by omega
  have hden : 0 < r * (q * q) := Nat.mul_pos (by omega) (Nat.mul_pos hq hq)
  have hab : a ≤ b := le_of_sq_mul_le hden (Nat.le_trans hlo hhi)
  have hp2 : p * p < q * q := sq_lt_of_lt hpq
  have hsub : (r - rs) * (q * q - p * p) < r * (q * q) := by
    have h1 : (r - rs) * (q * q - p * p) < r * (q * q - p * p) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h2 : r * (q * q - p * p) ≤ r * (q * q) :=
      Nat.mul_le_mul_left r (Nat.sub_le _ _)
    omega
  have hnum : M * M * (r - rs) * (q * q - p * p) < M * M * (r * (q * q)) := by
    rw [Nat.mul_assoc (M * M)]
    exact Nat.mul_lt_mul_of_pos_left hsub (Nat.mul_pos hM hM)
  have haM : a < M := lt_of_sq_mul_lt (Nat.lt_of_le_of_lt hlo hnum)
  exact ⟨hab, by omega⟩

theorem buildNode_certified {fuel rs p q M r : Nat}
    (hrs : 0 < rs) (hr : rs < r) (hpq : p < q) (hM : 0 < M) (hfuel : M * M ≤ 4 ^ fuel) :
    RateBracket rs p q M (buildNode fuel rs p q M r).rho
      (buildNode fuel rs p q M r).rateLo (buildNode fuel rs p q M r).rateHi := by
  unfold buildNode RateBracket
  dsimp only
  have hq : 0 < q := by omega
  have hden : 0 < r * (q * q) := Nat.mul_pos (by omega) (Nat.mul_pos hq hq)
  have hp2 : p * p < q * q := sq_lt_of_lt hpq
  have hsub : (r - rs) * (q * q - p * p) < r * (q * q) := by
    have h1 : (r - rs) * (q * q - p * p) < r * (q * q - p * p) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h2 : r * (q * q - p * p) ≤ r * (q * q) :=
      Nat.mul_le_mul_left r (Nat.sub_le _ _)
    omega
  let num := M * M * (r - rs) * (q * q - p * p)
  let den := r * (q * q)
  have hnum_lt : num < M * M * den := by
    show M * M * (r - rs) * (q * q - p * p) < M * M * (r * (q * q))
    rw [Nat.mul_assoc (M * M)]
    exact Nat.mul_lt_mul_of_pos_left hsub (Nat.mul_pos hM hM)
  have hdiv_lt : num / den < M * M := by
    refine Decidable.byContradiction (fun hnot => ?_)
    have hle : M * M ≤ num / den := by omega
    have hmul : M * M * den ≤ (num / den) * den := Nat.mul_le_mul_right den hle
    have hdm : (num / den) * den ≤ num := Nat.div_mul_le_self num den
    omega
  obtain ⟨halo, hahi⟩ := isqrtAux_spec fuel (num / den) (Nat.lt_of_lt_of_le hdiv_lt hfuel)
  let a := isqrtAux fuel (num / den)
  have hlo_mul : a * a * den ≤ num :=
    Nat.le_trans (Nat.mul_le_mul_right den halo) (Nat.div_mul_le_self num den)
  have hhi_succ : num < (a + 1) * (a + 1) * den := by
    have h1 : (num / den + 1) * den ≤ (a + 1) * (a + 1) * den :=
      Nat.mul_le_mul_right den hahi
    have hmod : num % den < den := Nat.mod_lt num hden
    have hdivmod : den * (num / den) + num % den = num := Nat.div_add_mod num den
    have h2 : num < (num / den + 1) * den := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (num / den) den]
      omega
    omega
  refine ⟨hrs, hr, hpq, hM, hlo_mul, ?_, ?_⟩
  · cases heq : Nat.beq (a * a * den) num with
    | true =>
      have he : a * a * den = num := Nat.eq_of_beq_eq_true heq
      show num ≤ a * a * den; rw [he]; exact Nat.le_refl _
    | false => exact Nat.le_of_lt hhi_succ
  · cases heq : Nat.beq (a * a * den) num with
    | true => show a ≤ a + 1; omega
    | false => exact Nat.le_refl _

/-- Strict radial increase of `(r − rs) / r` makes certified rate brackets
monotone across any two radii `rs < r1 < r2`. -/
theorem rateBracket_mono {rs p q M r1 a1 b1 r2 a2 b2 : Nat}
    (h1 : RateBracket rs p q M r1 a1 b1) (h2 : RateBracket rs p q M r2 a2 b2)
    (hr12 : r1 < r2) :
    a1 < b2 ∧ a1 ≤ a2 ∧ b1 ≤ b2 := by
  obtain ⟨hrs, hr1, hpq, hM, hlo1, _, hgap1⟩ := h1
  obtain ⟨_, hr2, _, _, _, hhi2, hgap2⟩ := h2
  have e1 : (r1 - rs) * r2 + rs * r2 = r1 * r2 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hr1)]
  have e2 : (r2 - rs) * r1 + rs * r1 = r1 * r2 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hr2), Nat.mul_comm]
  have hmul : rs * r1 < rs * r2 := Nat.mul_lt_mul_of_pos_left hr12 hrs
  have hrad : (r1 - rs) * r2 < (r2 - rs) * r1 := by omega
  have hp2 : p * p < q * q := sq_lt_of_lt hpq
  have hK : 0 < (M * M) * (q * q - p * p) := Nat.mul_pos (Nat.mul_pos hM hM) (by omega)
  have hscaled : ((M * M) * (q * q - p * p)) * ((r1 - rs) * r2) <
      ((M * M) * (q * q - p * p)) * ((r2 - rs) * r1) :=
    Nat.mul_lt_mul_of_pos_left hrad hK
  have lhs_bound : (a1 * a1) * (r1 * r2 * (q * q)) ≤
      ((M * M) * (q * q - p * p)) * ((r1 - rs) * r2) := by
    have hmul1 : (a1 * a1 * (r1 * (q * q))) * r2 ≤
        (M * M * (r1 - rs) * (q * q - p * p)) * r2 := Nat.mul_le_mul_right r2 hlo1
    have eqL : (a1 * a1 * (r1 * (q * q))) * r2 = (a1 * a1) * (r1 * r2 * (q * q)) := by
      rw [Nat.mul_assoc (a1 * a1), Nat.mul_assoc r1 (q * q) r2,
        Nat.mul_comm (q * q) r2, ← Nat.mul_assoc r1 r2 (q * q)]
    have eqR : (M * M * (r1 - rs) * (q * q - p * p)) * r2 =
        ((M * M) * (q * q - p * p)) * ((r1 - rs) * r2) := by
      rw [Nat.mul_assoc (M * M) (r1 - rs) (q * q - p * p),
        Nat.mul_comm (r1 - rs) (q * q - p * p),
        ← Nat.mul_assoc (M * M) (q * q - p * p) (r1 - rs),
        Nat.mul_assoc ((M * M) * (q * q - p * p)) (r1 - rs) r2]
    rw [← eqL, ← eqR]
    exact hmul1
  have rhs_bound : ((M * M) * (q * q - p * p)) * ((r2 - rs) * r1) ≤
      (b2 * b2) * (r1 * r2 * (q * q)) := by
    have hmul2 : (M * M * (r2 - rs) * (q * q - p * p)) * r1 ≤
        (b2 * b2 * (r2 * (q * q))) * r1 := Nat.mul_le_mul_right r1 hhi2
    have eqL : (M * M * (r2 - rs) * (q * q - p * p)) * r1 =
        ((M * M) * (q * q - p * p)) * ((r2 - rs) * r1) := by
      rw [Nat.mul_assoc (M * M) (r2 - rs) (q * q - p * p),
        Nat.mul_comm (r2 - rs) (q * q - p * p),
        ← Nat.mul_assoc (M * M) (q * q - p * p) (r2 - rs),
        Nat.mul_assoc ((M * M) * (q * q - p * p)) (r2 - rs) r1]
    have eqR : (b2 * b2 * (r2 * (q * q))) * r1 = (b2 * b2) * (r1 * r2 * (q * q)) := by
      rw [Nat.mul_assoc (b2 * b2), Nat.mul_assoc r2 (q * q) r1,
        Nat.mul_comm (q * q) r1, ← Nat.mul_assoc r2 r1 (q * q), Nat.mul_comm r2 r1]
    rw [← eqL, ← eqR]
    exact hmul2
  have hab : a1 < b2 :=
    lt_of_sq_mul_lt (Nat.lt_of_le_of_lt lhs_bound (Nat.lt_of_lt_of_le hscaled rhs_bound))
  exact ⟨hab, by omega, by omega⟩

def ChainRhoLt : List MeshNode → Prop
  | u :: v :: rest => u.rho < v.rho ∧ ChainRhoLt (v :: rest)
  | _ => True

/-- Certified `N`-step radial mesh `rs < r₁ = ρ₀ < ρ₁ < ⋯ < ρ_N = r₀`. -/
def ValidRadialMesh (rs p q M : Nat) (nodes : List MeshNode) : Prop :=
  (∀ u ∈ nodes, RateBracket rs p q M u.rho u.rateLo u.rateHi) ∧ ChainRhoLt nodes

/-- Lower and upper piecewise-monotone radial quadrature sums scaled by `p · M`
(for radial transit rate `dr / dt = p / q`, so `p · dt_k = q · (ρ_{k+1} − ρ_k)`). -/
def meshScaledLo (q : Nat) : List MeshNode → Nat
  | u :: v :: rest => q * (v.rho - u.rho) * u.rateLo + meshScaledLo q (v :: rest)
  | _ => 0

def meshScaledHi (q : Nat) : List MeshNode → Nat
  | u :: v :: rest => q * (v.rho - u.rho) * v.rateHi + meshScaledHi q (v :: rest)
  | _ => 0

def meshTicksLo (p q M : Nat) (ns : List MeshNode) : Nat :=
  meshScaledLo q ns / (p * M)

def meshTicksHi (p q M : Nat) (ns : List MeshNode) : Nat :=
  (meshScaledHi q ns + p * M - 1) / (p * M)

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Cleared-denominator Schwarzschild + subluminal climb condition on one radial
sub-interval `[rLo, rHi]` traversed at coordinate radial rate `p / q`: elapsed
leg ticks `dtau` lie between the inner-shell rate at `rLo` and outer-shell rate
at `rHi`. -/
def LegClimbFits (rs p q rLo rHi dt dtau : Nat) : Prop :=
  p * dt = q * (rHi - rLo) ∧
  dt * dt * (rLo - rs) * (q * q - p * p) ≤ dtau * dtau * rLo * (q * q) ∧
  dtau * dtau * rHi * (q * q) ≤ dt * dt * (rHi - rs) * (q * q - p * p)

inductive PiecewiseClimbFits (rs p q : Nat) : List MeshNode → List Nat → List Nat → Prop where
  | single (u : MeshNode) : PiecewiseClimbFits rs p q [u] [] []
  | step {u v : MeshNode} {rest : List MeshNode} {dt dtau : Nat} {dts dtaus : List Nat} :
      LegClimbFits rs p q u.rho v.rho dt dtau →
      PiecewiseClimbFits rs p q (v :: rest) dts dtaus →
      PiecewiseClimbFits rs p q (u :: v :: rest) (dt :: dts) (dtau :: dtaus)

theorem leg_quad_encloses {rs p q M dt dtau : Nat} {u v : MeshNode}
    (hu : RateBracket rs p q M u.rho u.rateLo u.rateHi)
    (hv : RateBracket rs p q M v.rho v.rateLo v.rateHi)
    (hleg : LegClimbFits rs p q u.rho v.rho dt dtau) :
    q * (v.rho - u.rho) * u.rateLo ≤ p * M * dtau ∧
      p * M * dtau ≤ q * (v.rho - u.rho) * v.rateHi := by
  obtain ⟨hpdt, hleg_lo, hleg_hi⟩ := hleg
  obtain ⟨_, hru, hpq, _, hu_lo, _, _⟩ := hu
  obtain ⟨_, hrv, _, _, _, hv_hi, _⟩ := hv
  have hq : 0 < q := by omega
  have hden_u : 0 < u.rho * (q * q) := Nat.mul_pos (by omega) (Nat.mul_pos hq hq)
  have hden_v : 0 < v.rho * (q * q) := Nat.mul_pos (by omega) (Nat.mul_pos hq hq)
  have hdt_lo : dt * u.rateLo ≤ M * dtau := by
    apply le_of_sq_mul_le hden_u
    have eL : (dt * u.rateLo) * (dt * u.rateLo) * (u.rho * (q * q)) =
        (dt * dt) * (u.rateLo * u.rateLo * (u.rho * (q * q))) := by
      rw [Nat.mul_assoc dt u.rateLo (dt * u.rateLo), ← Nat.mul_assoc u.rateLo dt u.rateLo,
        Nat.mul_comm u.rateLo dt, Nat.mul_assoc dt u.rateLo u.rateLo,
        ← Nat.mul_assoc dt dt (u.rateLo * u.rateLo), Nat.mul_assoc (dt * dt)]
    have eM : (dt * dt) * (M * M * (u.rho - rs) * (q * q - p * p)) =
        (M * M) * (dt * dt * (u.rho - rs) * (q * q - p * p)) := by
      rw [Nat.mul_assoc (M * M) (u.rho - rs), Nat.mul_assoc (dt * dt) (u.rho - rs),
        ← Nat.mul_assoc (dt * dt) (M * M), Nat.mul_comm (dt * dt) (M * M), Nat.mul_assoc (M * M)]
    have eR : (M * dtau) * (M * dtau) * (u.rho * (q * q)) =
        (M * M) * (dtau * dtau * u.rho * (q * q)) := by
      rw [Nat.mul_assoc M dtau (M * dtau), ← Nat.mul_assoc dtau M dtau,
        Nat.mul_comm dtau M, Nat.mul_assoc M dtau dtau,
        ← Nat.mul_assoc M M (dtau * dtau), Nat.mul_assoc (M * M), Nat.mul_assoc (dtau * dtau)]
    rw [eL, eR]
    exact Nat.le_trans (Nat.mul_le_mul_left (dt * dt) hu_lo)
      (by rw [eM]; exact Nat.mul_le_mul_left (M * M) hleg_lo)
  have hdt_hi : M * dtau ≤ dt * v.rateHi := by
    apply le_of_sq_mul_le hden_v
    have eL : (M * dtau) * (M * dtau) * (v.rho * (q * q)) =
        (M * M) * (dtau * dtau * v.rho * (q * q)) := by
      rw [Nat.mul_assoc M dtau (M * dtau), ← Nat.mul_assoc dtau M dtau,
        Nat.mul_comm dtau M, Nat.mul_assoc M dtau dtau,
        ← Nat.mul_assoc M M (dtau * dtau), Nat.mul_assoc (M * M), Nat.mul_assoc (dtau * dtau)]
    have eM : (M * M) * (dt * dt * (v.rho - rs) * (q * q - p * p)) =
        (dt * dt) * (M * M * (v.rho - rs) * (q * q - p * p)) := by
      rw [Nat.mul_assoc (M * M) (v.rho - rs), Nat.mul_assoc (dt * dt) (v.rho - rs),
        ← Nat.mul_assoc (M * M) (dt * dt), Nat.mul_comm (M * M) (dt * dt), Nat.mul_assoc (dt * dt)]
    have eR : (dt * v.rateHi) * (dt * v.rateHi) * (v.rho * (q * q)) =
        (dt * dt) * (v.rateHi * v.rateHi * (v.rho * (q * q))) := by
      rw [Nat.mul_assoc dt v.rateHi (dt * v.rateHi), ← Nat.mul_assoc v.rateHi dt v.rateHi,
        Nat.mul_comm v.rateHi dt, Nat.mul_assoc dt v.rateHi v.rateHi,
        ← Nat.mul_assoc dt dt (v.rateHi * v.rateHi), Nat.mul_assoc (dt * dt)]
    rw [eL, eR]
    exact Nat.le_trans (Nat.mul_le_mul_left (M * M) hleg_hi)
      (by rw [eM]; exact Nat.mul_le_mul_left (dt * dt) hv_hi)
  refine ⟨?_, ?_⟩
  · rw [← hpdt, Nat.mul_assoc p dt u.rateLo, Nat.mul_assoc p M dtau]
    exact Nat.mul_le_mul_left p hdt_lo
  · rw [← hpdt, Nat.mul_assoc p dt v.rateHi, Nat.mul_assoc p M dtau]
    exact Nat.mul_le_mul_left p hdt_hi

theorem mesh_encloses_scaled {rs p q M : Nat} {nodes : List MeshNode} {dts dtaus : List Nat}
    (hvalid : ValidRadialMesh rs p q M nodes)
    (hclimb : PiecewiseClimbFits rs p q nodes dts dtaus) :
    meshScaledLo q nodes ≤ (p * M) * listSum dtaus ∧
      (p * M) * listSum dtaus ≤ meshScaledHi q nodes := by
  induction hclimb with
  | single _ => simp [meshScaledLo, meshScaledHi, listSum]
  | @step u v rest dt dtau dts' dtaus' hleg _ ih =>
    have hu : RateBracket rs p q M u.rho u.rateLo u.rateHi :=
      hvalid.1 u (List.Mem.head _)
    have hv : RateBracket rs p q M v.rho v.rateLo v.rateHi :=
      hvalid.1 v (List.mem_cons_of_mem u (List.Mem.head _))
    have hv_valid : ValidRadialMesh rs p q M (v :: rest) :=
      ⟨fun x hx => hvalid.1 x (List.mem_cons_of_mem u hx), hvalid.2.2⟩
    obtain ⟨ih_lo, ih_hi⟩ := ih hv_valid
    obtain ⟨leg_lo, leg_hi⟩ := leg_quad_encloses hu hv hleg
    simp only [meshScaledLo, meshScaledHi, listSum, Nat.mul_add]
    exact ⟨by omega, by omega⟩

theorem div_le_div_of_le {a b d : Nat} (h : a ≤ b) : a / d ≤ b / d := by
  by_cases hd : d = 0
  · subst hd; simp
  · refine Decidable.byContradiction (fun hnot => ?_)
    have hlt : b / d + 1 ≤ a / d := by omega
    have h1 : (b / d + 1) * d ≤ (a / d) * d := Nat.mul_le_mul_right d hlt
    have h2 : (a / d) * d ≤ a := Nat.div_mul_le_self a d
    have hmod : b % d < d := Nat.mod_lt b (by omega)
    have hdivmod : d * (b / d) + b % d = b := Nat.div_add_mod b d
    have h3 : b < (b / d + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (b / d) d]; omega
    omega

/-- Soundness of the `N`-step radial quadrature sum: for any certified mesh
`rs < r₁ = ρ₀ < ρ₁ < ⋯ < ρ_N = r₀` and any piecewise-monotone climb along its
sub-intervals, total proper ticks lie inside `[meshTicksLo, meshTicksHi]`. -/
theorem mesh_encloses_piecewise_climb {rs p q M : Nat} {nodes : List MeshNode}
    {dts dtaus : List Nat}
    (hp : 0 < p) (hM : 0 < M)
    (hvalid : ValidRadialMesh rs p q M nodes)
    (hclimb : PiecewiseClimbFits rs p q nodes dts dtaus) :
    meshTicksLo p q M nodes ≤ listSum dtaus ∧
      listSum dtaus ≤ meshTicksHi p q M nodes := by
  obtain ⟨hlo, hhi⟩ := mesh_encloses_scaled hvalid hclimb
  have hD : 0 < p * M := Nat.mul_pos hp hM
  unfold meshTicksLo meshTicksHi
  refine ⟨?_, ?_⟩
  · have hd := div_le_div_of_le (d := p * M) hlo
    have hcancel : ((p * M) * listSum dtaus) / (p * M) = listSum dtaus := by
      rw [Nat.mul_comm]; exact Nat.mul_div_cancel (listSum dtaus) hD
    omega
  · refine Decidable.byContradiction (fun hnot => ?_)
    have hlt : ((meshScaledHi q nodes + (p * M) - 1) / (p * M) + 1) ≤ listSum dtaus := by omega
    have h1 : ((meshScaledHi q nodes + (p * M) - 1) / (p * M) + 1) * (p * M) ≤
        listSum dtaus * (p * M) := Nat.mul_le_mul_right (p * M) hlt
    have hmod : (meshScaledHi q nodes + (p * M) - 1) % (p * M) < p * M :=
      Nat.mod_lt (meshScaledHi q nodes + (p * M) - 1) hD
    have hdivmod : (p * M) * ((meshScaledHi q nodes + (p * M) - 1) / (p * M)) +
        (meshScaledHi q nodes + (p * M) - 1) % (p * M) =
        meshScaledHi q nodes + (p * M) - 1 :=
      Nat.div_add_mod (meshScaledHi q nodes + (p * M) - 1) (p * M)
    have h2 : meshScaledHi q nodes + (p * M) - 1 <
        ((meshScaledHi q nodes + (p * M) - 1) / (p * M) + 1) * (p * M) := by
      rw [Nat.add_mul, Nat.one_mul,
        Nat.mul_comm ((meshScaledHi q nodes + (p * M) - 1) / (p * M)) (p * M)]
      omega
    have hcomm : listSum dtaus * (p * M) = (p * M) * listSum dtaus := Nat.mul_comm _ _
    omega

/-- `IsSubmesh coarse fine`: `fine` preserves the endpoints of `coarse` and
subdivides its intervals by inserting intermediate radial nodes. -/
inductive IsSubmesh : List MeshNode → List MeshNode → Prop where
  | single (u : MeshNode) : IsSubmesh [u] [u]
  | step {u v : MeshNode} {cRest fRest : List MeshNode} :
      IsSubmesh (v :: cRest) (v :: fRest) →
      IsSubmesh (u :: v :: cRest) (u :: v :: fRest)
  | subdivide {u w v : MeshNode} {cRest fRest : List MeshNode} :
      IsSubmesh (w :: v :: cRest) (w :: fRest) →
      IsSubmesh (u :: v :: cRest) (u :: w :: fRest)

theorem isSubmesh_subset {coarse fine : List MeshNode} (h : IsSubmesh coarse fine) :
    ∀ x ∈ coarse, x ∈ fine := by
  induction h with
  | single _ => intro x hx; exact hx
  | @step u _ _ _ _ ih =>
    intro x hx
    cases hx with
    | head => exact List.Mem.head _
    | tail _ htail => exact List.mem_cons_of_mem u (ih x htail)
  | @subdivide u w _ _ _ _ ih =>
    intro x hx
    cases hx with
    | head => exact List.Mem.head _
    | tail _ htail => exact List.mem_cons_of_mem u (ih x (List.mem_cons_of_mem w htail))

theorem isSubmesh_head_lt {u v : MeshNode} {cRest fRest : List MeshNode}
    (h : IsSubmesh (u :: v :: cRest) (u :: fRest))
    (hchain : ChainRhoLt (u :: fRest)) : u.rho < v.rho := by
  generalize e1 : (u :: v :: cRest) = cList at h
  generalize e2 : (u :: fRest) = fList at h
  induction h generalizing u v cRest fRest with
  | single _ => cases e1
  | @step _ _ _ _ _ _ =>
    injection e1 with hu hvc
    injection hvc with hv _
    injection e2 with _ hvf
    subst hu; subst hv; subst hvf
    exact hchain.1
  | @subdivide _ _ _ _ _ _ ih =>
    injection e1 with hu hvc
    injection hvc with hv hcR
    injection e2 with _ hwf
    subst hu; subst hv; subst hcR; subst hwf
    exact Nat.lt_trans hchain.1 (ih hchain.2 rfl rfl)

theorem insert_node_tightens {rs p q M : Nat} {u w v : MeshNode}
    (hu : RateBracket rs p q M u.rho u.rateLo u.rateHi)
    (hw : RateBracket rs p q M w.rho w.rateLo w.rateHi)
    (hv : RateBracket rs p q M v.rho v.rateLo v.rateHi)
    (huw : u.rho < w.rho) (hwv : w.rho < v.rho) :
    q * (v.rho - u.rho) * u.rateLo ≤
      q * (w.rho - u.rho) * u.rateLo + q * (v.rho - w.rho) * w.rateLo ∧
    q * (w.rho - u.rho) * w.rateHi + q * (v.rho - w.rho) * v.rateHi ≤
      q * (v.rho - u.rho) * v.rateHi := by
  obtain ⟨_, huw_lo, _⟩ := rateBracket_mono hu hw huw
  obtain ⟨_, _, hwv_hi⟩ := rateBracket_mono hw hv hwv
  have hsplit : q * (v.rho - u.rho) = q * (w.rho - u.rho) + q * (v.rho - w.rho) := by
    rw [← Nat.mul_add]
    have hd : (w.rho - u.rho) + (v.rho - w.rho) = v.rho - u.rho := by omega
    rw [hd]
  refine ⟨?_, ?_⟩
  · rw [hsplit, Nat.add_mul]
    have hle : q * (v.rho - w.rho) * u.rateLo ≤ q * (v.rho - w.rho) * w.rateLo :=
      Nat.mul_le_mul_left _ huw_lo
    omega
  · rw [hsplit, Nat.add_mul]
    have hle : q * (w.rho - u.rho) * w.rateHi ≤ q * (w.rho - u.rho) * v.rateHi :=
      Nat.mul_le_mul_left _ hwv_hi
    omega

theorem meshScaled_lo_le_hi {rs p q M : Nat} {nodes : List MeshNode}
    (hvalid : ValidRadialMesh rs p q M nodes) :
    meshScaledLo q nodes ≤ meshScaledHi q nodes := by
  induction nodes with
  | nil => simp [meshScaledLo, meshScaledHi]
  | cons u rest ih =>
    cases rest with
    | nil => simp [meshScaledLo, meshScaledHi]
    | cons v rs' =>
      have hu := hvalid.1 u (List.Mem.head _)
      have hv := hvalid.1 v (List.mem_cons_of_mem u (List.Mem.head _))
      have huv : u.rho < v.rho := hvalid.2.1
      have hlo_hi : u.rateLo ≤ v.rateHi := Nat.le_of_lt (rateBracket_mono hu hv huv).1
      have hleg : q * (v.rho - u.rho) * u.rateLo ≤ q * (v.rho - u.rho) * v.rateHi :=
        Nat.mul_le_mul_left _ hlo_hi
      have htail := ih ⟨fun x hx => hvalid.1 x (List.mem_cons_of_mem u hx), hvalid.2.2⟩
      simp only [meshScaledLo, meshScaledHi]
      omega

/-- Mesh refinement monotonicity (scaled sums): subdividing any radial mesh
raises the lower quadrature sum and lowers the upper quadrature sum. -/
theorem submesh_tightens_scaled {rs p q M : Nat} {coarse fine : List MeshNode}
    (hsub : IsSubmesh coarse fine) (hvalid : ValidRadialMesh rs p q M fine) :
    meshScaledLo q coarse ≤ meshScaledLo q fine ∧
      meshScaledHi q fine ≤ meshScaledHi q coarse := by
  induction hsub with
  | single _ => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @step u v _ fRest _ ih =>
    have hv : ValidRadialMesh rs p q M (v :: fRest) :=
      ⟨fun x hx => hvalid.1 x (List.mem_cons_of_mem u hx), hvalid.2.2⟩
    obtain ⟨ih_lo, ih_hi⟩ := ih hv
    simp only [meshScaledLo, meshScaledHi]
    exact ⟨by omega, by omega⟩
  | @subdivide u w v _ fRest hsub' ih =>
    have hw_valid : ValidRadialMesh rs p q M (w :: fRest) :=
      ⟨fun x hx => hvalid.1 x (List.mem_cons_of_mem u hx), hvalid.2.2⟩
    obtain ⟨ih_lo, ih_hi⟩ := ih hw_valid
    have hu := hvalid.1 u (List.Mem.head _)
    have hw := hvalid.1 w (List.mem_cons_of_mem u (List.Mem.head _))
    have hv_mem : v ∈ w :: fRest :=
      isSubmesh_subset hsub' v (List.mem_cons_of_mem w (List.Mem.head _))
    have hv := hw_valid.1 v hv_mem
    have huw : u.rho < w.rho := hvalid.2.1
    have hwv : w.rho < v.rho := isSubmesh_head_lt hsub' hw_valid.2
    obtain ⟨ins_lo, ins_hi⟩ := insert_node_tightens hu hw hv huw hwv
    simp only [meshScaledLo, meshScaledHi] at ih_lo ih_hi ⊢
    exact ⟨by omega, by omega⟩

/-- Mesh refinement monotonicity on whole proper-tick bounds. -/
theorem submesh_tightens_ticks {rs p q M : Nat} {coarse fine : List MeshNode}
    (hp : 0 < p) (hM : 0 < M)
    (hsub : IsSubmesh coarse fine) (hvalid : ValidRadialMesh rs p q M fine) :
    meshTicksLo p q M coarse ≤ meshTicksLo p q M fine ∧
      meshTicksLo p q M fine ≤ meshTicksHi p q M fine ∧
      meshTicksHi p q M fine ≤ meshTicksHi p q M coarse := by
  obtain ⟨hlo, hhi⟩ := submesh_tightens_scaled hsub hvalid
  have hmid := meshScaled_lo_le_hi hvalid
  have hD : 0 < p * M := Nat.mul_pos hp hM
  unfold meshTicksLo meshTicksHi
  exact ⟨div_le_div_of_le hlo,
    div_le_div_of_le (by omega),
    div_le_div_of_le (by omega)⟩

def lastNode (u : MeshNode) : List MeshNode → MeshNode
  | [] => u
  | v :: rest => lastNode v rest

theorem two_endpoint_isSubmesh (u v : MeshNode) :
    ∀ (rest : List MeshNode), IsSubmesh [u, lastNode v rest] (u :: v :: rest)
  | [] => .step (.single v)
  | w :: tail => .subdivide (two_endpoint_isSubmesh v w tail)

/-- Every `N`-step mesh (`N ≥ 1`) tightens the two-endpoint `[ρ₀, ρ_N]` tick
enclosure from both sides. -/
theorem n_step_tightens_two_endpoint {rs p q M : Nat} (u v : MeshNode) (rest : List MeshNode)
    (hp : 0 < p) (hM : 0 < M)
    (hvalid : ValidRadialMesh rs p q M (u :: v :: rest)) :
    meshTicksLo p q M [u, lastNode v rest] ≤ meshTicksLo p q M (u :: v :: rest) ∧
      meshTicksLo p q M (u :: v :: rest) ≤ meshTicksHi p q M (u :: v :: rest) ∧
      meshTicksHi p q M (u :: v :: rest) ≤ meshTicksHi p q M [u, lastNode v rest] :=
  submesh_tightens_ticks hp hM (two_endpoint_isSubmesh u v rest) hvalid

def MeshStepBound (drMax : Nat) : List MeshNode → Prop
  | u :: v :: rest => v.rho - u.rho ≤ drMax ∧ MeshStepBound drMax (v :: rest)
  | _ => True

theorem validMesh_end_mono {rs p q M : Nat} :
    ∀ (u : MeshNode) (rest : List MeshNode),
      ValidRadialMesh rs p q M (u :: rest) →
      u.rho ≤ (lastNode u rest).rho ∧ u.rateHi ≤ (lastNode u rest).rateHi
  | _, [], _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | u, v :: tail, hvalid => by
    have hu := hvalid.1 u (List.Mem.head _)
    have hv := hvalid.1 v (List.mem_cons_of_mem u (List.Mem.head _))
    have huv : u.rho < v.rho := hvalid.2.1
    have hhi : u.rateHi ≤ v.rateHi := (rateBracket_mono hu hv huv).2.2
    obtain ⟨ih1, ih2⟩ := validMesh_end_mono v tail
      ⟨fun x hx => hvalid.1 x (List.mem_cons_of_mem u hx), hvalid.2.2⟩
    simp only [lastNode]
    exact ⟨by omega, by omega⟩

theorem mesh_gap_telescopes_add {rs p q M drMax : Nat} :
    ∀ (u : MeshNode) (rest : List MeshNode),
      ValidRadialMesh rs p q M (u :: rest) →
      MeshStepBound drMax (u :: rest) →
      meshScaledHi q (u :: rest) ≤
        meshScaledLo q (u :: rest) +
          q * drMax * ((lastNode u rest).rateHi - u.rateHi) +
          q * ((lastNode u rest).rho - u.rho)
  | _, [], _, _ => by simp [meshScaledHi, meshScaledLo]
  | u, v :: tail, hvalid, hstep => by
    have hu := hvalid.1 u (List.Mem.head _)
    have hv := hvalid.1 v (List.mem_cons_of_mem u (List.Mem.head _))
    have huv : u.rho < v.rho := hvalid.2.1
    have hhi_uv : u.rateHi ≤ v.rateHi := (rateBracket_mono hu hv huv).2.2
    have hgap_u : u.rateHi ≤ u.rateLo + 1 := hu.2.2.2.2.2.2
    have hv_valid : ValidRadialMesh rs p q M (v :: tail) :=
      ⟨fun x hx => hvalid.1 x (List.mem_cons_of_mem u hx), hvalid.2.2⟩
    obtain ⟨hend_rho, hend_hi⟩ := validMesh_end_mono v tail hv_valid
    have ih := mesh_gap_telescopes_add v tail hv_valid hstep.2
    have hrate_split : v.rateHi ≤ (v.rateHi - u.rateHi) + u.rateLo + 1 := by omega
    have hleg1 : q * (v.rho - u.rho) * v.rateHi ≤
        q * (v.rho - u.rho) * ((v.rateHi - u.rateHi) + u.rateLo + 1) :=
      Nat.mul_le_mul_left _ hrate_split
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hleg1
    have hdr : q * (v.rho - u.rho) ≤ q * drMax := Nat.mul_le_mul_left q hstep.1
    have hleg2 : q * (v.rho - u.rho) * (v.rateHi - u.rateHi) ≤
        (q * drMax) * (v.rateHi - u.rateHi) := Nat.mul_le_mul_right _ hdr
    have htel_hi : (q * drMax) * (v.rateHi - u.rateHi) +
        (q * drMax) * ((lastNode v tail).rateHi - v.rateHi) =
        (q * drMax) * ((lastNode v tail).rateHi - u.rateHi) := by
      rw [← Nat.mul_add]
      have hd : (v.rateHi - u.rateHi) + ((lastNode v tail).rateHi - v.rateHi) =
          (lastNode v tail).rateHi - u.rateHi := by omega
      rw [hd]
    have htel_rho : q * (v.rho - u.rho) + q * ((lastNode v tail).rho - v.rho) =
        q * ((lastNode v tail).rho - u.rho) := by
      rw [← Nat.mul_add]
      have hd : (v.rho - u.rho) + ((lastNode v tail).rho - v.rho) =
          (lastNode v tail).rho - u.rho := by omega
      rw [hd]
    simp only [meshScaledHi, meshScaledLo, lastNode]
    omega

/-- Exact telescoping bound on the upper-minus-lower quadrature gap of any
`N`-step mesh with maximum radial step `drMax`. -/
theorem mesh_gap_telescopes {rs p q M drMax : Nat} (u : MeshNode) (rest : List MeshNode)
    (hvalid : ValidRadialMesh rs p q M (u :: rest))
    (hstep : MeshStepBound drMax (u :: rest)) :
    meshScaledHi q (u :: rest) - meshScaledLo q (u :: rest) ≤
      q * drMax * ((lastNode u rest).rateHi - u.rateHi) +
        q * ((lastNode u rest).rho - u.rho) := by
  have h := mesh_gap_telescopes_add u rest hvalid hstep
  omega

def buildArithmeticMesh (fuel rs p q M rhoStart dr : Nat) : Nat → List MeshNode
  | 0 => [buildNode fuel rs p q M rhoStart]
  | k + 1 =>
    buildNode fuel rs p q M rhoStart ::
      buildArithmeticMesh fuel rs p q M (rhoStart + dr) dr k

theorem buildArithmeticMesh_nonempty (fuel rs p q M rhoStart dr : Nat) :
    ∀ (k : Nat), ∃ rest,
      buildArithmeticMesh fuel rs p q M rhoStart dr k =
        buildNode fuel rs p q M rhoStart :: rest ∧
      lastNode (buildNode fuel rs p q M rhoStart) rest =
        buildNode fuel rs p q M (rhoStart + k * dr)
  | 0 => ⟨[], rfl, by simp [lastNode]⟩
  | k + 1 => by
    obtain ⟨rest', heq, hlast⟩ :=
      buildArithmeticMesh_nonempty fuel rs p q M (rhoStart + dr) dr k
    refine ⟨buildNode fuel rs p q M (rhoStart + dr) :: rest', ?_, ?_⟩
    · simp only [buildArithmeticMesh, heq]
    · simp only [lastNode]
      rw [hlast]
      have hr : (rhoStart + dr) + k * dr = rhoStart + (k + 1) * dr := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hr]

theorem buildArithmeticMesh_valid {fuel rs p q M dr : Nat}
    (hrs : 0 < rs) (hpq : p < q) (hM : 0 < M) (hfuel : M * M ≤ 4 ^ fuel) (hdr : 0 < dr) :
    ∀ (k rhoStart : Nat), rs < rhoStart →
      ValidRadialMesh rs p q M (buildArithmeticMesh fuel rs p q M rhoStart dr k) ∧
        MeshStepBound dr (buildArithmeticMesh fuel rs p q M rhoStart dr k)
  | 0, rhoStart, hr => by
    refine ⟨⟨?_, trivial⟩, trivial⟩
    intro u hu
    cases hu with
    | head => exact buildNode_certified hrs hr hpq hM hfuel
    | tail _ h => nomatch h
  | k + 1, rhoStart, hr => by
    obtain ⟨ih_val, ih_step⟩ :=
      buildArithmeticMesh_valid hrs hpq hM hfuel hdr k (rhoStart + dr) (by omega)
    obtain ⟨rest', heq, _⟩ := buildArithmeticMesh_nonempty fuel rs p q M (rhoStart + dr) dr k
    simp only [buildArithmeticMesh]
    rw [heq] at ih_val ih_step ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u hu
      cases hu with
      | head => exact buildNode_certified hrs hr hpq hM hfuel
      | tail _ htail => exact ih_val.1 u htail
    · exact ⟨by unfold buildNode; dsimp only; omega, ih_val.2⟩
    · exact ⟨by unfold buildNode; dsimp only; omega, ih_step⟩

/-- Constructive tightness theorem: for any exterior radial climb `0 < rs < r1 < r0`,
any subluminal speed `0 < p < q`, and any precision target `E > 0` (tolerance
`1 / E` of a proper tick), scaling radial units by `L = 2 · E · q · (r0 − r1)` with
`L` uniform steps and rate resolution `M = L` yields a certified `L`-step radial
mesh whose upper-minus-lower quadrature gap is at most `1 / E` of one tick
(`E · (meshScaledHi − meshScaledLo) ≤ L · p · M`). -/
theorem radial_mesh_arbitrarily_tight {rs r1 r0 p q : Nat}
    (hrs : 0 < rs) (hr1 : rs < r1) (hr10 : r1 < r0) (hp : 0 < p) (hpq : p < q)
    (E : Nat) (hE : 0 < E) :
    let L := 2 * E * q * (r0 - r1)
    let nodes := buildArithmeticMesh L (L * rs) p q L (L * r1) (r0 - r1) L
    ValidRadialMesh (L * rs) p q L nodes ∧
      E * (meshScaledHi q nodes - meshScaledLo q nodes) ≤ L * p * L := by
  have hq : 0 < q := by omega
  have hdr : 0 < r0 - r1 := by omega
  let L := 2 * E * q * (r0 - r1)
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hE) hq) hdr
  have hLrs : 0 < L * rs := Nat.mul_pos hL hrs
  have hLr1 : L * rs < L * r1 := Nat.mul_lt_mul_of_pos_left hr1 hL
  have hfuel : L * L ≤ 4 ^ L := Nat.le_of_lt (sq_lt_four_pow L)
  obtain ⟨hval, hstep⟩ :=
    buildArithmeticMesh_valid (p := p) (q := q) hLrs hpq hL hfuel hdr L (L * r1) hLr1
  obtain ⟨rest, heq, hlast⟩ :=
    buildArithmeticMesh_nonempty L (L * rs) p q L (L * r1) (r0 - r1) L
  refine ⟨hval, ?_⟩
  rw [heq] at hval hstep ⊢
  have htel := mesh_gap_telescopes (buildNode L (L * rs) p q L (L * r1)) rest hval hstep
  rw [hlast] at htel
  have hend_cert : RateBracket (L * rs) p q L
      (buildNode L (L * rs) p q L (L * r1 + L * (r0 - r1))).rho
      (buildNode L (L * rs) p q L (L * r1 + L * (r0 - r1))).rateLo
      (buildNode L (L * rs) p q L (L * r1 + L * (r0 - r1))).rateHi :=
    buildNode_certified hLrs (by omega) hpq hL hfuel
  have hend_cap : (buildNode L (L * rs) p q L (L * r1 + L * (r0 - r1))).rateHi ≤ L :=
    (rateBracket_order_and_cap hend_cert).2
  have hspan_rho : (buildNode L (L * rs) p q L (L * r1 + L * (r0 - r1))).rho -
      (buildNode L (L * rs) p q L (L * r1)).rho = L * (r0 - r1) := by
    show (L * r1 + L * (r0 - r1)) - L * r1 = L * (r0 - r1)
    omega
  rw [hspan_rho] at htel
  have hrate_diff : (buildNode L (L * rs) p q L (L * r1 + L * (r0 - r1))).rateHi -
      (buildNode L (L * rs) p q L (L * r1)).rateHi ≤ L := by omega
  have h1 : q * (r0 - r1) * ((buildNode L (L * rs) p q L (L * r1 + L * (r0 - r1))).rateHi -
      (buildNode L (L * rs) p q L (L * r1)).rateHi) ≤ q * (r0 - r1) * L :=
    Nat.mul_le_mul_left _ hrate_diff
  have h2 : q * (L * (r0 - r1)) = q * (r0 - r1) * L := by
    rw [← Nat.mul_assoc q L (r0 - r1), Nat.mul_comm q L, Nat.mul_assoc L q (r0 - r1),
      Nat.mul_comm L (q * (r0 - r1))]
  have hgap_bound :
      meshScaledHi q (buildNode L (L * rs) p q L (L * r1) :: rest) -
        meshScaledLo q (buildNode L (L * rs) p q L (L * r1) :: rest) ≤
      (2 * q * (r0 - r1)) * L := by
    have hsum : q * (r0 - r1) * L + q * (r0 - r1) * L = (2 * q * (r0 - r1)) * L := by
      rw [← Nat.two_mul, ← Nat.mul_assoc 2 (q * (r0 - r1)) L, Nat.mul_assoc 2 q (r0 - r1)]
    omega
  have hEmul :
      E * (meshScaledHi q (buildNode L (L * rs) p q L (L * r1) :: rest) -
        meshScaledLo q (buildNode L (L * rs) p q L (L * r1) :: rest)) ≤
      E * ((2 * q * (r0 - r1)) * L) := Nat.mul_le_mul_left E hgap_bound
  have hEL : E * ((2 * q * (r0 - r1)) * L) = L * L := by
    show E * ((2 * q * (r0 - r1)) * L) = (2 * E * q * (r0 - r1)) * L
    rw [← Nat.mul_assoc E (2 * q * (r0 - r1)) L]
    have he : E * (2 * q * (r0 - r1)) = 2 * E * q * (r0 - r1) := by
      rw [← Nat.mul_assoc E (2 * q) (r0 - r1), ← Nat.mul_assoc E 2 q, Nat.mul_comm E 2]
    rw [he]
  rw [hEL] at hEmul
  have hpL : L * L ≤ L * p * L := by
    have h1p : L ≤ L * p := by
      have := Nat.mul_le_mul_left L hp
      simpa using this
    exact Nat.mul_le_mul_right L h1p
  exact Nat.le_trans hEmul hpL

def buildUniformMesh (fuel rs p q M r1 r0 N : Nat) : List MeshNode :=
  (List.range (N + 1)).map (fun k =>
    let r := if k = N then r0 else r1 + (k * (r0 - r1)) / N
    buildNode fuel rs p q M r)

def meshJoin : List MeshNode → List MeshNode → List MeshNode
  | [], ys => ys
  | u :: rest, ys =>
    match rest with
    | [] => ys
    | _ :: _ => u :: meshJoin rest ys

/-- Compositional additivity of the lower and upper radial quadrature sums when
joining two contiguous meshes at a shared boundary node. -/
theorem meshScaled_join (q : Nat) (u : MeshNode) (aRest : List MeshNode)
    (bHead : MeshNode) (bRest : List MeshNode) :
    lastNode u aRest = bHead →
      meshScaledLo q (meshJoin (u :: aRest) (bHead :: bRest)) =
        meshScaledLo q (u :: aRest) + meshScaledLo q (bHead :: bRest) ∧
      meshScaledHi q (meshJoin (u :: aRest) (bHead :: bRest)) =
        meshScaledHi q (u :: aRest) + meshScaledHi q (bHead :: bRest) := by
  induction aRest generalizing u with
  | nil =>
    intro hlast
    change u = bHead at hlast
    subst hlast
    exact ⟨(Nat.zero_add _).symm, (Nat.zero_add _).symm⟩
  | cons v tail ih =>
    intro hlast
    cases tail with
    | nil =>
      change v = bHead at hlast
      subst hlast
      show q * (v.rho - u.rho) * u.rateLo + meshScaledLo q (v :: bRest) =
          (q * (v.rho - u.rho) * u.rateLo + 0) + meshScaledLo q (v :: bRest) ∧
        q * (v.rho - u.rho) * v.rateHi + meshScaledHi q (v :: bRest) =
          (q * (v.rho - u.rho) * v.rateHi + 0) + meshScaledHi q (v :: bRest)
      rw [Nat.add_zero, Nat.add_zero]
      exact ⟨rfl, rfl⟩
    | cons w tail' =>
      obtain ⟨ih_lo, ih_hi⟩ := ih v hlast
      show q * (v.rho - u.rho) * u.rateLo +
            meshScaledLo q (meshJoin (v :: w :: tail') (bHead :: bRest)) =
          (q * (v.rho - u.rho) * u.rateLo + meshScaledLo q (v :: w :: tail')) +
            meshScaledLo q (bHead :: bRest) ∧
        q * (v.rho - u.rho) * v.rateHi +
            meshScaledHi q (meshJoin (v :: w :: tail') (bHead :: bRest)) =
          (q * (v.rho - u.rho) * v.rateHi + meshScaledHi q (v :: w :: tail')) +
            meshScaledHi q (bHead :: bRest)
      exact ⟨by rw [ih_lo, Nat.add_assoc], by rw [ih_hi, Nat.add_assoc]⟩

theorem buildArithmeticMesh_split (fuel rs p q M : Nat) (dr : Nat) (a b : Nat) :
    ∀ (rhoStart : Nat),
      meshJoin (buildArithmeticMesh fuel rs p q M rhoStart dr a)
        (buildArithmeticMesh fuel rs p q M (rhoStart + a * dr) dr b) =
        buildArithmeticMesh fuel rs p q M rhoStart dr (a + b) := by
  induction a with
  | zero =>
    intro rhoStart
    simp [buildArithmeticMesh, meshJoin]
  | succ a' ih =>
    intro rhoStart
    cases a' with
    | zero =>
      have h1 : (0 + 1) * dr = dr := by rw [Nat.zero_add, Nat.one_mul]
      have h2 : 0 + 1 + b = b + 1 := by omega
      rw [h1, h2]
      rfl
    | succ a'' =>
      have ih' := ih (rhoStart + dr)
      have hr : (rhoStart + dr) + (a'' + 1) * dr = rhoStart + (a'' + 2) * dr := by
        rw [Nat.add_mul a'' 1 dr, Nat.add_mul a'' 2 dr, Nat.one_mul]
        omega
      rw [hr] at ih'
      have hsum : a'' + 2 + b = (a'' + 1 + b) + 1 := by omega
      rw [hsum]
      change buildNode fuel rs p q M rhoStart ::
          meshJoin (buildArithmeticMesh fuel rs p q M (rhoStart + dr) dr (a'' + 1))
            (buildArithmeticMesh fuel rs p q M (rhoStart + (a'' + 2) * dr) dr b) =
        buildNode fuel rs p q M rhoStart ::
          buildArithmeticMesh fuel rs p q M (rhoStart + dr) dr (a'' + 1 + b)
      rw [ih']

/-! ### Concrete `state_1 → state_2` black-hole `'G'` spaceship rendezvous -/

def rendezvousExactBracket (N M : Nat) : Nat × Nat :=
  let ns := buildArithmeticMesh 18 5040 3 5 M 5043 (5043 / N) N
  (meshTicksLo 3 5 M ns, meshTicksHi 3 5 M ns)

def rendezvousUniformBracket (N M : Nat) : Nat × Nat :=
  let ns := buildUniformMesh 18 5040 3 5 M 5043 10086 N
  (meshTicksLo 3 5 M ns, meshTicksHi 3 5 M ns)

def block41Lo (rhoStart : Nat) : Nat :=
  meshScaledLo 5 (buildArithmeticMesh 18 5040 3 5 205000 rhoStart 41 41)

def block41Hi (rhoStart : Nat) : Nat :=
  meshScaledHi 5 (buildArithmeticMesh 18 5040 3 5 205000 rhoStart 41 41)

theorem rendezvous_123_exact_enclosure :
    rendezvousExactBracket 123 205000 = (3567, 3605) := by
  unfold rendezvousExactBracket
  have hdiv : 5043 / 123 = 41 := by decide
  rw [hdiv]
  have hsplit1 : buildArithmeticMesh 18 5040 3 5 205000 5043 41 123 =
      meshJoin (buildArithmeticMesh 18 5040 3 5 205000 5043 41 41)
        (buildArithmeticMesh 18 5040 3 5 205000 (5043 + 41 * 41) 41 82) :=
    (buildArithmeticMesh_split 18 5040 3 5 205000 41 41 82 5043).symm
  have hsplit2 : buildArithmeticMesh 18 5040 3 5 205000 6724 41 82 =
      meshJoin (buildArithmeticMesh 18 5040 3 5 205000 6724 41 41)
        (buildArithmeticMesh 18 5040 3 5 205000 (6724 + 41 * 41) 41 41) :=
    (buildArithmeticMesh_split 18 5040 3 5 205000 41 41 41 6724).symm
  obtain ⟨r1, e1, l1⟩ := buildArithmeticMesh_nonempty 18 5040 3 5 205000 5043 41 41
  obtain ⟨r2, e2, l2⟩ := buildArithmeticMesh_nonempty 18 5040 3 5 205000 6724 41 41
  obtain ⟨r3, e3, _⟩ := buildArithmeticMesh_nonempty 18 5040 3 5 205000 8405 41 41
  obtain ⟨r23, e23, _⟩ := buildArithmeticMesh_nonempty 18 5040 3 5 205000 6724 41 82
  have j1 : meshScaledLo 5 (buildArithmeticMesh 18 5040 3 5 205000 5043 41 123) =
      block41Lo 5043 + meshScaledLo 5 (buildArithmeticMesh 18 5040 3 5 205000 6724 41 82) ∧
      meshScaledHi 5 (buildArithmeticMesh 18 5040 3 5 205000 5043 41 123) =
      block41Hi 5043 + meshScaledHi 5 (buildArithmeticMesh 18 5040 3 5 205000 6724 41 82) := by
    rw [hsplit1]; unfold block41Lo block41Hi
    change meshScaledLo 5 (meshJoin (buildArithmeticMesh 18 5040 3 5 205000 5043 41 41)
      (buildArithmeticMesh 18 5040 3 5 205000 6724 41 82)) = _ ∧ _
    rw [e1, e23]
    exact meshScaled_join 5 _ r1 _ r23 l1
  have j2 : meshScaledLo 5 (buildArithmeticMesh 18 5040 3 5 205000 6724 41 82) =
      block41Lo 6724 + block41Lo 8405 ∧
      meshScaledHi 5 (buildArithmeticMesh 18 5040 3 5 205000 6724 41 82) =
      block41Hi 6724 + block41Hi 8405 := by
    rw [hsplit2]; unfold block41Lo block41Hi
    change meshScaledLo 5 (meshJoin (buildArithmeticMesh 18 5040 3 5 205000 6724 41 41)
      (buildArithmeticMesh 18 5040 3 5 205000 8405 41 41)) = _ ∧ _
    rw [e2, e3]
    exact meshScaled_join 5 _ r2 _ r3 l2
  dsimp only
  unfold meshTicksLo meshTicksHi
  rw [j1.1, j2.1, j1.2, j2.2]
  have b1 : (block41Lo 5043, block41Hi 5043) = (478287550, 494300920) := by decide
  have b2 : (block41Lo 6724, block41Hi 6724) = (789049920, 793505800) := by decide
  have b3 : (block41Lo 8405, block41Hi 8405) = (926387210, 928902970) := by decide
  have b1l : block41Lo 5043 = 478287550 := congrArg Prod.fst b1
  have b1h : block41Hi 5043 = 494300920 := congrArg Prod.snd b1
  have b2l : block41Lo 6724 = 789049920 := congrArg Prod.fst b2
  have b2h : block41Hi 6724 = 793505800 := congrArg Prod.snd b2
  have b3l : block41Lo 8405 = 926387210 := congrArg Prod.fst b3
  have b3h : block41Hi 8405 = 928902970 := congrArg Prod.snd b3
  rw [b1l, b2l, b3l, b1h, b2h, b3h]

/-- Monotone refinement ladder of the `N`-step radial quadrature enclosure across
`N = 1, 2, 3, 4, 8, 16, 41, 123` over `5043 = ρ₀ < ⋯ < ρ_N = 10086`:
the coarse `N = 1` bracket `[164, 4756]` (width `4592`) tightens step by step to
`[3567, 3605]` (width `38` ticks, `< 0.46%` of `dt_move = 8405`). -/
theorem rendezvous_quadrature_refinement_ladder :
    rendezvousExactBracket 1 205 = (164, 4756) ∧
    rendezvousUniformBracket 2 20500 = (2024, 4321) ∧
    rendezvousExactBracket 3 20500 = (2594, 4126) ∧
    rendezvousUniformBracket 4 20500 = (2865, 4014) ∧
    rendezvousUniformBracket 8 20500 = (3248, 3823) ∧
    rendezvousUniformBracket 16 20500 = (3425, 3714) ∧
    rendezvousExactBracket 41 20500 = (3526, 3639) ∧
    rendezvousExactBracket 123 205000 = (3567, 3605) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    rendezvous_123_exact_enclosure⟩

/-- Exact integer parameters with `N`-step piecewise-monotone radial quadrature:
* Black hole `'G'` Schwarzschild scale: `rs = 5040`.
* `state_1`: `ship_1` is at distance `d₁ = 5043` from `'G'` (`(5043 - 5040)/5043 = (1/41)²`),
  and `ship_0` is at distance `d₀ = 5043` farther out (`r₀ = 10086`,
  `(10086 - 5040)/10086 = (29/41)²`).
* Dwell window `dt_hold = 41000` (`v = 0`): `ship_0` ticks `29000`, `ship_1` ticks `1000`.
* Transit `state_1 → state_2`: `ship_1` travels distance `dx = d₁ = 5043` in
  `dt_move = 8405` at subluminal relative speed `v/c = 3/5` (`3 < 5`, `v !> c`),
  arriving co-located with `ship_0` at `r₀ = 10086`.
* Partitioning the climb `5043 = ρ₀ < ρ₁ < ⋯ < ρ_{123} = 10086` into `N = 123`
  steps of `Δρ = 41` tightens the `N = 1` bracket `[164, 4756]` to `[3567, 3605]`,
  so total `t_ship_1 ∈ [4567, 4605]` while `t_ship_0 = 29000 + 5945 = 34945`
  (`7 * t_ship_1 < t_ship_0` across the entire quadrature bracket). -/
theorem spaceship_rendezvous_dilation :
    -- Hold phase (`state_1`)
    schwarzschildVelFits 5040 10086 0 1 41000 29000 = true ∧
    schwarzschildVelFits 5040 5043 0 1 41000 1000 = true ∧
    -- Transit phase (`state_1 → state_2`, travel `dx = 5043`, speed `3/5 ≤ 1`)
    checkVacuumStep 1 5043 8405 = .subluminal ∧
    5043 + 5043 = 10086 ∧
    schwarzschildVelFits 5040 10086 0 1 8405 5945 = true ∧
    -- N = 1 coarse bracket refined by N = 123 piecewise-monotone radial quadrature
    rendezvousExactBracket 1 205 = (164, 4756) ∧
    rendezvousExactBracket 123 205000 = (3567, 3605) ∧
    -- At `state_2` reunion: `t_ship_0 = 34945 >> t_ship_1` across `[4567, 4605]`
    7 * (1000 + 3605) < 29000 + 5945 ∧
    7 * (1000 + 3567) < 29000 + 5945 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    rendezvous_123_exact_enclosure, by decide, by decide⟩

/-- `state_1` records after the hold window (`d₁ = 5043`, `d₀ = 5043`,
`r₀ = d₁ + d₀ = 10086`), before `ship_1` departs. -/
def ship0State1 : ShipRecord := ⟨10086, 0, 1, 0, false, 29000⟩
def ship1State1 : ShipRecord := ⟨5043, 0, 1, 0, true, 1000⟩

/-- `state_1 → state_2` transition: `ship_0` holds station at `r₀ = 10086`
(`+5945` ticks), while `ship_1` adds outward travel `d₁ = 5043` at relative
speed `v/c = 3/5` (`3 ≤ 5`, `v !> c`), co-locating at `10086` and braking to
relative rest (`+3605` `N = 123` quadrature upper-bound ticks, total `4605`). -/
def ship0State2 : ShipRecord :=
  { ship0State1 with properTicks := ship0State1.properTicks + 5945 }

def ship1State2 : ShipRecord :=
  { ship1State1 with
    radiusFromG := ship1State1.radiusFromG + 5043
    traveledDist := ship1State1.traveledDist + 5043
    properTicks := ship1State1.properTicks + 3605 }

/-- Concrete relative-velocity witness for `state_1 → state_2` transit (scaled
so `c = 5`, `u₀ = 0`, `u₁ = 3`, and also under a subluminal frame boost to
`u₀ = -3`, `u₁ = 3`): relative velocity is antisymmetric between `ship_0` and
`ship_1` and never exceeds `c` (`¬ (c² · relVelDen² < relVelNum²)`). -/
theorem rendezvous_relative_velocity_within_c :
    ship1State2.radiusFromG = ship0State2.radiusFromG ∧
    ship1State2.traveledDist = 5043 ∧
    relVelNum 5 0 3 = - relVelNum 5 3 0 ∧
    ¬ ((5 * 5 : Int) * (relVelDen 5 0 3 * relVelDen 5 0 3) <
        relVelNum 5 0 3 * relVelNum 5 0 3) ∧
    ¬ ((5 * 5 : Int) * (relVelDen 5 (-3) 3 * relVelDen 5 (-3) 3) <
        relVelNum 5 (-3) 3 * relVelNum 5 (-3) 3) := by
  decide

/-- Memoryless snapshot features at `state_2` (current co-located position and
current relative-rest velocity only, ignoring worldline travel history). -/
def snapshotFeatures : List (ShipRecord → Bool) :=
  [fun s => decide (s.radiusFromG = 10086), fun s => decide (s.velNum = 0)]

def snapshotAleph : Aleph ShipRecord := ⟨snapshotFeatures, []⟩

/-- At `state_2` co-location, `ship_0` and `ship_1` have identical memoryless
snapshot reports (`[true, true]`) yet distinct clock readings (`34945 ≠ 4605`,
with `7 * 4605 < 34945`): a witnessed `Collision` that blocks every history-free
decoder and forces a typed `.refused` verdict if the feature pool lacks
worldline history. -/
theorem colocated_ships_collide_without_history :
    Collision snapshotAleph.report ShipRecord.properTicks ship0State2 ship1State2 ∧
    (¬ ∃ decode : List Bool → Nat,
        ∀ s : ShipRecord, decode (snapshotAleph.report s) = s.properTicks) ∧
    poolVerdict ShipRecord.properTicks snapshotFeatures ⟨snapshotAleph, []⟩
      (ship0State2, ship1State2) = .refused := by
  have hc : Collision snapshotAleph.report ShipRecord.properTicks ship0State2 ship1State2 := by
    decide
  exact ⟨hc, collision_blocks_decoder hc, by decide⟩

/-- Worldline-history features (whether the ship visited deep potential near
`'G'` or added `d₁ = 5043` of travel to its history). Adding worldline history
via Rule 2 (`Rule.addStructure`) removes the co-located clock collision via
Rule 1 (`Rule.removeObstruction`), dropping active gaps on `[ship0State2, ship1State2]`
from `2` to `0`. -/
def worldlinePool : List (ShipRecord → Bool) :=
  [ShipRecord.visitedDeepPotential, fun s => decide (s.traveledDist = 5043)]

theorem worldline_feature_resolves_ships :
    poolVerdict ShipRecord.properTicks worldlinePool ⟨snapshotAleph, []⟩
      (ship0State2, ship1State2) = .resolved ∧
    gaps ShipRecord.properTicks [ship0State2, ship1State2] ⟨snapshotAleph, []⟩ = 2 ∧
    gaps ShipRecord.properTicks [ship0State2, ship1State2]
      (poolLearn ShipRecord.properTicks worldlinePool ⟨snapshotAleph, []⟩
        (ship0State2, ship1State2)) = 0 ∧
    ¬ Collision
        (poolLearn ShipRecord.properTicks worldlinePool ⟨snapshotAleph, []⟩
          (ship0State2, ship1State2)).self.report
        ShipRecord.properTicks ship0State2 ship1State2 ∧
    steps (Terms.byNeed ShipRecord.properTicks) snapshotAleph (ship0State2, ship1State2) =
      [.addStructure, .addStructure, .removeObstruction] := by
  decide

end RelativisticEncounter

/-! ## 18. Second-order pool growth from retained residuals (climbing from `<>` + `[]`)

In §5 and §11 the feature pool is supplied in advance. Here the learner begins
at `<>` with an **empty** feature pool (`pool = []`). On each pass over an
encounter stream:
1. First-order pass (`poolLive`): unseparated collisions emit `PoolVerdict.refused`
   and accumulate in `residual`.
2. Second-order step (`promoteResidual`): if `residual` is non-empty, take its
   head witness `r = (a, b)` and — without reading `need` — mint the point
   distinguisher `fun h => decide (h = r.1)` (the distinctness/identity rung of
   §3, using host `DecidableEq H`), add it to `pool` (Rule 2 on the pool), and
   resolve `r` (Rule 2 + Rule 1 on `learner`).

What is eliminated from `Terms`: any pre-supplied feature pool or lesson former.
What remains supplied as host/problem `Terms`: host `DecidableEq H`, `DecidableEq A`,
the post-encounter collision check against `need`, the finite listing `W`, and
the encounter stream `es`. -/

section SecondOrderPoolGrowth

variable {H A : Type} [DecidableEq H] [DecidableEq A]

/-- State of a second-order learner carrying both its grown feature `pool` and
its `PoolAleph` state. -/
structure GrowingPoolAleph (H : Type) where
  pool : List (H → Bool)
  learner : PoolAleph H

/-- Start at `<>` with an empty feature pool `[]`, empty features, empty ledger,
and empty residuals. -/
def GrowingPoolAleph.bareStart : GrowingPoolAleph H :=
  ⟨[], PoolAleph.start⟩

/-- Mint a point-identity separator from a retained residual witness `r` (uses
host `DecidableEq H` only; takes no `need` input). -/
def mintResidualFeature (r : H × H) : H → Bool :=
  fun h => decide (h = r.1)

omit [DecidableEq A] in
theorem mintResidualFeature_separates {r : H × H} (hne : r.1 ≠ r.2) :
    mintResidualFeature r r.1 ≠ mintResidualFeature r r.2 := by
  unfold mintResidualFeature
  have h1 : decide (r.1 = r.1) = true := decide_eq_true rfl
  have h2 : decide (r.2 = r.1) = false := decide_eq_false (fun h => hne h.symm)
  rw [h1, h2]
  decide

/-- Promote one retained residual `r`: add `mintResidualFeature r` to `pool`
and run one `poolLearn` step on `r` with a fresh residual queue. -/
def promoteResidual (need : H → A) (pool : List (H → Bool))
    (σ : PoolAleph H) (r : H × H) : GrowingPoolAleph H :=
  let pool' := mintResidualFeature r :: pool
  ⟨pool', poolLearn need pool' ⟨σ.self, []⟩ r⟩

/-- Promoting any retained residual of a `PoolSound` state turns its verdict
from `.refused` to `.resolved`, grows `pool` by `1`, preserves `PoolSound`, and
strictly lowers active `gaps` on `W`. -/
theorem promoteResidual_resolves_and_drops_gaps (need : H → A)
    (pool : List (H → Bool)) (W : List H) {σ : PoolAleph H} {r : H × H}
    (hS : PoolSound need pool W σ) (hr : r ∈ σ.residual) :
    poolVerdict need pool σ r = .refused ∧
      poolVerdict need (promoteResidual need pool σ r).pool ⟨σ.self, []⟩ r = .resolved ∧
      (promoteResidual need pool σ r).pool.length = pool.length + 1 ∧
      PoolSound need (promoteResidual need pool σ r).pool W
        (promoteResidual need pool σ r).learner ∧
      gaps need W (promoteResidual need pool σ r).learner < gaps need W σ := by
  have hc : Collision σ.self.report need r.1 r.2 :=
    poolSound_residual_active need pool W hS r hr
  obtain ⟨hf_sub, _, hres⟩ := hS
  obtain ⟨hr1, hr2, hneed_ne, hgap⟩ := hres r hr
  have href : poolVerdict need pool σ r = .refused :=
    (poolVerdict_refused_iff need pool σ r).mpr ⟨hc, hgap⟩
  have hr_ne : r.1 ≠ r.2 := fun heq => hneed_ne (congrArg need heq)
  have hsep : mintResidualFeature r r.1 ≠ mintResidualFeature r r.2 :=
    mintResidualFeature_separates hr_ne
  let pool' := mintResidualFeature r :: pool
  have hfs : firstSeparator pool' r.1 r.2 = some (mintResidualFeature r) := by
    unfold firstSeparator List.find?
    rw [bne_iff_ne.mpr hsep]
  have hres_verdict : poolVerdict need pool' ⟨σ.self, []⟩ r = .resolved := by
    unfold poolVerdict
    dsimp only
    rw [if_pos hc, hfs]
  have hS0 : PoolSound need pool' W ⟨σ.self, []⟩ :=
    ⟨fun f hf => List.mem_cons_of_mem _ (hf_sub f hf), List.nodup_nil, fun _ h => nomatch h⟩
  have hS1 : PoolSound need pool' W (poolLearn need pool' ⟨σ.self, []⟩ r) :=
    poolLearn_sound need pool' W hS0 r hr1 hr2
  have hlt : gaps need W (poolLearn need pool' ⟨σ.self, []⟩ r) < gaps need W σ :=
    pairCensus_lt (Collision σ.self.report need)
      (Collision (poolLearn need pool' ⟨σ.self, []⟩ r).self.report need) W
      (fun _ _ => poolLearn_no_new_collision need pool' ⟨σ.self, []⟩ r)
      ⟨hr1, hr2⟩ hc
      (poolLearn_resolves need pool' ⟨σ.self, []⟩ r
        ⟨mintResidualFeature r, List.Mem.head pool, hsep⟩)
  exact ⟨href, hres_verdict, rfl, hS1, hlt⟩

/-- One second-order epoch: run `poolLive` over `es`; if any residual was
refused, promote the head residual into a new pool feature and resolve it. -/
def secondOrderEpoch (need : H → A) (es : List (H × H))
    (g : GrowingPoolAleph H) : GrowingPoolAleph H :=
  let ran := poolLive need g.pool ⟨g.learner.self, []⟩ es
  match ran.residual with
  | [] => ⟨g.pool, ran⟩
  | r :: _ => promoteResidual need g.pool ran r

/-- Epoch progress dichotomies: either `es` produces zero residuals under the
current pool, or `secondOrderEpoch` grows `pool` by `1` feature and strictly
decreases active `gaps` on `W` while keeping all learner features inside `pool`. -/
theorem secondOrderEpoch_progress (need : H → A) (W : List H) (es : List (H × H))
    (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) (g : GrowingPoolAleph H)
    (hsub : ∀ f ∈ g.learner.self.features, f ∈ g.pool) :
    (∀ f ∈ (secondOrderEpoch need es g).learner.self.features,
      f ∈ (secondOrderEpoch need es g).pool) ∧
    (((poolLive need g.pool ⟨g.learner.self, []⟩ es).residual = [] ∧
        (secondOrderEpoch need es g).pool = g.pool ∧
        gaps need W (secondOrderEpoch need es g).learner ≤ gaps need W g.learner) ∨
      ((secondOrderEpoch need es g).pool.length = g.pool.length + 1 ∧
        gaps need W (secondOrderEpoch need es g).learner < gaps need W g.learner)) := by
  let ran := poolLive need g.pool ⟨g.learner.self, []⟩ es
  have hS0 : PoolSound need g.pool W ⟨g.learner.self, []⟩ :=
    ⟨hsub, List.nodup_nil, fun _ h => nomatch h⟩
  have hSran : PoolSound need g.pool W ran :=
    poolLive_sound need g.pool W es hes ⟨g.learner.self, []⟩ hS0
  have hgaps_ran : gaps need W ran ≤ gaps need W g.learner :=
    pairCensus_le (Collision g.learner.self.report need) (Collision ran.self.report need) W
      (fun _ _ => poolLive_no_new_collision need g.pool es ⟨g.learner.self, []⟩)
  unfold secondOrderEpoch
  dsimp only
  cases hres : ran.residual with
  | nil =>
    exact ⟨hSran.1, Or.inl ⟨rfl, rfl, hgaps_ran⟩⟩
  | cons r tail =>
    have hr_mem : r ∈ ran.residual := by rw [hres]; exact List.Mem.head tail
    obtain ⟨_, _, hplen, hSprom, hlt⟩ :=
      promoteResidual_resolves_and_drops_gaps need g.pool W hSran hr_mem
    exact ⟨hSprom.1, Or.inr ⟨hplen, Nat.lt_of_lt_of_le hlt hgaps_ran⟩⟩

/-- Iterate `secondOrderEpoch` starting from `<>` and an empty feature pool `[]`. -/
def climbFromEmptyPool (need : H → A) (es : List (H × H)) :
    Nat → GrowingPoolAleph H
  | 0 => GrowingPoolAleph.bareStart
  | k + 1 => secondOrderEpoch need es (climbFromEmptyPool need es k)

/-- Kernel receipt on `world4`: starting from `<>` and `pool = []` (`8` active
gaps), second-order residual promotion mints `3` point-identity features across
epochs `1..3`, drops active gaps `8 → 4 → 2 → 0`, and reaches a zero-residual
fixed point at epoch `4`. -/
theorem receipt_climb_from_empty_pool :
    let step := fun k =>
      let g := climbFromEmptyPool parity (pairsWith world4 world4) k
      (g.pool.length, g.learner.self.features.length,
        g.learner.residual.length, gaps parity world4 g.learner)
    [step 0, step 1, step 2, step 3, step 4] =
      [(0, 0, 0, 8), (1, 1, 0, 4), (2, 2, 0, 2), (3, 3, 0, 0), (3, 3, 0, 0)] := by
  decide

end SecondOrderPoolGrowth

/-! ## Axiom report (exhaustive, machine-generated: one entry per named declaration) -/

#print axioms Bare
#print axioms bare_nothing_required
#print axioms bare_no_witness
#print axioms bare_every_relation_irrefl
#print axioms bare_derives_nothing
#print axioms bare_constant_question_decodes
#print axioms Rule
#print axioms two_rules_distinct
#print axioms Collision
#print axioms instDecidableCollision
#print axioms collision_irrefl
#print axioms collision_symm
#print axioms collision_ends_distinct
#print axioms collision_blocks_decoder
#print axioms removal_needs_structure
#print axioms NeedApart
#print axioms needApart_irrefl
#print axioms push_irrefl_iff_no_collision
#print axioms lookupByReport
#print axioms lookupByReport_spec
#print axioms lookupByReport_none
#print axioms lookupByReport_some_of_mem
#print axioms decodeOn
#print axioms decoder_of_no_collision
#print axioms decoder_iff_no_collision
#print axioms rung_apartness
#print axioms rung_distinctness
#print axioms rung_distinguishability
#print axioms rung_identity
#print axioms Tally
#print axioms Tally.toNat
#print axioms Tally.ofNat
#print axioms Tally.toNat_ofNat
#print axioms Tally.ofNat_toNat
#print axioms Tally.next_ne_zero
#print axioms Tally.next_inj
#print axioms Tally.prev
#print axioms Tally.prev_next
#print axioms Tally.prev_zero_refused
#print axioms Tally.no_predecessor_of_zero
#print axioms Tally.card
#print axioms Tally.toNat_card
#print axioms Tally.card_two_ends
#print axioms Tally.before
#print axioms Tally.before_irrefl
#print axioms Tally.before_next
#print axioms Tally.before_ne
#print axioms Tally.add
#print axioms Tally.mul
#print axioms Tally.toNat_add
#print axioms Tally.toNat_mul
#print axioms Tally.subtraction_obstruction
#print axioms Signed
#print axioms Signed.same
#print axioms Signed.add
#print axioms Signed.ofTally
#print axioms Signed.toInt
#print axioms Signed.same_iff_toInt
#print axioms Signed.subtraction_obstruction_removed
#print axioms Ratio
#print axioms Ratio.same
#print axioms Ratio.ofInt
#print axioms Ratio.scaleInt
#print axioms Ratio.division_obstruction
#print axioms Ratio.division_obstruction_removed
#print axioms residual_retained
#print axioms residual_bounded
#print axioms exact_iff_no_residual
#print axioms seven_by_two_keeps_residual
#print axioms operate
#print axioms operate_append
#print axioms Vec
#print axioms Vec.add
#print axioms Vec.scale
#print axioms Vec.tensor
#print axioms Vec.scale_mul
#print axioms Vec.scale_add
#print axioms Vec.tensor_add_left
#print axioms Vec.tensor_scale_left
#print axioms Vec.idMat
#print axioms Vec.tensor_obstruction
#print axioms Vec.e0
#print axioms Vec.e1
#print axioms Vec.tensor_obstruction_removed
#print axioms readout
#print axioms readout_cons
#print axioms refine_no_new_collision
#print axioms separating_feature_removes
#print axioms readout_eq_of_agree
#print axioms readout_mem_eq
#print axioms Terms
#print axioms Terms.byNeed
#print axioms Terms.byIdentity
#print axioms firstSeparator
#print axioms firstSeparator_ne
#print axioms firstSeparator_exists
#print axioms poolLesson
#print axioms poolLesson_sep
#print axioms Terms.ofPool
#print axioms ofPool_lesson_reads_no_need
#print axioms Aleph
#print axioms Aleph.bare
#print axioms Aleph.report
#print axioms Aleph.addStructure
#print axioms Aleph.retain
#print axioms Aleph.bare_report
#print axioms Aleph.retain_report
#print axioms foldl_preserves
#print axioms foldl_rel
#print axioms Mistake
#print axioms instDecidableMistake
#print axioms bare_world_no_mistake
#print axioms addStructure_no_new_collision
#print axioms addStructure_separating_removes
#print axioms learn
#print axioms live
#print axioms live_nil
#print axioms live_preserves
#print axioms learn_confirmation
#print axioms learn_mistake
#print axioms learn_cases
#print axioms learn_two_rules
#print axioms steps
#print axioms learn_resolves
#print axioms steps_nil_noop
#print axioms steps_add_iff
#print axioms steps_remove_iff
#print axioms learn_no_new_mistake
#print axioms live_no_new_mistake
#print axioms live_resolves
#print axioms SelfProduced
#print axioms bare_selfProduced
#print axioms learn_selfProduced
#print axioms live_selfProduced
#print axioms rebuild
#print axioms rebuild_of_selfProduced
#print axioms repair_after_damage
#print axioms LedgerSound
#print axioms learn_ledgerSound
#print axioms live_ledgerSound
#print axioms bare_ledgerSound
#print axioms retract
#print axioms retract_bare
#print axioms retract_learn_mistake
#print axioms old_report_readback
#print axioms RetainedObstruction
#print axioms retainedObstruction_iff
#print axioms ledgerSound_no_retained_obstruction
#print axioms live_no_retained_obstruction
#print axioms pool_gap_retained
#print axioms ofPool_features_from_pool
#print axioms card_ledger_learn
#print axioms byNeed_no_repeat_class
#print axioms learn_byNeed_nodup
#print axioms byNeed_ledger_nodup
#print axioms pairsWith
#print axioms pairsWith_cons
#print axioms mem_pairsWith
#print axioms filter_length_le
#print axioms filter_length_lt
#print axioms length_pos_of_mem_filter
#print axioms pairCensus
#print axioms pairCensus_le
#print axioms pairCensus_lt
#print axioms pairCensus_pos
#print axioms obstructions
#print axioms obstructions_learn_le
#print axioms obstructions_learn_lt
#print axioms learn_potential
#print axioms live_potential
#print axioms mistake_budget
#print axioms lift_only_under_pressure
#print axioms complete_curriculum_decodes
#print axioms consult
#print axioms answer
#print axioms act
#print axioms consult_some
#print axioms consult_spec
#print axioms wrong_answer_is_mistake
#print axioms right_answer_act_noop
#print axioms act_improves_on_wrong
#print axioms mistake_teaches_more
#print axioms all_right_of_no_obstruction
#print axioms act_selfProduced
#print axioms practice
#print axioms practiceWrongs
#print axioms wrongs_le_obstructions
#print axioms AgentMode
#print axioms RunReceipt
#print axioms Receipt
#print axioms Receipt.toRunReceipt
#print axioms world4
#print axioms world4_complete
#print axioms parity
#print axioms practiceReceipt
#print axioms twoPasses
#print axioms receipt_byNeed
#print axioms receipt_byIdentity
#print axioms isZero
#print axioms isOdd
#print axioms pool4
#print axioms pool4_covers
#print axioms receipt_pool
#print axioms receipt_all_right_after_practice
#print axioms Agent
#print axioms Agent.start
#print axioms recall
#print axioms reply
#print axioms refusedAt
#print axioms recall_spec
#print axioms recall_none
#print axioms reply_from_memory
#print axioms reply_ne_none_of_mem
#print axioms MemSound
#print axioms memSound_start
#print axioms meet
#print axioms meet_reads_need_only_here
#print axioms wrongAt
#print axioms meet_refusal
#print axioms meet_cases
#print axioms meet_right
#print axioms meet_step
#print axioms wrong_reply_teaches_more
#print axioms drill
#print axioms drillWrongs
#print axioms drillRefusals
#print axioms drill_sound
#print axioms drill_preserves
#print axioms unmet
#print axioms unmet_nil
#print axioms unmet_cons_le
#print axioms meet_refusal_step
#print axioms drill_refusals_le
#print axioms aleph_autopoietic
#print axioms nodup_length_le_of_subset
#print axioms ClassInv
#print axioms classInv_bare
#print axioms classInv_learn
#print axioms classInv_ledger_bound
#print axioms live_classInv
#print axioms byNeed_ledger_le_classes
#print axioms drill_byNeed_ledger_le_classes
#print axioms PoolVerdict
#print axioms PoolAleph
#print axioms PoolAleph.start
#print axioms firstSeparator_none
#print axioms poolVerdict
#print axioms gaps
#print axioms addResidual
#print axioms poolLearn
#print axioms poolLive
#print axioms poolLive_preserves
#print axioms poolVerdicts
#print axioms addResidual_self
#print axioms addResidual_residual
#print axioms addResidual_nodup
#print axioms poolLearn_cases
#print axioms poolVerdict_refused_iff
#print axioms poolLearn_no_new_collision
#print axioms poolLearn_resolves
#print axioms poolLearn_encountered
#print axioms poolLearn_residual_mono
#print axioms poolLive_no_new_collision
#print axioms poolLive_residual_mono
#print axioms poolLive_encountered
#print axioms PoolSound
#print axioms poolSound_start
#print axioms poolLearn_sound
#print axioms poolLive_sound
#print axioms poolSound_residual_active
#print axioms poolSound_residual_le
#print axioms poolLearn_potential
#print axioms poolLive_potential
#print axioms poolLive_budget
#print axioms ofPool_never_refuses
#print axioms learn_eq_refusal_free_poolLearn
#print axioms poolLive_eq_live_ofPool
#print axioms featureAt
#print axioms firstSepIdx
#print axioms firstSepIdx_of_firstSeparator
#print axioms PoolIdxInv
#print axioms poolIdxInv_start
#print axioms poolLearn_idxInv
#print axioms poolLive_ledger_le_pool
#print axioms ofPool_ledger_le_pool
#print axioms MemoryReceipt
#print axioms MemoryReceipt.toRunReceipt
#print axioms memoryReceipt
#print axioms receipt_unified_modes
#print axioms receipt_memory_byNeed
#print axioms receipt_memory_byIdentity
#print axioms receipt_memory_pool
#print axioms receipt_memory_all_right
#print axioms receipt_memory_classes
#print axioms pool1
#print axioms poolStream
#print axioms receipt_pool_verdicts
#print axioms receipt_pool_residual
#print axioms hasMemoryConflict
#print axioms hasMemoryConflict_spec
#print axioms memoryConflict_breaks_memSound
#print axioms consistent_relabel_same_collisions
#print axioms no_bool_self_negation
#print axioms no_self_negating_occasion
#print axioms liarStageNeed
#print axioms stratified_liar_refused
#print axioms stratified_liar_resolved
#print axioms Mind
#print axioms transportFeatures
#print axioms readout_transport
#print axioms mind_substrate_invariance
#print axioms FlowZone
#print axioms countVerdict
#print axioms classifyFlow
#print axioms receipt_flow_boredom
#print axioms receipt_flow_active
#print axioms receipt_flow_overwhelm
#print axioms shiftBelief
#print axioms shiftBelief_keeps_structure
#print axioms BeliefWorld
#print axioms BeliefWorld.termsAt
#print axioms mindObstructions
#print axioms obstructions_congr_need
#print axioms no_placebo_without_belief_coupling
#print axioms Belief2
#print axioms alignedBeliefNeed4
#print axioms alignedBeliefWorld4
#print axioms isZeroMind
#print axioms placebo_strictly_reduces_obstructions
#print axioms nocebo_strictly_increases_obstructions
#print axioms Profile
#print axioms updateProfile
#print axioms IsNashEquilibrium
#print axioms IsExactPotentialGame
#print axioms best_response_lowers_potential
#print axioms potential_min_is_nash
#print axioms otherActor
#print axioms beliefCoordCost
#print axioms beliefCoordPotential
#print axioms beliefCoord_is_exact_potential
#print axioms allTrust
#print axioms allDoubt
#print axioms allTrust_is_nash
#print axioms allDoubt_is_nash
#print axioms social_nocebo_nash_trap
#print axioms readout_eq_iff_forall
#print axioms flattenFeatures
#print axioms flattenLedger
#print axioms crowdAleph
#print axioms mem_flattenFeatures
#print axioms crowd_joint_report_eq_iff
#print axioms crowd_joint_collision_iff
#print axioms crowd_selfProduced
#print axioms crowd_survives_member_damage
#print axioms xorWorld
#print axioms xorNeed
#print axioms actorFst
#print axioms actorSnd
#print axioms crowd_decodes_while_every_member_obstructed
#print axioms members_both_answer_constant_false
#print axioms answer_vote_blind_where_report_pooling_decodes
#print axioms divergent_needs_no_shared_action
#print axioms ShipRecord
#print axioms galileanElapsed
#print axioms distance_alone_does_not_force_dilation
#print axioms schwarzschildVelFits
#print axioms horizon_or_inside_refused
#print axioms gravitational_dilation_strict
#print axioms VacuumVerdict
#print axioms checkVacuumStep
#print axioms sq_nonneg_int
#print axioms vacuum_superluminal_no_proper_time
#print axioms galilean_breaks_c_bound
#print axioms relVelNum
#print axioms relVelDen
#print axioms relVelNum_antisymm
#print axioms int_sub_sq
#print axioms mul_self_mul_comm
#print axioms einstein_rel_vel_sq_identity
#print axioms rel_velocity_not_gt_c
#print axioms two_mul_sq
#print axioms stepSqrt
#print axioms isqrtAux
#print axioms stepSqrt_spec
#print axioms isqrtAux_spec
#print axioms sq_lt_four_pow
#print axioms MeshNode
#print axioms RateBracket
#print axioms buildNode
#print axioms sq_lt_of_lt
#print axioms le_of_sq_mul_le
#print axioms lt_of_sq_mul_lt
#print axioms rateBracket_order_and_cap
#print axioms buildNode_certified
#print axioms rateBracket_mono
#print axioms ChainRhoLt
#print axioms ValidRadialMesh
#print axioms meshScaledLo
#print axioms meshScaledHi
#print axioms meshTicksLo
#print axioms meshTicksHi
#print axioms listSum
#print axioms LegClimbFits
#print axioms PiecewiseClimbFits
#print axioms leg_quad_encloses
#print axioms mesh_encloses_scaled
#print axioms div_le_div_of_le
#print axioms mesh_encloses_piecewise_climb
#print axioms IsSubmesh
#print axioms isSubmesh_subset
#print axioms isSubmesh_head_lt
#print axioms insert_node_tightens
#print axioms meshScaled_lo_le_hi
#print axioms submesh_tightens_scaled
#print axioms submesh_tightens_ticks
#print axioms lastNode
#print axioms two_endpoint_isSubmesh
#print axioms n_step_tightens_two_endpoint
#print axioms MeshStepBound
#print axioms validMesh_end_mono
#print axioms mesh_gap_telescopes_add
#print axioms mesh_gap_telescopes
#print axioms buildArithmeticMesh
#print axioms buildArithmeticMesh_nonempty
#print axioms buildArithmeticMesh_valid
#print axioms radial_mesh_arbitrarily_tight
#print axioms buildUniformMesh
#print axioms meshJoin
#print axioms meshScaled_join
#print axioms buildArithmeticMesh_split
#print axioms rendezvousExactBracket
#print axioms rendezvousUniformBracket
#print axioms block41Lo
#print axioms block41Hi
#print axioms rendezvous_123_exact_enclosure
#print axioms rendezvous_quadrature_refinement_ladder
#print axioms spaceship_rendezvous_dilation
#print axioms ship0State1
#print axioms ship1State1
#print axioms ship0State2
#print axioms ship1State2
#print axioms rendezvous_relative_velocity_within_c
#print axioms snapshotFeatures
#print axioms snapshotAleph
#print axioms colocated_ships_collide_without_history
#print axioms worldlinePool
#print axioms worldline_feature_resolves_ships
#print axioms GrowingPoolAleph
#print axioms GrowingPoolAleph.bareStart
#print axioms mintResidualFeature
#print axioms mintResidualFeature_separates
#print axioms promoteResidual
#print axioms promoteResidual_resolves_and_drops_gaps
#print axioms secondOrderEpoch
#print axioms secondOrderEpoch_progress
#print axioms climbFromEmptyPool
#print axioms receipt_climb_from_empty_pool

end AnomalonCosmos.TheAleph
