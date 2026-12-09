import PrimitiveDifference
import WdpReasoning.WitnessedReasoning

/-!
# The Aleph: a mistake-driven learner grown from the bare mark `<>`

AuthorityEffect: None. GenesisEffect: None.

Lean core only (no Mathlib). Two imported modules supply reused results:

* `PrimitiveDifference` (`fm/lean/AnomalonCosmos/PrimitiveDifference.lean`):
  `Irrefl`, `irrefl_witness_ne`, `S2`, `counterpart`, `difference`, `Push`,
  `identified_witness_violates_irrefl`.
* `WdpReasoning.WitnessedReasoning`
  (`fm/lean/AnomalonCosmos/WdpReasoning/WitnessedReasoning.lean`):
  `report_collision`, `processing_preserves_collision`,
  `inert_seed_derives_nothing`, `constant_question_needs_no_injective_report`.

This file is registered as `"TheLibraryOfBabel.aleph_001"` in `fm/lean/lakefile.toml`
under `AnomalonCosmos` and compiled under pinned `Init` in the disjoint
namespace `AnomalonCosmos.TheLibraryOfBabel` (`Aleph001` and `SN`). It coexists
without declaration collisions alongside `fm/lean/AnomalonCosmos/TheAleph/aleph.lean`
(`AnomalonCosmos.TheAleph`, which carries `RunReceipt`, `GrowingPoolAleph`, and
`climbFromEmptyPool`). Material adapted from `atlas/papers/000_anomalon_cosmos`
(`ANA-000-PREGEN` and `ANA-001-SN`) alongside restated `ANA-002-MSSN` shapes sits
in `§0A PreGenesis` and `§3A SN`:

* `§0A PreGenesis`: namespace `PreGenesis` (adapted from `ANA-000-PREGEN`:
  `Receipt`, `markBytes` = `<>`, `receive`,
  `Ends`, `TwoPointCarrier`, `UnorderedOccurrence`, `inscription_underdetermines_floor`,
  `UniqueFibers`, `Licensed`, `flip_preserves_license`, `acceptsIndexed`, `PtdRel`,
  `d2`, `s2`, `oneOcc`, `twoOcc`, `beginningBill`, `inducedPtdRel`,
  `licensed_models_beginning_and_iso_oneOcc`, `bytes_underdetermine_occurrence`,
  `dropping_unique_fibers_collapses_relation`, `pregenesis_running_pair`),
  `DiffKernel`, and choice-free `ListedHistory` (`recon`, `FiberConstantOn`,
  `listed_history_report_criterion`, `listed_factor_exists`).
* `§3A SN` (`AnomalonCosmos.TheLibraryOfBabel.SN`): the 12-section `ANA-001-SN`
  development (`ModPrelude`..`ModTowerProfiles`) — `ModPrelude` (`IsApart`),
  `ModFirstReports`/`ModFramework` (`FirstAdmission`:
  `first_four_terms_force_second_distinct_report`, `ReportTask`, `Obstruction`,
  `Stage`, `LawfulLift`, `EvolutionStep`, `fin_pigeonhole`), `ModCounting`
  (`SnNat`: `Tally`, order, repertoire counting, finite obstructions),
  `ModIntegers` (`SnInt`: `BalInt := Quotient balSetoid`, ring laws, integer
  embedding), `ModGaussianIntegers` (`SnComplex`: `SnGauss`, no zero divisors,
  `CommRingStruct`), `ModGaussianRationals` (`SnGaussRat`:
  `SnGaussRat := Frac(SnGauss)`, field operations, constructive
  `snGaussRat_no_sqrt_two`, exact `heron_step_residual`), `ModTowerPolicies`
  (`SnTowerData`: `GLM v2`, `G39`, Layer-3 controls,
  `capacity_lower_bound_of_resolves`, `no_zeroCost_lift_unit_to_bool`),
  `ModCarrierBoundary` (`CarrierBoundary`: `oriented_rigid`,
  `swap_is_S2_automorphism`), `ModReportBoundary` (`ReportBoundary`:
  `shadow_collision_blocks_total_decoder`, quotient descent),
  `ModPacketContracts`/`ModTowerProfiles` (`SnPacketGame`: `LicensedLift`,
  `PacketizationContract`, `TowerProfile`, `zetaAt`, `finite_zeta_shadow_forgets_continuum_source`,
  `rh_source_name_forgets_delta_two_status`), plus bridges (`toAlephTally`,
  `obstruction_iff_collision`), exact Heron non-contraction witnesses
  (`heron_non_contraction_half`, `heron_non_contraction_one_tenth_nat`), and the
  open-frontier register `ana001OpenFrontier` (`Q-01`..`Q-07`).

Atlas restatement notes: doc comments in the body cross-reference
`ANA-001-SN/lean4/SnTheorems.lean` (§0, §8), `SnSyntax.lean` (§3),
`SnCarrier.lean` (§5, §6), and the restated `ANA-002-MSSN` four-gate `obstP` /
`candidateLiftCondition` shapes (§5, §11). Importing those external atlas source
trees directly remains out of scope because `fm/lean/lakefile.toml` does not
list atlas directories as library roots.

## Terms of this file

A result here has force only on the terms written into its statement. The
recurring rows are:

* `T : Terms H A` supplies a need `T.need : H → A` and a lesson former
  `T.lesson` with the separation row `T.separates`. The need is the question
  being answered; it is not produced inside the file.
* `W : List H` is a finite listing of the occasions. The listing is a term,
  not a container discovered by the learner. The acting learner of §7 reads
  `T.need` of any listed occasion it consults, so there the listing is a
  labelled listing. The remembering agent of §9 does not: its reply is read
  from its own memory of met and corrected occasions (`reply`,
  `reply_from_memory`), and the step reads the need only at the present
  occasion, as the correction after the reply (`meet_reads_need_only_here`).
  For §9 the listing serves only to count obstructions and unmet occasions.
* `Terms.ofPool` adds a supplied finite feature pool with a `cover` row (every
  need-distinct pair is separated by some pool feature). Its lesson reads no
  need (`ofPool_lesson_reads_no_need`). Without the `cover` row the gap stays
  as a retained residual obstruction (`pool_gap_retained`). §11 runs a pool
  learner with no `cover` row and no lesson former at all (`poolLearn`): an
  unseparated witnessed pair gets the typed refusal `PoolVerdict.refused`, is
  retained once as a residual, and the run continues.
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

* Pre-Genesis frame and license (`§0A`): `PreGenesis.receive`, byte
  underdetermination (`inscription_underdetermines_floor`), `UniqueFibers`,
  pointed isomorphism `licensed_models_beginning_and_iso_oneOcc`, and
  choice-free `ListedHistory` reconstruction (`listed_factor_exists`).
* The witnessed irreflexive difference `report a = report b ∧ need a ≠ need b`
  is irreflexive, symmetric, has distinct ends, blocks every decoder, and is
  exactly a loop created by pushing need-apartness through the report
  (`push_irrefl_iff_no_collision`). On a finite listing a decoder exists iff
  no collision exists (`decoder_iff_no_collision`).
* A ladder of added structures from `<>` (`§3`): apartness, distinctness,
  distinguishability, identity, zero, next, previous (with typed refusal),
  cardinality, ordinality, add, multiply, signed difference (removing the
  subtraction obstruction), ratio (removing the division obstruction),
  modulus as retained residual, operate (fold), vector, scalar, tensor
  (with the rank-one obstruction and its removal by sums), alongside the full
  12-section S(n) tower in `§3A SN` (`Tally`, `BalInt`, `SnGauss`,
  `SnGaussRat`, `SnTowerData` `GLM v2`/`G39`, `CarrierBoundary`,
  `ReportBoundary`, `SnPacketGame`/`TowerProfile`/`zetaAt`).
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
* Pool learner without `cover` (§11): it never creates a collision, resolves
  every encountered pair the pool separates, retains every other encountered
  collision (`poolLive_encountered`); each residual stays an active obstruction
  in the four-gate shape (`poolSound_residual_active`); resolved mistakes plus
  residuals are at most the collisions at `<>` (`poolLive_budget`); with the
  `cover` row it coincides with the learner of `Terms.ofPool`
  (`poolLive_eq_live_ofPool`).
* Native pool-length ledger bounds (§11A): constructive `firstSepIdx` index
  uniqueness yields `(live (Terms.ofPool need pool cover) bare es).ledger.length ≤ pool.length`
  (`ofPool_ledger_le_pool`), `(poolLive need pool PoolAleph.start es).self.ledger.length ≤ pool.length`
  (`poolLive_resolved_le_pool`), and `drill_ofPool_ledger_le_pool`, using zero
  `Classical.choice`.
* Receipts for §9–§11 on the four-occasion world (§12): concrete witnesses
  `receipt_memory_byNeed`, `receipt_memory_pool`, `receipt_memory_classes`,
  `receipt_pool_verdicts`, and `receipt_pool_residual`.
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
  `einstein_rel_vel_sq_identity` (`rel_velocity_not_gt_c`). In the two-ship
  black-hole `'G'` rendezvous (`state_1 → state_2`, `ship_1` at `d₁` from `'G'`
  traveling `d₁` at `v/c = 3/5 ≤ 1` to co-locate with `ship_0`), exact integer
  bounds give `t_ship_0 = 34945` versus `t_ship_1 ∈ [1164, 5756]`
  (`6 * t_ship_1 < t_ship_0`, `spaceship_rendezvous_dilation`); at co-location
  their equal position+velocity snapshot and unequal clocks form an `Aleph`
  `Collision` resolved in one Rule-2/Rule-1 step by adding worldline history
  (`colocated_ships_collide_without_history`, `worldline_feature_resolves_ships`).
* Cochain gluing and `H¹ ≠ 0` (§18 `CochainGluing`): on the oriented 3-cycle,
  `d1_comp_d0_zero`, `d1_zero_iff_exact`, `nonExactCocycle_h1_nonzero`, the
  Boolean local/global witness `twistCycle_locally_green_globally_red`
  (`LocallyGreen ∧ ¬ GloballyGreen`), and the fail-closed `GluingReceipt`
  with `certifyGluing_authority_none`.
* `AlephZero` containerless micro-kernel (§19 `AlephZero`): two-party
  `PartySheet` and `BilateralTerms` with involutive `flip` symmetry (zero
  ambient container or external observer), decidable `checkCosmosDerivation`
  over the 6 strata (`mark`, `license`, `separate`, `lift`, `glue`,
  `authorityRefusal`) verified on `unifiedCosmosTrace` via `decide`
  (`unifiedCosmosTrace_checked`, `cosmos_authority_none`), `pregenesis_pair_is_collision`,
  and the 7-way witness conjunction `unified_cosmos_six_stratum_bundle`.
* Flagship axiom report (§20): `#print axioms` census for selected theorems
  across §0–§19, supplemented by full-module `Lean.collectAxioms` inspection.

## What this file does not support

* `unified_cosmos_six_stratum_bundle` packages independent per-stratum
  witnesses (including distinct `Type 1` `PreGenesis.preGenesisHistoryX/Y` and
  `Type 0` `indexedX/Y` pairs, quantified `need`/`pool`/`es`/`S`, and fixed
  `twistCycle`); it does not transport one single pair across all six strata.
  Full-module axiom checking is performed with `Lean.collectAxioms` over the
  compiled `.olean`, whereas `§20` lists selected flagship theorems.

* No claim about large language models, real agents, human psychology,
  neuroscience, clinical placebo/nocebo trials, empirical sociology, or
  deriving general/special relativity from `<>` without supplied metric/clock
  `Terms`. Every construction (`Mind`, `FlowZone`, `BeliefWorld`,
  `IsNashEquilibrium`, `crowdAleph`, `schwarzschildVelFits`, `checkVacuumStep`,
  `CochainGluing`, `AlephZero`) is a bounded finite mathematical model on declared `Terms`.
* "Learns more from mistakes" is a design property of the update rule plus
  the strict-decrease theorems above; it is not derived from the two rules.
* `Terms.byNeed` is an oracle lesson: its feature reads the need at every
  occasion, so its one-mistake receipt is an upper reference, not evidence of
  generalization. `Terms.ofPool` is the need-free lesson former.
* The `ANA-002-MSSN` declarations remain restated shapes rather than Lake
  imports (reason in the header above); `ANA-000-PREGEN` (§0A) and `ANA-001-SN`
  (§3A) are directly compiled in this file without altering their external
  open-bridge boundaries (`OWE-05` raw-bytes license and `Q-01`..`Q-07`).
* The remembering agent still receives the correction `T.need x` from its
  terms, and its lesson former `T.lesson` may read the need (as `byNeed`
  does). Only the reply is need-free. Both the need-class bound (§10) and the
  pool-length bounds (`ofPool_ledger_le_pool`, `poolLive_resolved_le_pool`,
  `drill_ofPool_ledger_le_pool` in §11A) are established constructively without
  `Classical.choice`; sample complexity on unseen draws outside a finite stream
  and adaptive pool growth remain open.
* `aleph_autopoietic` does not show that the agent produces its own need,
  listing, stream, pool or lesson former; all of these are terms.
* The ladder in §3 uses Lean's host `Nat` and `Int` after the `Tally` crosswalk
  (`Tally.toNat_ofNat`, `Tally.ofNat_toNat`), while §3A constructs `SN.SnNat.Tally`,
  `SN.SnInt.BalInt`, `SN.SnComplex.SnGauss`, and `SN.SnGaussRat.SnGaussRat`
  from `empty`/`extend` without using `Nat` inside the `Tally` core.
* No sample-complexity or generalization bound beyond `byNeed_ledger_nodup`
  (the oracle lesson never repeats a left-end need class) and §11A's
  `firstSepIdx` pool-length ledger bound.

## Narrowest defensible claim

Given declared `Terms`, this single `Init`-only Lean 4 module verifies the
conditional chain from raw frame receipt `<>` (`PreGenesis`), finite counting
and S(n) tower arithmetic (`SN`), collision elimination and pool-bounded
mistake learning (`Aleph`, `§11A`), local-vs-global 3-cycle cochain gluing
(`CochainGluing`), and a decidable two-party receipt checker (`AlephZero`),
with zero `sorry`, zero Mathlib, and zero `Classical.choice`.

## Next test

Let the learner grow its own feature pool from its ledger (a second-order use
of the two rules) and discharge `ANA-001-SN` open frontier obligations `Q-01`..`Q-07`
(including external `OWE-05` license acquisition where applicable).
-/

namespace AnomalonCosmos.TheLibraryOfBabel.Aleph001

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

/-! ## 0A. Pre-Genesis (`ANA-000-PREGEN`): mark frame, scoped license, pointed initiality, and listed reconstruction

No `Classical.choice`, no Mathlib, zero custom axioms:
- Boundary frame `<>` (`[0x3C, 0x3E]`), byte underdetermination, and `UniqueFibers` license.
- Pointed relations `d2`, `oneOcc`, `s2`, `twoOcc`, and the irreflexive `beginningBill`.
- Conditional bridge: once `Terms` (`frame = markBytes`, equal scope, and `UniqueFibers report`) are supplied, `inducedPtdRel` models `beginningBill` and is isomorphic to both `oneOcc` and `d2`.
- Choice-free listed reconstruction (`recon`) equivalence and refusal off the listed image. -/

namespace PreGenesis

inductive Receipt where
  | mark
  deriving DecidableEq, Repr

def markBytes : List UInt8 := [0x3C, 0x3E]

def malformedBytes : List UInt8 := [0x3C, 0x3F]

def receive (frame : List UInt8) : Option Receipt :=
  if frame = markBytes then some .mark else none

theorem receive_exact (frame : List UInt8) :
    receive frame = some .mark ↔ frame = markBytes := by
  unfold receive
  by_cases h : frame = markBytes
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    constructor
    · intro bad
      nomatch bad
    · intro eq
      exact False.elim (h eq)

theorem refused_frame_none {frame : List UInt8} (h : frame ≠ markBytes) :
    receive frame = none := by
  unfold receive
  rw [if_neg h]

theorem malformed_bytes_refused : receive malformedBytes = none := by
  decide

def inscription : String := "<>"

structure Ends (X : Type) where
  swap : X → X
  invol : ∀ x, swap (swap x) = x
  free : ∀ x, swap x ≠ x
  oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a

structure U0 where
  H : Type
  ends : Ends H

structure PairLabel (X : Type) where
  a : X
  b : X
  distinct : a ≠ b
  covers : ∀ x : X, x = a ∨ x = b

def SamePair {X : Type} (p q : PairLabel X) : Prop :=
  (p.a = q.a ∧ p.b = q.b) ∨ (p.a = q.b ∧ p.b = q.a)

def UnorderedOccurrence (X : Type) := Quot (@SamePair X)

def Ends.ofLabel {X : Type} [DecidableEq X] (p : PairLabel X) : Ends X := by
  let s (x : X) := if x = p.a then p.b else p.a
  have ha : s p.a = p.b := if_pos rfl
  have hb : s p.b = p.a := if_neg (Ne.symm p.distinct)
  refine ⟨s, ?_, ?_, ⟨p.a, fun x => (p.covers x).imp_right (fun hx => hx.trans ha.symm)⟩⟩
  · intro x
    rcases p.covers x with h | h
    · rw [h, ha, hb]
    · rw [h, hb, ha]
  · intro x
    rcases p.covers x with h | h
    · rw [h, ha]
      exact Ne.symm p.distinct
    · rw [h, hb]
      exact p.distinct

def boolModel : U0 :=
  ⟨Bool, ⟨Bool.not, by decide, by decide, ⟨false, by decide⟩⟩⟩

def TwoPointCarrier (X : Type) : Prop :=
  ∃ a b : X, a ≠ b ∧ ∀ x : X, x = a ∨ x = b

theorem floor_has_two_ends {X : Type} (ends : Ends X) : TwoPointCarrier X := by
  obtain ⟨a, cover⟩ := ends.oneOrbit
  exact ⟨a, ends.swap a, (ends.free a).symm, cover⟩

theorem decidable_two_ends_supply_floor {X : Type} [DecidableEq X]
    (two : TwoPointCarrier X) : Nonempty (Ends X) := by
  obtain ⟨a, b, distinct, cover⟩ := two
  exact ⟨Ends.ofLabel ⟨a, b, distinct, cover⟩⟩

theorem carrier_pair_has_unique_occurrence {X : Type} (two : TwoPointCarrier X) :
    ∃ occurrence : UnorderedOccurrence X, ∀ other, other = occurrence := by
  obtain ⟨a, b, distinct, cover⟩ := two
  let label : PairLabel X := ⟨a, b, distinct, cover⟩
  refine ⟨Quot.mk _ label, fun other => Quot.inductionOn other ?_⟩
  intro p
  apply Quot.sound
  change SamePair p label
  rcases cover p.a with ha | ha <;> rcases cover p.b with hb | hb
  · exact False.elim (p.distinct (ha.trans hb.symm))
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact False.elim (p.distinct (ha.trans hb.symm))

theorem inscription_underdetermines_floor :
    ¬ ∃ classify : String → Bool,
      ∀ X : Type, classify inscription = true ↔ Nonempty (Ends X) := by
  rintro ⟨classify, correct⟩
  have yes := (correct Bool).mpr ⟨boolModel.ends⟩
  obtain ⟨ends⟩ := (correct Unit).mp yes
  exact ends.free () (Subsingleton.elim _ _)

def Denotes {Occurrence : Type} (text : String) (occurrence : Occurrence) : Prop :=
  text = inscription ∧ ∀ other : Occurrence, other = occurrence

theorem interpreted_pair_seed_has_unique_occurrence {X : Type} (two : TwoPointCarrier X) :
    ∃ occurrence : UnorderedOccurrence X, Denotes inscription occurrence ∧
      ∀ other, Denotes inscription other → other = occurrence := by
  obtain ⟨occurrence, unique⟩ := carrier_pair_has_unique_occurrence two
  exact ⟨occurrence, ⟨rfl, unique⟩, fun other _ => unique other⟩

theorem literal_does_not_denote_on_bool :
    ¬ ∃ occurrence : Bool, Denotes inscription occurrence := by
  rintro ⟨occurrence, _, unique⟩
  cases occurrence
  · exact Bool.noConfusion (unique true)
  · exact Bool.noConfusion (unique false)

def UniqueFibers {X : Type} (report : X → Bool) : Prop :=
  ∀ bit, ∃ endPoint, report endPoint = bit ∧ ∀ x, report x = bit → x = endPoint

def Licensed {X : Type} (frame : List UInt8) (receiptScope reportScope : Nat)
    (report : X → Bool) : Prop :=
  receive frame = some .mark ∧ receiptScope = reportScope ∧ UniqueFibers report

theorem licensed_iff_received_scope_and_unique_fibers {X : Type} (frame : List UInt8)
    (receiptScope reportScope : Nat) (report : X → Bool) :
    Licensed frame receiptScope reportScope report ↔
      frame = markBytes ∧ receiptScope = reportScope ∧ UniqueFibers report := by
  constructor
  · rintro ⟨received, scope, fibers⟩
    exact ⟨(receive_exact frame).mp received, scope, fibers⟩
  · rintro ⟨bytes, scope, fibers⟩
    exact ⟨(receive_exact frame).mpr bytes, scope, fibers⟩

theorem licensed_has_unique_occurrence {X : Type} {frame : List UInt8}
    {receiptScope reportScope : Nat} {report : X → Bool}
    (h : Licensed frame receiptScope reportScope report) :
    ∃ occurrence : UnorderedOccurrence X, Denotes inscription occurrence ∧
      ∀ other, Denotes inscription other → other = occurrence := by
  obtain ⟨a, ha, uniqueA⟩ := h.2.2 false
  obtain ⟨b, hb, uniqueB⟩ := h.2.2 true
  apply interpreted_pair_seed_has_unique_occurrence
  refine ⟨a, b, ?_, ?_⟩
  · intro same
    exact Bool.noConfusion (ha.symm.trans ((congrArg report same).trans hb))
  · intro x
    cases observed : report x
    · exact Or.inl (uniqueA x observed)
    · exact Or.inr (uniqueB x observed)

theorem flip_preserves_license {X : Type} (frame : List UInt8)
    (receiptScope reportScope : Nat) (report : X → Bool) :
    Licensed frame receiptScope reportScope (fun x => !(report x)) ↔
      Licensed frame receiptScope reportScope report := by
  have transport (readout : X → Bool) (h : UniqueFibers readout) :
      UniqueFibers (fun x => !(readout x)) := by
    intro bit
    obtain ⟨a, ha, uniqueA⟩ := h (!bit)
    refine ⟨a, ?_, ?_⟩
    · change (!(readout a)) = bit
      rw [ha, Bool.not_not]
    · intro x hx
      exact uniqueA x (by simpa only [Bool.not_not] using congrArg Bool.not hx)
  constructor
  · rintro ⟨received, scope, fibers⟩
    exact ⟨received, scope, by simpa only [Bool.not_not] using transport _ fibers⟩
  · rintro ⟨received, scope, fibers⟩
    exact ⟨received, scope, transport _ fibers⟩

def acceptsIndexed (frame : List UInt8) (receiptScope : Nat)
    (offered : Option (Nat × List Bool)) : Bool :=
  match offered with
  | none => false
  | some (reportScope, bits) =>
    decide (receive frame = some .mark ∧ receiptScope = reportScope ∧
      ∀ bit : Bool, ∃ endPoint : Fin bits.length, bits.get endPoint = bit ∧
        ∀ x : Fin bits.length, bits.get x = bit → x = endPoint)

theorem check_indexed_iff_licensed (frame : List UInt8) (receiptScope reportScope : Nat)
    (bits : List Bool) :
    acceptsIndexed frame receiptScope (some (reportScope, bits)) = true ↔
      Licensed frame receiptScope reportScope bits.get :=
  decide_eq_true_iff

structure PtdRel where
  X : Type
  r : X → X → Prop
  a : X
  b : X
  w : r a b

structure Hom (P Q : PtdRel) where
  f : P.X → Q.X
  ha : f P.a = Q.a
  hb : f P.b = Q.b
  hr : ∀ x y, P.r x y → Q.r (f x) (f y)

theorem hom_ext {P Q : PtdRel} {h k : Hom P Q} (e : h.f = k.f) : h = k := by
  cases h
  cases k
  cases e
  rfl

def idH (P : PtdRel) : Hom P P := ⟨fun x => x, rfl, rfl, fun _ _ h => h⟩

def comp {P Q R : PtdRel} (g : Hom Q R) (h : Hom P Q) : Hom P R :=
  ⟨fun x => g.f (h.f x), (congrArg g.f h.ha).trans g.ha, (congrArg g.f h.hb).trans g.hb,
    fun x y hxy => g.hr _ _ (h.hr x y hxy)⟩

def Initial (P : PtdRel) : Prop :=
  ∀ T : PtdRel, ∃ h : Hom P T, ∀ h' : Hom P T, h' = h

def D2 (x y : Bool) : Prop := x = false ∧ y = true

def S2 (x y : Bool) : Prop := (x = false ∧ y = true) ∨ (x = true ∧ y = false)

def d2 : PtdRel := ⟨Bool, D2, false, true, ⟨rfl, rfl⟩⟩

def s2 : PtdRel := ⟨Bool, S2, false, true, Or.inl ⟨rfl, rfl⟩⟩

def loop : PtdRel := ⟨Unit, fun _ _ => True, (), (), trivial⟩

def Irrefl {X : Type} (r : X → X → Prop) : Prop := ∀ x, ¬ r x x

theorem d2_initial : Initial d2 := by
  intro T
  refine ⟨⟨fun t => cond t T.b T.a, rfl, rfl, ?_⟩, ?_⟩
  · intro x y hxy
    obtain ⟨hx, hy⟩ := hxy
    subst hx
    subst hy
    exact T.w
  · intro h'
    apply hom_ext
    funext t
    cases t with
    | false => exact h'.ha
    | true => exact h'.hb

theorem initial_unique {P : PtdRel} (hP : Initial P) {T : PtdRel} (h k : Hom P T) :
    h = k := by
  obtain ⟨u, hu⟩ := hP T
  exact (hu h).trans (hu k).symm

theorem initial_unique_endo {P : PtdRel} (hP : Initial P) (h : Hom P P) : h = idH P :=
  initial_unique hP h (idH P)

theorem d2_unique_endo (h : Hom d2 d2) : h = idH d2 := initial_unique_endo d2_initial h

theorem d2_map_injective {T : PtdRel} (hT : Irrefl T.r) (h : Hom d2 T) :
    ∀ x y : Bool, h.f x = h.f y → x = y := by
  have hne : T.a ≠ T.b := fun e => hT T.a (e ▸ T.w)
  intro x y hxy
  cases x <;> cases y
  · rfl
  · exact absurd ((h.ha.symm.trans hxy).trans h.hb) hne
  · exact absurd ((h.hb.symm.trans hxy).trans h.ha) (fun e => hne e.symm)
  · rfl

theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom s2 d2) := by
  intro ⟨h⟩
  have hedge : D2 (h.f true) (h.f false) := h.hr true false (Or.inr ⟨rfl, rfl⟩)
  have h1 : h.f true = false := hedge.1
  have h2 : h.f true = true := h.hb
  rw [h1] at h2
  exact Bool.noConfusion h2

theorem d2_map_not_injective_into_loop :
    ∃ h : Hom d2 loop, (∀ h' : Hom d2 loop, h' = h) ∧ ∃ x y : Bool, h.f x = h.f y ∧ x ≠ y := by
  obtain ⟨h, hu⟩ := d2_initial loop
  exact ⟨h, hu, false, true, rfl, by decide⟩

def qRel {Oc V : Type} (s t : Oc → V) : V → V → Prop := fun x y => ∃ o, s o = x ∧ t o = y

theorem quiver_token {Oc V : Type} (s t : Oc → V) (o : Oc) : qRel s t (s o) (t o) :=
  ⟨o, rfl, rfl⟩

theorem quiver_irrefl_iff {Oc V : Type} (s t : Oc → V) :
    Irrefl (qRel s t) ↔ ∀ o, s o ≠ t o :=
  ⟨fun h o e => h (s o) ⟨o, rfl, e.symm⟩,
    fun h _ k => k.elim fun o ho => h o (ho.1.trans ho.2.symm)⟩

def endS {Oc : Type} (o : Oc) : Oc × Bool := (o, false)

def endT {Oc : Type} (o : Oc) : Oc × Bool := (o, true)

theorem own_ends_noloop {Oc : Type} (o : Oc) : endS o ≠ endT o :=
  fun e => Bool.noConfusion (congrArg Prod.snd e)

def glue {Oc V : Type} (s t : Oc → V) (p : Oc × Bool) : V := cond p.2 (t p.1) (s p.1)

def IsEnd {Oc V : Type} (s t : Oc → V) (v : V) : Prop := ∃ o, s o = v ∨ t o = v

def Supported {Oc V : Type} (s t : Oc → V) : Prop := ∀ v, IsEnd s t v

def oneOcc : PtdRel := ⟨Unit × Bool, qRel endS endT, endS (), endT (), quiver_token endS endT ()⟩

theorem oneOcc_initial : Initial oneOcc := by
  intro T
  refine ⟨⟨fun p => cond p.2 T.b T.a, rfl, rfl, ?_⟩, ?_⟩
  · rintro x y ⟨o, hs, ht⟩
    subst hs
    subst ht
    exact T.w
  · intro h'
    apply hom_ext
    funext p
    obtain ⟨u, b⟩ := p
    cases u
    cases b
    · exact h'.ha
    · exact h'.hb

theorem oneOcc_iso_d2 :
    ∃ (f : Hom oneOcc d2) (g : Hom d2 oneOcc), comp g f = idH oneOcc ∧ comp f g = idH d2 := by
  obtain ⟨f, _⟩ := oneOcc_initial d2
  obtain ⟨g, _⟩ := d2_initial oneOcc
  exact ⟨f, g, initial_unique oneOcc_initial _ _, initial_unique d2_initial _ _⟩

def twoOcc : PtdRel :=
  ⟨Bool × Bool, qRel endS endT, endS false, endT false, quiver_token endS endT false⟩

def twoOccA : Hom twoOcc s2 :=
  ⟨fun p => p.2, rfl, rfl, by
    rintro x y ⟨o, hs, ht⟩
    subst hs
    subst ht
    exact Or.inl ⟨rfl, rfl⟩⟩

def twoOccB : Hom twoOcc s2 :=
  ⟨fun p => cond p.1 (!p.2) p.2, rfl, rfl, by
    rintro x y ⟨o, hs, ht⟩
    subst hs
    subst ht
    cases o
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩⟩

theorem twoOcc_not_initial : ¬ Initial twoOcc := by
  intro h
  obtain ⟨u, hu⟩ := h s2
  have eqAB : twoOccA = twoOccB := (hu twoOccA).trans (hu twoOccB).symm
  have hval : twoOccA.f (true, false) = twoOccB.f (true, false) := by rw [eqAB]
  exact Bool.noConfusion hval

def Forced {M : Type 1} (bill fact : M → Prop) : Prop := ∀ m, bill m → fact m

def beginningBill (P : PtdRel) : Prop := Irrefl P.r

theorem oneOcc_bill : beginningBill oneOcc :=
  fun x => (quiver_irrefl_iff endS endT).mpr own_ends_noloop x

theorem ne_forced : Forced beginningBill (fun P => P.a ≠ P.b) :=
  fun P hP e => hP P.a (e ▸ P.w)

theorem beginning_embeds (T : PtdRel) (hT : beginningBill T) (h : Hom oneOcc T) :
    ∀ x y : oneOcc.X, h.f x = h.f y → x = y := by
  have hne : T.a ≠ T.b := ne_forced T hT
  rintro ⟨u, b⟩ ⟨u', b'⟩ e
  cases u
  cases u'
  cases b <;> cases b'
  · rfl
  · exact absurd ((h.ha.symm.trans e).trans h.hb) hne
  · exact absurd ((h.hb.symm.trans e).trans h.ha) (fun k => hne k.symm)
  · rfl

theorem step_oneway {S : Type} (step : S → S → Prop) (mu : S → Nat)
    (hmu : ∀ x y, step x y → mu x < mu y) :
    (∀ x, ¬ step x x) ∧ (∀ x y, step x y → ¬ step y x) :=
  ⟨fun x h => Nat.lt_irrefl _ (hmu x x h),
   fun x y h h' => Nat.lt_irrefl _ (Nat.lt_trans (hmu x y h) (hmu y x h'))⟩

theorem step_carries_beginning {S : Type} (step : S → S → Prop) (mu : S → Nat)
    (hmu : ∀ x y, step x y → mu x < mu y) (s s' : S) (h : step s s') :
    beginningBill ⟨S, step, s, s', h⟩ ∧
      ∀ k : Hom oneOcc ⟨S, step, s, s', h⟩, ∀ x y, k.f x = k.f y → x = y :=
  ⟨(step_oneway step mu hmu).1,
   fun k => beginning_embeds ⟨S, step, s, s', h⟩ (step_oneway step mu hmu).1 k⟩

/-- Induced oriented binary relation from a Boolean report: `false`-fiber to `true`-fiber. -/
def inducedRel {X : Type} (report : X → Bool) : X → X → Prop :=
  fun a b => report a = false ∧ report b = true

theorem inducedRel_irrefl {X : Type} (report : X → Bool) : Irrefl (inducedRel report) := by
  intro x ⟨hf, ht⟩
  exact Bool.noConfusion (hf.symm.trans ht)

/-- Pointed witnessed relation induced by a Boolean report and fiber witnesses `a, b`. -/
def inducedPtdRel {X : Type} (report : X → Bool) (a b : X)
    (ha : report a = false) (hb : report b = true) : PtdRel :=
  ⟨X, inducedRel report, a, b, ⟨ha, hb⟩⟩

theorem uniqueFibers_twoPointCarrier {X : Type} {report : X → Bool}
    (h : UniqueFibers report) : TwoPointCarrier X := by
  obtain ⟨a, ha, uniqueA⟩ := h false
  obtain ⟨b, hb, uniqueB⟩ := h true
  refine ⟨a, b, ?_, ?_⟩
  · intro same
    exact Bool.noConfusion (ha.symm.trans ((congrArg report same).trans hb))
  · intro x
    cases observed : report x
    · exact Or.inl (uniqueA x observed)
    · exact Or.inr (uniqueB x observed)

theorem licensed_induced_initial {X : Type} {frame : List UInt8}
    {rScope repScope : Nat} {report : X → Bool}
    (hLic : Licensed frame rScope repScope report)
    (a b : X) (ha : report a = false) (hb : report b = true) :
    Initial (inducedPtdRel report a b ha hb) := by
  intro T
  obtain ⟨a', ha', uniqueA⟩ := hLic.2.2 false
  obtain ⟨b', hb', uniqueB⟩ := hLic.2.2 true
  have hEqA : a = a' := uniqueA a ha
  have hEqB : b = b' := uniqueB b hb
  refine ⟨⟨fun x => cond (report x) T.b T.a, ?_, ?_, ?_⟩, ?_⟩
  · show cond (report a) T.b T.a = T.a
    rw [ha]
    rfl
  · show cond (report b) T.b T.a = T.b
    rw [hb]
    rfl
  · intro x y hxy
    show T.r (cond (report x) T.b T.a) (cond (report y) T.b T.a)
    rw [hxy.1, hxy.2]
    exact T.w
  · intro h'
    apply hom_ext
    funext x
    cases hrx : report x
    · have hxa : x = a := (uniqueA x hrx).trans hEqA.symm
      have h1 : h'.f x = T.a := (congrArg h'.f hxa).trans h'.ha
      have h2 : cond (report x) T.b T.a = T.a := by rw [hrx]; rfl
      exact h1.trans h2.symm
    · have hxb : x = b := (uniqueB x hrx).trans hEqB.symm
      have h1 : h'.f x = T.b := (congrArg h'.f hxb).trans h'.hb
      have h2 : cond (report x) T.b T.a = T.b := by rw [hrx]; rfl
      exact h1.trans h2.symm

theorem licensed_induced_iso_oneOcc_and_d2 {X : Type} {frame : List UInt8}
    {rScope repScope : Nat} {report : X → Bool}
    (hLic : Licensed frame rScope repScope report)
    (a b : X) (ha : report a = false) (hb : report b = true) :
    let P := inducedPtdRel report a b ha hb
    beginningBill P ∧
      Initial P ∧
      (∃ (f : Hom P oneOcc) (g : Hom oneOcc P), comp g f = idH P ∧ comp f g = idH oneOcc) ∧
      (∃ (f : Hom P d2) (g : Hom d2 P), comp g f = idH P ∧ comp f g = idH d2) := by
  intro P
  have hInit : Initial P := licensed_induced_initial hLic a b ha hb
  obtain ⟨fOne, _⟩ := hInit oneOcc
  obtain ⟨gOne, _⟩ := oneOcc_initial P
  obtain ⟨fD2, _⟩ := hInit d2
  obtain ⟨gD2, _⟩ := d2_initial P
  exact ⟨inducedRel_irrefl report, hInit,
    ⟨fOne, gOne, initial_unique hInit _ _, initial_unique oneOcc_initial _ _⟩,
    ⟨fD2, gD2, initial_unique hInit _ _, initial_unique d2_initial _ _⟩⟩

theorem licensed_models_beginning_and_iso_oneOcc {X : Type} {frame : List UInt8}
    {rScope repScope : Nat} {report : X → Bool}
    (hLic : Licensed frame rScope repScope report) :
    (∃ (a b : X) (ha : report a = false) (hb : report b = true),
      let P := inducedPtdRel report a b ha hb
      beginningBill P ∧
      Initial P ∧
      (∃ (f : Hom P oneOcc) (g : Hom oneOcc P), comp g f = idH P ∧ comp f g = idH oneOcc) ∧
      (∃ (f : Hom P d2) (g : Hom d2 P), comp g f = idH P ∧ comp f g = idH d2)) ∧
    (∃ occurrence : UnorderedOccurrence X, Denotes inscription occurrence ∧
      ∀ other, Denotes inscription other → other = occurrence) := by
  obtain ⟨a, ha, _⟩ := hLic.2.2 false
  obtain ⟨b, hb, _⟩ := hLic.2.2 true
  exact ⟨⟨a, b, ha, hb, licensed_induced_iso_oneOcc_and_d2 hLic a b ha hb⟩,
    licensed_has_unique_occurrence hLic⟩

theorem acceptsIndexed_models_beginning {frame : List UInt8} {rScope repScope : Nat}
    {bits : List Bool}
    (hAcc : acceptsIndexed frame rScope (some (repScope, bits)) = true) :
    Licensed frame rScope repScope bits.get ∧
      TwoPointCarrier (Fin bits.length) ∧
      (∃ (a b : Fin bits.length) (ha : bits.get a = false) (hb : bits.get b = true),
        beginningBill (inducedPtdRel bits.get a b ha hb) ∧
        (∃ (f : Hom (inducedPtdRel bits.get a b ha hb) oneOcc)
           (g : Hom oneOcc (inducedPtdRel bits.get a b ha hb)),
          comp g f = idH _ ∧ comp f g = idH oneOcc)) := by
  have hLic : Licensed frame rScope repScope bits.get :=
    (check_indexed_iff_licensed frame rScope repScope bits).mp hAcc
  obtain ⟨⟨a, b, ha, hb, hBill, _, hIso, _⟩, _⟩ :=
    licensed_models_beginning_and_iso_oneOcc hLic
  exact ⟨hLic, uniqueFibers_twoPointCarrier hLic.2.2, ⟨a, b, ha, hb, hBill, hIso⟩⟩

theorem indexed_unit_relation_and_profile_irrefl_obstruction
    {I : Type} (R : I → Unit → Unit → Bool) (obs : I → Unit → Bool)
    (u1 u2 : Unit) :
    ((∀ i : I, R i () () = false) → (∀ i : I, R i u1 u2 = false)) ∧
    (∀ i : I, ((!R i () ()) && R i u1 u2) = false) ∧
    (∀ i : I, (obs i u1 != obs i u2) = false) := by
  cases u1
  cases u2
  refine ⟨?_, ?_, ?_⟩
  · intro hirr i
    exact hirr i
  · intro i
    cases R i () () <;> decide
  · intro i
    cases obs i () <;> decide

theorem bytes_underdetermine_occurrence :
    (receive markBytes = some .mark ∧ inscription = "<>") ∧
    (¬ ∃ classify : String → Bool,
      ∀ X : Type, classify inscription = true ↔ Nonempty (Ends X)) ∧
    (∀ r : Unit → Unit → Prop, Irrefl r → ∀ u v : Unit, ¬ r u v) ∧
    (¬ ∃ P : PtdRel, P.X = Unit ∧ beginningBill P) := by
  refine ⟨⟨rfl, rfl⟩, inscription_underdetermines_floor, ?_, ?_⟩
  · intro r hr u v
    cases u
    cases v
    exact hr ()
  · rintro ⟨P, hX, hBill⟩
    have hneq : P.a ≠ P.b := ne_forced P hBill
    have heq : P.a = P.b := by
      have : ∀ x y : P.X, x = y := by
        rw [hX]
        intro x y
        cases x
        cases y
        rfl
      exact this P.a P.b
    exact hneq heq

theorem dropping_unique_fibers_collapses_relation :
    let constFalse : Bool → Bool := fun _ => false
    (receive markBytes = some .mark ∧ (0 : Nat) = 0) ∧
    ¬ UniqueFibers constFalse ∧
    ¬ Licensed markBytes 0 0 constFalse ∧
    (∀ x y : Bool, ¬ inducedRel constFalse x y) ∧
    (acceptsIndexed markBytes 0 (some (0, [false, false])) = false) ∧
    (acceptsIndexed markBytes 0 (some (0, [false, true, false])) = false) := by
  intro constFalse
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨e, he, _⟩ := h true
    exact Bool.noConfusion he
  · intro hLic
    obtain ⟨e, he, _⟩ := hLic.2.2 true
    exact Bool.noConfusion he
  · intro x y hxy
    exact Bool.noConfusion hxy.2
  · decide
  · decide

/-- Packaged Pre-Genesis offer carrying raw frame, scope, carrier, and Boolean report. -/
structure PreGenesisOffer where
  frame : List UInt8
  receiptScope : Nat
  reportScope : Nat
  X : Type
  report : X → Bool

/-- Running Pre-Genesis history `x = ("<>", Bool, id)`. -/
def preGenesisHistoryX : PreGenesisOffer :=
  ⟨markBytes, 0, 0, Bool, fun b => b⟩

/-- Running Pre-Genesis history `y = ("<>", Unit, const false)`. -/
def preGenesisHistoryY : PreGenesisOffer :=
  ⟨markBytes, 0, 0, Unit, fun _ => false⟩

/-- Running Pre-Genesis pair `(x, y)`: both produce identical raw frame receipt
`markBytes`, yet `x` satisfies `Licensed` and induces a `beginningBill` model
isomorphic to `oneOcc` and `d2`, whereas `y` fails `Licensed` and supports no
`beginningBill` model on `Unit`. -/
theorem pregenesis_running_pair :
    (preGenesisHistoryX.frame = markBytes ∧
      preGenesisHistoryY.frame = markBytes ∧
      receive preGenesisHistoryX.frame = receive preGenesisHistoryY.frame ∧
      receive preGenesisHistoryX.frame = some .mark) ∧
    (Licensed preGenesisHistoryX.frame preGenesisHistoryX.receiptScope
        preGenesisHistoryX.reportScope preGenesisHistoryX.report ∧
      (∃ (a b : Bool) (ha : preGenesisHistoryX.report a = false)
          (hb : preGenesisHistoryX.report b = true),
        beginningBill (inducedPtdRel preGenesisHistoryX.report a b ha hb) ∧
        (∃ (f : Hom (inducedPtdRel preGenesisHistoryX.report a b ha hb) oneOcc)
           (g : Hom oneOcc (inducedPtdRel preGenesisHistoryX.report a b ha hb)),
          comp g f = idH _ ∧ comp f g = idH oneOcc))) ∧
    (¬ Licensed preGenesisHistoryY.frame preGenesisHistoryY.receiptScope
        preGenesisHistoryY.reportScope preGenesisHistoryY.report ∧
      ¬ ∃ P : PtdRel, P.X = preGenesisHistoryY.X ∧ beginningBill P) ∧
    receive malformedBytes = none := by
  have hLicX : Licensed preGenesisHistoryX.frame preGenesisHistoryX.receiptScope
      preGenesisHistoryX.reportScope preGenesisHistoryX.report := by
    refine ⟨rfl, rfl, ?_⟩
    intro bit
    refine ⟨bit, rfl, fun z hz => hz⟩
  obtain ⟨⟨a, b, ha, hb, hBill, _, hIso, _⟩, _⟩ :=
    licensed_models_beginning_and_iso_oneOcc hLicX
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨hLicX, ⟨a, b, ha, hb, hBill, hIso⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · intro hLicY
    obtain ⟨_, hu, _⟩ := hLicY.2.2 true
    exact Bool.noConfusion hu
  · exact bytes_underdetermine_occurrence.2.2.2
  · decide

/-- Difference kernel: a carrier equipped with an irreflexive difference relation. -/
structure DiffKernel (H : Type) where
  rel : H → H → Prop
  irrefl : Irrefl rel

/-- Every Boolean report induces a two-fiber difference kernel via `inducedRel`. -/
def kernelOfReport {H : Type} (report : H → Bool) : DiffKernel H :=
  ⟨inducedRel report, inducedRel_irrefl report⟩

theorem unit_diffKernel_empty (K : DiffKernel Unit) (u v : Unit) : ¬ K.rel u v := by
  cases u
  cases v
  exact K.irrefl ()

theorem licensed_nonempty_diffKernel {X : Type} {frame : List UInt8}
    {rScope repScope : Nat} {report : X → Bool}
    (hLic : Licensed frame rScope repScope report) :
    ∃ a b : X, a ≠ b ∧ (kernelOfReport report).rel a b := by
  obtain ⟨a, ha, _⟩ := hLic.2.2 false
  obtain ⟨b, hb, _⟩ := hLic.2.2 true
  refine ⟨a, b, ?_, ⟨ha, hb⟩⟩
  intro hEq
  exact Bool.noConfusion (ha.symm.trans ((congrArg report hEq).trans hb))

/-! ### Choice-free listed-history reconstruction (`ListedHistorySummary.lean`) -/

section ListedHistory

variable {H V S : Type}

def FiberConstantOn (hs : List H) (report : H → V) (answer : H → S) : Prop :=
  ∀ h ∈ hs, ∀ h' ∈ hs, report h = report h' → answer h = answer h'

instance [DecidableEq V] [DecidableEq S] (hs : List H) (report : H → V)
    (answer : H → S) : Decidable (FiberConstantOn hs report answer) :=
  inferInstanceAs
    (Decidable (∀ h ∈ hs, ∀ h' ∈ hs, report h = report h' → answer h = answer h'))

def recon [DecidableEq V] (hs : List H) (report : H → V) (answer : H → S)
    (v : V) : Option S :=
  (hs.find? (fun h => decide (report h = v))).map answer

def ReportImage (report : H → V) := {v : V // ∃ h, report h = v}

theorem find?_cons_true {p : H → Bool} {a : H} {t : List H} (ha : p a = true) :
    (a :: t).find? p = some a := by
  show (match p a with | true => some a | false => t.find? p) = some a
  rw [ha]

theorem find?_cons_false {p : H → Bool} {a : H} {t : List H} (ha : p a = false) :
    (a :: t).find? p = t.find? p := by
  show (match p a with | true => some a | false => t.find? p) = t.find? p
  rw [ha]

theorem find?_of_mem {p : H → Bool} :
    ∀ {hs : List H} {h : H}, h ∈ hs → p h = true →
      ∃ h₀, hs.find? p = some h₀ ∧ h₀ ∈ hs ∧ p h₀ = true := by
  intro hs
  induction hs with
  | nil => intro h hmem; exact absurd hmem (List.not_mem_nil)
  | cons a t ih =>
    intro h hmem hp
    cases ha : p a with
    | true => exact ⟨a, find?_cons_true ha, List.mem_cons_self, ha⟩
    | false =>
      have hmem' : h ∈ t := by
        cases hmem with
        | head => exact absurd hp (by rw [ha]; exact Bool.false_ne_true)
        | tail _ ht => exact ht
      obtain ⟨h₀, hfind, hmem₀, hp₀⟩ := ih hmem' hp
      refine ⟨h₀, ?_, List.mem_cons_of_mem a hmem₀, hp₀⟩
      rw [find?_cons_false ha]
      exact hfind

theorem find?_eq_none_iff' {p : H → Bool} :
    ∀ {hs : List H}, hs.find? p = none ↔ ∀ h ∈ hs, p h = false := by
  intro hs
  induction hs with
  | nil =>
    constructor
    · intro _ h hmem; exact absurd hmem (List.not_mem_nil)
    · intro _; rfl
  | cons a t ih =>
    constructor
    · intro hnone h hmem
      cases ha : p a with
      | true =>
        rw [find?_cons_true ha] at hnone
        exact nomatch hnone
      | false =>
        rw [find?_cons_false ha] at hnone
        cases hmem with
        | head => exact ha
        | tail _ hmem' => exact ih.mp hnone h hmem'
    · intro hall
      have ha : p a = false := hall a List.mem_cons_self
      rw [find?_cons_false ha]
      exact ih.mpr (fun h hmem => hall h (List.mem_cons_of_mem a hmem))

theorem option_get_of_eq_some {α : Type} {o : Option α} {a : α}
    (e : o = some a) (hs : o.isSome = true) : o.get hs = a := by
  subst e
  rfl

theorem recon_of_fiberConstant [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S)
    (hc : FiberConstantOn hs report answer) :
    ∀ h ∈ hs, recon hs report answer (report h) = some (answer h) := by
  intro h hmem
  have hp : decide (report h = report h) = true := decide_eq_true rfl
  obtain ⟨h₀, hfind, hmem₀, hp₀⟩ :=
    find?_of_mem (p := fun h' => decide (report h' = report h)) hmem hp
  have heq : report h₀ = report h := of_decide_eq_true hp₀
  unfold recon
  rw [hfind]
  show some (answer h₀) = some (answer h)
  rw [hc h₀ hmem₀ h hmem heq]

theorem fiberConstant_of_recon [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S)
    (hr : ∀ h ∈ hs, recon hs report answer (report h) = some (answer h)) :
    FiberConstantOn hs report answer := by
  intro h hmem h' hmem' heq
  have e1 := hr h hmem
  have e2 := hr h' hmem'
  rw [heq] at e1
  rw [e1] at e2
  exact Option.some.inj e2

theorem listed_history_report_criterion [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S) :
    (∀ h ∈ hs, recon hs report answer (report h) = some (answer h)) ↔
      FiberConstantOn hs report answer :=
  ⟨fiberConstant_of_recon hs report answer, recon_of_fiberConstant hs report answer⟩

theorem recon_eq_none_iff [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S) (v : V) :
    recon hs report answer v = none ↔ ∀ h ∈ hs, report h ≠ v := by
  unfold recon
  constructor
  · intro hnone h hmem hv
    cases hfind : hs.find? (fun h => decide (report h = v)) with
    | none =>
      have hall := find?_eq_none_iff'.mp hfind h hmem
      have : decide (report h = v) = true := decide_eq_true hv
      rw [this] at hall
      exact Bool.noConfusion hall
    | some h₀ =>
      rw [hfind] at hnone
      exact nomatch hnone
  · intro hne
    have hnone : hs.find? (fun h => decide (report h = v)) = none :=
      find?_eq_none_iff'.mpr (fun h hmem => decide_eq_false (hne h hmem))
    rw [hnone]
    rfl

theorem recon_eq_none_of_off_image [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S) (v : V)
    (hne : ∀ h ∈ hs, report h ≠ v) : recon hs report answer v = none :=
  (recon_eq_none_iff hs report answer v).mpr hne

theorem off_image_of_recon_eq_none [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S) (v : V)
    (hnone : recon hs report answer v = none) : ∀ h ∈ hs, report h ≠ v :=
  (recon_eq_none_iff hs report answer v).mp hnone

theorem recon_unique [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S)
    (f : V → Option S) (hf : ∀ h ∈ hs, f (report h) = some (answer h)) :
    ∀ h ∈ hs, recon hs report answer (report h) = f (report h) := by
  intro h hmem
  have hp : decide (report h = report h) = true := decide_eq_true rfl
  obtain ⟨h₀, hfind, hmem₀, hp₀⟩ :=
    find?_of_mem (p := fun h' => decide (report h' = report h)) hmem hp
  have heq : report h₀ = report h := of_decide_eq_true hp₀
  unfold recon
  rw [hfind]
  show some (answer h₀) = f (report h)
  rw [← hf h₀ hmem₀, heq]

theorem listed_factor_exists [DecidableEq V]
    (hs : List H) (report : H → V) (answer : H → S)
    (complete : ∀ h, h ∈ hs)
    (hc : ∀ h h', report h = report h' → answer h = answer h') :
    ∃ factor : ReportImage report → S,
      ∀ h, factor ⟨report h, ⟨h, rfl⟩⟩ = answer h := by
  have hc' : FiberConstantOn hs report answer :=
    fun h _ h' _ heq => hc h h' heq
  have hsome : ∀ v : ReportImage report,
      (recon hs report answer v.val).isSome = true := by
    intro v
    obtain ⟨h, hh⟩ := v.property
    rw [← hh, recon_of_fiberConstant hs report answer hc' h (complete h)]
    rfl
  refine ⟨fun v => (recon hs report answer v.val).get (hsome v), ?_⟩
  intro h
  exact option_get_of_eq_some
    (recon_of_fiberConstant hs report answer hc' h (complete h))
    (hsome ⟨report h, ⟨h, rfl⟩⟩)

theorem listed_receipt_check_examples :
    recon [0, 1, 2] (fun h : Nat => h % 2) (fun h : Nat => h % 2) 0 = some 0 ∧
    recon [0, 1, 2] (fun h : Nat => h % 2) (fun h : Nat => h % 2) 2 = none ∧
    FiberConstantOn [0, 1, 2] (fun h : Nat => h % 2) (fun h : Nat => h % 2) ∧
    ¬ FiberConstantOn [0, 1, 2] (fun h : Nat => h % 2) (fun h : Nat => h) := by
  decide

end ListedHistory

end PreGenesis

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

/-- Read back an answer by consulting the first listed occasion with the same report. -/
def decodeOn (W : List H) (report : H → R) (need : H → A) (fallback : A) (r : R) : A :=
  match W.find? (fun y => decide (report y = r)) with
  | some y => need y
  | none => fallback

theorem decoder_of_no_collision [DecidableEq A] (W : List H) (hW : ∀ h, h ∈ W)
    (report : H → R) (need : H → A) (fallback : A)
    (hno : ∀ a b, ¬ Collision report need a b) :
    ∀ x, decodeOn W report need fallback (report x) = need x := by
  intro x
  unfold decodeOn
  cases hf : W.find? (fun y => decide (report y = report x)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (decide_eq_true rfl) (hf x (hW x))
  | some h =>
    have hr : report h = report x :=
      of_decide_eq_true (List.find?_some (p := fun y => decide (report y = report x)) hf)
    exact Decidable.byContradiction (fun hne => hno h x ⟨hr, hne⟩)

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

/-! ## 3. The ladder of added structure

Each rung is one use of `Rule.addStructure`. Where a rung meets an obstruction
(an equation with no solution, a refused predecessor, a matrix that is not a
single tensor), the next rung removes it by adding structure, never by
erasing the demand. -/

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

/-! ## 3A. The S(n) arithmetic and capacity tower (`ANA-001-SN`)

Complete `Init`-only S(n) arithmetic tower (`Tally → BalInt → SnGauss → SnGaussRat`),
first-reporting under four terms, `LawfulLift` & constructive `fin_pigeonhole` capacity,
carrier and report boundaries, packet/profile contracts, `snGaussRat_no_sqrt_two`,
`heron_step_residual`, non-contraction witnesses, and the `Q-01`..`Q-07` frontier register.
Zero `sorry`, zero `Classical.choice`, zero Mathlib, zero custom axioms. -/

end Aleph001

namespace SN

section ModPrelude

/-!
# ANA-001 S(n): shared apartness interface

Adapted from the supplied SnArithmetic.lean; source provenance is in provenance.json.
The host is Lean 4.33.0 with Init. See ANA-001_Sn.md for assumptions and scope.
-/


/-- Apartness interface. Later modules prove its fields for their constructed carriers. -/
structure IsApart {X : Type} (r : X → X → Prop) : Prop where
  irrefl  : ∀ x, ¬ r x x
  symm    : ∀ x y, r x y → r y x
  cotrans : ∀ x y, r x y → ∀ z, r x z ∨ r z y

end ModPrelude

section ModFirstReports

/-!
# ANA-001 S(n): first reports under four explicit terms

Adapted from the supplied SnArithmetic.lean; source provenance is in provenance.json.
The host is Lean 4.33.0 with Init. See ANA-001_Sn.md for assumptions and scope.
-/


namespace FirstAdmission

/-! ## 1.1 Pre-Grammar First Reporting under Terms (Zero `Tally`, Zero `Nat`) -/

/-- Starting with an empty expression space `Empty`, no report map can ever emit a report. -/
theorem no_report_in_empty_expr : ¬ ∃ (_rep : Unit → Empty), True := by
  rintro ⟨rep, _⟩
  exact nomatch (rep ())

/-- Pre-grammar transition record before `Tally := empty | extend` is accepted:
- `R`: arbitrary type of available reports,
- `M`: arbitrary type of count labels with two distinct labels `cZero ≠ cOne`,
- `val0`, `val1`: meaning maps at step 0 (empty repertoire) and step 1 (post-terms repertoire),
- `count`: counting readout on finite lists of retained reports, with `count [] = cZero`,
- `initRep`: optional report emitted for the empty repertoire,
- `rep1`: repertoire evaluated next. -/
structure FirstAdmissionSystem where
  R        : Type
  M        : Type
  cZero    : M
  cOne     : M
  lblNe    : cZero ≠ cOne
  val0     : R → M
  val1     : R → M
  count    : List R → M
  countNil : count [] = cZero
  initRep  : Option R
  rep1     : List R

/-- Term 1 (`T_report`): the initial empty-repertoire demand emits a report `r0` denoting `cZero`. -/
def T_report (S : FirstAdmissionSystem) : Prop :=
  ∃ r0 : S.R, S.initRep = some r0 ∧ S.val0 r0 = S.cZero

/-- Term 2 (`T_retain`): the emitted absence-report `r0` is retained inside the counted repertoire `rep1`. -/
def T_retain (S : FirstAdmissionSystem) : Prop :=
  ∀ r0 : S.R, S.initRep = some r0 → r0 ∈ S.rep1

/-- Term 3 (`T_distinct`): retaining `r0` inside `rep1` preserves `r0`'s prior meaning (`val1 r0 = val0 r0`)
and yields a repertoire whose count is `cOne` (distinct from `cZero`). -/
def T_distinct (S : FirstAdmissionSystem) : Prop :=
  (∀ r0 : S.R, S.initRep = some r0 → S.val1 r0 = S.val0 r0) ∧
  (∀ r0 : S.R, r0 ∈ S.rep1 → S.count S.rep1 = S.cOne)

/-- Term 4 (`T_renew`): the counting demand is renewed on `rep1` (there exists a report `r1` denoting `count rep1`). -/
def T_renew (S : FirstAdmissionSystem) : Prop :=
  ∃ r1 : S.R, S.val1 r1 = S.count S.rep1

/-- **Main First-Reporting Theorem (pre-grammar, zero `Tally`, zero `Nat`):**
Under all four declared terms `T_report ∧ T_retain ∧ T_distinct ∧ T_renew`,
the supplied report carrier must contain at least two distinct reports (`r1 ≠ r0`),
with `val1 r0 = cZero` and `val1 r1 = cOne`. -/
theorem first_four_terms_force_second_distinct_report (S : FirstAdmissionSystem)
    (hRep : T_report S) (hRet : T_retain S) (hDist : T_distinct S) (hRen : T_renew S) :
    ∃ r0 r1 : S.R, r1 ≠ r0 ∧ S.val1 r0 = S.cZero ∧ S.val1 r1 = S.cOne := by
  rcases hRep with ⟨r0, hInit, hVal0⟩
  have hr0Mem : r0 ∈ S.rep1 := hRet r0 hInit
  have hVal1_r0 : S.val1 r0 = S.cZero := (hDist.1 r0 hInit).trans hVal0
  have hCnt1 : S.count S.rep1 = S.cOne := hDist.2 r0 hr0Mem
  rcases hRen with ⟨r1, hVal1_r1⟩
  rw [hCnt1] at hVal1_r1
  have hNe : r1 ≠ r0 := by
    intro hEq
    subst hEq
    exact S.lblNe (hVal1_r0.symm.trans hVal1_r1)
  exact ⟨r0, r1, hNe, hVal1_r0, hVal1_r1⟩

/-- Helper predicate: growth halts at ≤ 1 distinct report (`R` is a subsingleton). -/
def HaltsAtMostOne (R : Type) : Prop := ∀ x y : R, x = y

/-- Empty-carrier boundary: both `T_report` and `T_renew` fail.
This is not a single-term independence witness. -/
def cmDropReportEmpty : FirstAdmissionSystem where
  R        := Empty
  M        := Bool
  cZero    := false
  cOne     := true
  lblNe    := Bool.noConfusion
  val0     := Empty.elim
  val1     := Empty.elim
  count    := fun _ => false
  countNil := rfl
  initRep  := none
  rep1     := []

theorem cm_fa_drop_report_empty :
    ¬ T_report cmDropReportEmpty ∧
    T_retain cmDropReportEmpty ∧
    T_distinct cmDropReportEmpty ∧
    ¬ T_renew cmDropReportEmpty ∧
    HaltsAtMostOne cmDropReportEmpty.R := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨r0, _⟩; exact nomatch r0
  · intro r0; exact nomatch r0
  · intro r0; exact nomatch r0
  · intro r0; exact nomatch r0
  · rintro ⟨r1, _⟩; exact nomatch r1
  · intro x; exact nomatch x

/-- Countermodel FA-2 (drop `T_retain`): `r0` is written on an external scratchpad outside `rep1`,
so `rep1 = []` stays empty, its count remains `cZero`, `r0` already answers it, and growth halts at 1. -/
def cmDropRetainExternal : FirstAdmissionSystem where
  R        := Unit
  M        := Bool
  cZero    := false
  cOne     := true
  lblNe    := Bool.noConfusion
  val0     := fun _ => false
  val1     := fun _ => false
  count    := fun xs => match xs with | [] => false | _ :: _ => true
  countNil := rfl
  initRep  := some ()
  rep1     := []

theorem cm_fa_drop_retain_external :
    T_report cmDropRetainExternal ∧
    ¬ T_retain cmDropRetainExternal ∧
    T_distinct cmDropRetainExternal ∧
    T_renew cmDropRetainExternal ∧
    HaltsAtMostOne cmDropRetainExternal.R := by
  refine ⟨⟨(), rfl, rfl⟩, ?_, ⟨fun _ _ => rfl, ?_⟩, ⟨(), rfl⟩, fun () () => rfl⟩
  · intro hRet
    exact nomatch (hRet () rfl)
  · intro _ hMem
    exact nomatch hMem

/-- Countermodel FA-3 (drop `T_distinct`): rebinding `r0`'s meaning from `cZero` to `cOne` allows a
1-report carrier `Unit` to satisfy `val1 () = count [()] = cOne` without a second report. -/
def cmDropDistinctRebind : FirstAdmissionSystem where
  R        := Unit
  M        := Bool
  cZero    := false
  cOne     := true
  lblNe    := Bool.noConfusion
  val0     := fun _ => false
  val1     := fun _ => true
  count    := fun xs => match xs with | [] => false | _ :: _ => true
  countNil := rfl
  initRep  := some ()
  rep1     := [()]

theorem cm_fa_drop_distinct_rebind :
    T_report cmDropDistinctRebind ∧
    T_retain cmDropDistinctRebind ∧
    ¬ T_distinct cmDropDistinctRebind ∧
    T_renew cmDropDistinctRebind ∧
    HaltsAtMostOne cmDropDistinctRebind.R := by
  refine ⟨⟨(), rfl, rfl⟩, fun () _ => List.Mem.head _, ?_, ⟨(), rfl⟩, fun () () => rfl⟩
  intro ⟨hPres, _⟩
  exact Bool.noConfusion (hPres () rfl)

/-- Countermodel FA-4 (drop `T_renew`): the initial report is retained with its meaning,
but no element of this one-report carrier denotes the enlarged count `cOne`.
This refutes successful renewed reporting; it does not encode whether a demand was requested. -/
def cmDropRenewOneShot : FirstAdmissionSystem where
  R        := Unit
  M        := Bool
  cZero    := false
  cOne     := true
  lblNe    := Bool.noConfusion
  val0     := fun _ => false
  val1     := fun _ => false
  count    := fun xs => match xs with | [] => false | _ :: _ => true
  countNil := rfl
  initRep  := some ()
  rep1     := [()]

theorem cm_fa_drop_renew_one_shot :
    T_report cmDropRenewOneShot ∧
    T_retain cmDropRenewOneShot ∧
    T_distinct cmDropRenewOneShot ∧
    ¬ T_renew cmDropRenewOneShot ∧
    HaltsAtMostOne cmDropRenewOneShot.R := by
  refine ⟨⟨(), rfl, rfl⟩, fun () _ => List.Mem.head _, ⟨fun _ _ => rfl, ?_⟩, ?_, fun () () => rfl⟩
  · intro _ hMem
    cases hMem with
    | head => rfl
    | tail _ h => exact nomatch h
  · rintro ⟨_, hEq⟩
    exact Bool.noConfusion hEq

/-- One-term independence repair: only the initial successful-report term fails.
The sole report still answers the renewed empty-repertoire count. -/
def cmDropReportOnlySingleton : FirstAdmissionSystem where
  R        := Unit
  M        := Bool
  cZero    := false
  cOne     := true
  lblNe    := Bool.noConfusion
  val0     := fun _ => false
  val1     := fun _ => false
  count    := fun _ => false
  countNil := rfl
  initRep  := none
  rep1     := []

theorem cm_fa_drop_report_only_singleton :
    ¬ T_report cmDropReportOnlySingleton ∧
    T_retain cmDropReportOnlySingleton ∧
    T_distinct cmDropReportOnlySingleton ∧
    T_renew cmDropReportOnlySingleton ∧
    HaltsAtMostOne cmDropReportOnlySingleton.R := by
  refine ⟨?_, ?_, ⟨fun _ _ => rfl, ?_⟩, ⟨(), rfl⟩, fun () () => rfl⟩
  · rintro ⟨r0, hInit, _⟩
    cases hInit
  · intro r0 hInit
    cases hInit
  · intro r0 hMem
    exact nomatch hMem

end FirstAdmission

end ModFirstReports

section ModFramework

/-!
# ANA-001 S(n): tasks, capacity, and admissible extensions

Adapted from the supplied SnArithmetic.lean; source provenance is in provenance.json.
The host is Lean 4.33.0 with Init. See ANA-001_Sn.md for assumptions and scope.
-/


namespace FirstAdmission

/-! ## 1.2 Standalone `Ch03_SnMssnCapacity` Framework & First-Fragment Bridge -/

structure ReportTask (X : Type u) (P : Type v) (Y : Type w) where
  rep  : X → P
  need : X → Y

structure Obstruction {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) : Type max u w where
  x        : X
  y        : X
  sameRep  : T.rep x = T.rep y
  diffNeed : T.need x ≠ T.need y

def Eliminable {X : Type u} {P : Type v} {Y : Type w}
    (T : ReportTask X P Y) : Prop :=
  ∃ g : P → Y, ∀ x, g (T.rep x) = T.need x

theorem not_eliminable_of_obstruction {X : Type u} {P : Type v} {Y : Type w}
    {T : ReportTask X P Y} (obs : Obstruction T) : ¬ Eliminable T := by
  rintro ⟨g, hg⟩
  apply obs.diffNeed
  rw [← hg obs.x, ← hg obs.y, obs.sameRep]

structure Stage (X : Type u) : Type (max u (v + 1)) where
  glyphCount : Nat
  Expr       : Type v
  rep        : X → Expr

structure LawfulLift {X : Type u} (S S' : Stage.{u, v} X) where
  addedGlyphs    : Nat
  countLaw       : S'.glyphCount = S.glyphCount + addedGlyphs
  glyphEmbed     : Fin S.glyphCount → Fin S'.glyphCount
  glyphEmbed_inj : Function.Injective glyphEmbed
  embed          : S.Expr → S'.Expr
  retract        : S'.Expr → Option S.Expr
  retract_iff    : ∀ e' e, retract e' = some e ↔ embed e = e'
  zeroCost_surj  : addedGlyphs = 0 → Function.Surjective embed
  forget         : S'.Expr → S.Expr
  forget_rep     : ∀ x, forget (S'.rep x) = S.rep x

def Resolves {X : Type u} {Y : Type w} (need : X → Y) (S' : Stage.{u, v} X) : Prop :=
  ∀ x y, S'.rep x = S'.rep y → need x = need y

structure ExtensionClass (X : Type u) (Y : Type w) (S : Stage.{u, v} X) (need : X → Y) where
  Admissible : (S' : Stage.{u, v} X) → LawfulLift S S' → Prop

inductive EvolutionStep {X : Type u} {Y : Type w}
    (S : Stage.{u, v} X) (need : X → Y) (C : ExtensionClass X Y S need) where
  | eliminate
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (zeroCost : lift.addedGlyphs = 0)
      (admitted : C.Admissible S' lift)
      (resolved : Resolves need S')
  | minimalLift
      (k : Nat)
      (kPos : 0 < k)
      (S' : Stage.{u, v} X)
      (lift : LawfulLift S S')
      (exactCost : lift.addedGlyphs = k)
      (admitted : C.Admissible S' lift)
      (resolved : Resolves need S')
      (minimal : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
        C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs)
  | stuck
      (noRes : ∀ (S' : Stage.{u, v} X) (lift : LawfulLift S S'),
        C.Admissible S' lift → ¬ Resolves need S')

structure WitnessTower (X : Type u) : Type (max u (v + 1)) where
  stage  : Nat → Stage.{u, v} X
  liftAt : ∀ n, LawfulLift (stage n) (stage (n + 1))

def HasCapacity {X : Type u} (cap : Nat → Nat) (S : Stage.{u, v} X) : Prop :=
  ∃ code : S.Expr → Fin (cap S.glyphCount), Function.Injective code

private def findHit {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    (k : Nat) → k ≤ n + 1 → Option (Fin (n + 1))
  | 0, _ => none
  | k + 1, hk =>
    let i : Fin (n + 1) := ⟨k, hk⟩
    if f i.castSucc = last then some i
    else findHit f last k (Nat.le_of_lt hk)

private theorem findHit_some {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1) (i : Fin (n + 1)),
      findHit f last k hk = some i → f i.castSucc = last
  | 0, _, _, h => by cases h
  | k + 1, hk, i, h => by
    dsimp only [findHit] at h
    split at h
    · injection h with hEq
      subst hEq
      assumption
    · exact findHit_some f last k (Nat.le_of_lt hk) i h

private theorem findHit_none {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1),
      findHit f last k hk = none →
      ∀ (i : Fin (n + 1)), i.val < k → f i.castSucc ≠ last
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i.val)
  | k + 1, hk, h, i, hi => by
    dsimp only [findHit] at h
    split at h
    · cases h
    · rename_i hNe
      cases Nat.lt_succ_iff_lt_or_eq.mp hi with
      | inl hLt => exact findHit_none f last k (Nat.le_of_lt hk) h i hLt
      | inr hEq =>
        have hIdx : i = ⟨k, hk⟩ := Fin.ext hEq
        subst hIdx
        exact hNe

private def shrinkVal {n : Nat} (lastVal y : Fin (n + 1)) (hy : y ≠ lastVal) : Fin n :=
  if hLt : y.val < lastVal.val then
    ⟨y.val, Nat.lt_of_lt_of_le hLt (Nat.le_of_lt_succ lastVal.isLt)⟩
  else
    ⟨y.val - 1, by
      have hyLt : y.val < n + 1 := y.isLt
      have hGt : lastVal.val < y.val :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt hLt) (fun hv => hy (Fin.ext hv.symm))
      exact Nat.sub_lt_right_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le lastVal.val) hGt)
        (Nat.lt_of_lt_of_le hyLt (Nat.le_refl (n + 1)))⟩

private theorem shrinkVal_val_lt {n : Nat} {lastVal y : Fin (n + 1)} (hy : y ≠ lastVal)
    (hlt : y.val < lastVal.val) : (shrinkVal lastVal y hy).val = y.val := by
  dsimp only [shrinkVal]
  rw [dif_pos hlt]

private theorem shrinkVal_val_ge {n : Nat} {lastVal y : Fin (n + 1)} (hy : y ≠ lastVal)
    (hge : ¬ y.val < lastVal.val) : (shrinkVal lastVal y hy).val = y.val - 1 := by
  dsimp only [shrinkVal]
  rw [dif_neg hge]

private theorem nat_sub_one_inj {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : a - 1 = b - 1) : a = b := by
  cases a with
  | zero => exact absurd ha (Nat.lt_irrefl 0)
  | succ a' =>
    cases b with
    | zero => exact absurd hb (Nat.lt_irrefl 0)
    | succ b' => exact congrArg Nat.succ h

private theorem shrinkVal_inj {n : Nat} {lastVal y₁ y₂ : Fin (n + 1)}
    (hy₁ : y₁ ≠ lastVal) (hy₂ : y₂ ≠ lastVal)
    (hEq : shrinkVal lastVal y₁ hy₁ = shrinkVal lastVal y₂ hy₂) : y₁ = y₂ := by
  have hVal : (shrinkVal lastVal y₁ hy₁).val = (shrinkVal lastVal y₂ hy₂).val :=
    congrArg Fin.val hEq
  by_cases h1 : y₁.val < lastVal.val <;> by_cases h2 : y₂.val < lastVal.val
  · rw [shrinkVal_val_lt hy₁ h1, shrinkVal_val_lt hy₂ h2] at hVal
    exact Fin.ext hVal
  · rw [shrinkVal_val_lt hy₁ h1, shrinkVal_val_ge hy₂ h2] at hVal
    have hGt2 : lastVal.val < y₂.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun hv => hy₂ (Fin.ext hv.symm))
    have hLe : lastVal.val ≤ y₁.val := by
      have : lastVal.val ≤ y₂.val - 1 := Nat.le_pred_of_lt hGt2
      rwa [← hVal] at this
    exact absurd hLe (Nat.not_le_of_gt h1)
  · rw [shrinkVal_val_ge hy₁ h1, shrinkVal_val_lt hy₂ h2] at hVal
    have hGt1 : lastVal.val < y₁.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun hv => hy₁ (Fin.ext hv.symm))
    have hLe : lastVal.val ≤ y₂.val := by
      have : lastVal.val ≤ y₁.val - 1 := Nat.le_pred_of_lt hGt1
      rwa [hVal] at this
    exact absurd hLe (Nat.not_le_of_gt h2)
  · rw [shrinkVal_val_ge hy₁ h1, shrinkVal_val_ge hy₂ h2] at hVal
    have hPos1 : 0 < y₁.val := Nat.lt_of_le_of_lt (Nat.zero_le _)
      (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun hv => hy₁ (Fin.ext hv.symm)))
    have hPos2 : 0 < y₂.val := Nat.lt_of_le_of_lt (Nat.zero_le _)
      (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun hv => hy₂ (Fin.ext hv.symm)))
    exact Fin.ext (nat_sub_one_inj hPos1 hPos2 hVal)

/-- Constructive finite pigeonhole principle (`0 Classical.choice`, `0 propext`). -/
theorem fin_pigeonhole :
    ∀ {n : Nat} (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f => by
    let lastIdx : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let lastVal : Fin (n + 1) := f lastIdx
    cases hSearch : findHit f lastVal (n + 1) (Nat.le_refl (n + 1)) with
    | some i =>
      refine ⟨i.castSucc, lastIdx, ?_, findHit_some f lastVal (n + 1) (Nat.le_refl _) i hSearch⟩
      intro hEq
      have hVal : i.val = n + 1 := congrArg Fin.val hEq
      exact absurd hVal (Nat.ne_of_lt i.isLt)
    | none =>
      have hAvoid : ∀ i : Fin (n + 1), f i.castSucc ≠ lastVal := fun i =>
        findHit_none f lastVal (n + 1) (Nat.le_refl _) hSearch i i.isLt
      let shrink (i : Fin (n + 1)) : Fin n :=
        shrinkVal lastVal (f i.castSucc) (hAvoid i)
      rcases fin_pigeonhole shrink with ⟨i, j, hNe, hEqShrink⟩
      refine ⟨i.castSucc, j.castSucc, ?_, shrinkVal_inj (hAvoid i) (hAvoid j) hEqShrink⟩
      intro hEq
      exact hNe (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hEq))

/-- **First-Fragment witness (`Ch03` alone generates no counting demand):**
There exists a valid `WitnessTower Unit` whose `addedGlyphs = 0` at every stage. -/
theorem ch03_alone_no_demand :
    ∃ T : WitnessTower.{0, 0} Unit, ∀ n, (T.liftAt n).addedGlyphs = 0 := by
  let S₀ : Stage.{0, 0} Unit := { glyphCount := 0, Expr := Unit, rep := fun _ => () }
  let L₀ : LawfulLift S₀ S₀ :=
    { addedGlyphs := 0
      countLaw := rfl
      glyphEmbed := id
      glyphEmbed_inj := fun _ _ h => h
      embed := id
      retract := some
      retract_iff := fun e' e => ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩
      zeroCost_surj := fun _ u => ⟨u, rfl⟩
      forget := id
      forget_rep := fun _ => rfl }
  exact ⟨{ stage := fun _ => S₀, liftAt := fun _ => L₀ }, fun _ => rfl⟩

/-- Nonvacuous boundary control: both stages exist because the input type is Empty.
The current lift contract permits no lift at all from Empty expressions to Unit,
regardless of the positive glyph-count increment, because `forget` is total.
This is a limitation of this transition contract, not a glyph-cost lower bound. -/
theorem empty_expr_no_lawful_lift_to_unit :
    let S0 : Stage.{0, 0} Empty :=
      { glyphCount := 0, Expr := Empty, rep := id }
    let S1 : Stage.{0, 0} Empty :=
      { glyphCount := 1, Expr := Unit, rep := Empty.elim }
    ¬ Nonempty (LawfulLift S0 S1) := by
  dsimp only
  rintro ⟨l⟩
  exact nomatch (l.forget ())

/-- Bridge Lemma A (`Ch03` obstruction from `HasCapacity id` at `glyphCount = n`):
Any stage `S` for `Fin (n + 1)` with `glyphCount = n` and `HasCapacity id S` exhibits a
concrete `Obstruction` on `need := id`, fails `Eliminable`, and fails `Resolves id S`. -/
theorem ch03_counting_obstruction_at_stage {n : Nat}
    (S : Stage.{0, 0} (Fin (n + 1))) (hCnt : S.glyphCount = n) (hCap : HasCapacity id S) :
    (∃ _ : Obstruction (ReportTask.mk S.rep (id : Fin (n + 1) → Fin (n + 1))), True) ∧
    ¬ Eliminable (ReportTask.mk S.rep (id : Fin (n + 1) → Fin (n + 1))) ∧
    ¬ Resolves (id : Fin (n + 1) → Fin (n + 1)) S := by
  rcases hCap with ⟨code, hInj⟩
  let f : Fin (n + 1) → Fin n := fun i =>
    let y := code (S.rep i)
    ⟨y.val, Nat.lt_of_lt_of_eq y.isLt hCnt⟩
  rcases fin_pigeonhole f with ⟨i, j, hNe, hEq⟩
  have hCodeEq : code (S.rep i) = code (S.rep j) := by
    have hVal : (f i).val = (f j).val := congrArg Fin.val hEq
    exact Fin.ext hVal
  have hRepEq : S.rep i = S.rep j := hInj hCodeEq
  have obs : Obstruction (ReportTask.mk S.rep (id : Fin (n + 1) → Fin (n + 1))) :=
    { x := i, y := j, sameRep := hRepEq, diffNeed := hNe }
  refine ⟨⟨obs, trivial⟩, not_eliminable_of_obstruction obs, ?_⟩
  intro hRes
  exact hNe (hRes i j hRepEq)

/-- Bridge Lemma B (`Ch03` `EvolutionStep.minimalLift 1`):
At counting stage `n + 1` distinguishing `n + 2` consecutive repertoires under capacity `HasCapacity id`,
resolving `need := id : Fin (n + 2) → Fin (n + 2)` forces a minimal lift of cost `k = 1`. -/
def ch03MinimalCountingStep (n : Nat)
    (repS : Fin (n + 2) → Fin (n + 1)) :
    let S : Stage.{0, 0} (Fin (n + 2)) := { glyphCount := n + 1, Expr := Fin (n + 1), rep := repS }
    let C : ExtensionClass (Fin (n + 2)) (Fin (n + 2)) S id := { Admissible := fun S' _ => HasCapacity id S' }
    EvolutionStep S id C :=
  let S : Stage.{0, 0} (Fin (n + 2)) := { glyphCount := n + 1, Expr := Fin (n + 1), rep := repS }
  let C : ExtensionClass (Fin (n + 2)) (Fin (n + 2)) S id := { Admissible := fun S' _ => HasCapacity id S' }
  let S' : Stage.{0, 0} (Fin (n + 2)) := { glyphCount := n + 2, Expr := Fin (n + 2), rep := id }
  let lift : LawfulLift S S' :=
    { addedGlyphs := 1
      countLaw := rfl
      glyphEmbed := Fin.castSucc
      glyphEmbed_inj := fun x y h => Fin.ext (by have hv : (Fin.castSucc x).val = (Fin.castSucc y).val := congrArg Fin.val h; exact hv)
      embed := Fin.castSucc
      retract := fun y => if h : y.val < n + 1 then some ⟨y.val, h⟩ else none
      retract_iff := fun e' e => by
        constructor
        · intro h
          split at h
          · injection h with heq
            subst heq
            exact Fin.ext rfl
          · cases h
        · intro h
          subst h
          split
          · rfl
          · rename_i hNotLt
            exact absurd e.isLt hNotLt
      zeroCost_surj := fun hz => absurd hz (Nat.succ_ne_zero 0)
      forget := repS
      forget_rep := fun _ => rfl }
  EvolutionStep.minimalLift 1 (Nat.zero_lt_succ 0) S' lift rfl ⟨id, fun _ _ h => h⟩ (fun _ _ h => h)
    (fun S₀ l₀ hAdm hRes => by
      cases hz : l₀.addedGlyphs with
      | zero =>
        have hCnt : S₀.glyphCount = n + 1 := by
          rw [l₀.countLaw, hz, Nat.add_zero]
        exact absurd hRes (ch03_counting_obstruction_at_stage S₀ hCnt hAdm).2.2
      | succ m => exact Nat.succ_le_succ (Nat.zero_le m))

theorem ch03_counting_forces_minimal_lift (n : Nat) (repS : Fin (n + 2) → Fin (n + 1)) :
    let S : Stage.{0, 0} (Fin (n + 2)) := { glyphCount := n + 1, Expr := Fin (n + 1), rep := repS }
    let C : ExtensionClass (Fin (n + 2)) (Fin (n + 2)) S id := { Admissible := fun S' _ => HasCapacity id S' }
    ∃ step : EvolutionStep S id C,
      match step with
      | .minimalLift k _ _ _ _ _ _ _ => k = 1
      | _ => False :=
  ⟨ch03MinimalCountingStep n repS, rfl⟩

end FirstAdmission

end ModFramework

section ModCounting

/-!
# ANA-001 S(n): generated tallies and consecutive repertoires

Adapted from the supplied SnArithmetic.lean; source provenance is in provenance.json.
The host is Lean 4.33.0 with Init. See ANA-001_Sn.md for assumptions and scope.
-/


namespace SnNat

/-! ## 2.1 Generated counting object (`Tally`) — zero `Nat` dependency -/

inductive Tally : Type where
  | empty  : Tally
  | extend : Tally → Tally
  deriving DecidableEq, Repr

def tZero  : Tally := .empty
def tOne   : Tally := .extend .empty
def tTwo   : Tally := .extend (.extend .empty)
def tThree : Tally := .extend (.extend (.extend .empty))

/-! ## 2.2 Intrinsic properties, initiality, addition, multiplication, cancellation, and order -/

theorem tally_sep (n : Tally) : Tally.extend n ≠ Tally.empty :=
  fun h => Tally.noConfusion h

theorem tally_inj {m n : Tally} (h : Tally.extend m = Tally.extend n) : m = n :=
  Tally.noConfusion h id

theorem tally_ind (P : Tally → Prop) (h0 : P .empty)
    (hs : ∀ n, P n → P (.extend n)) : ∀ n, P n
  | .empty => h0
  | .extend n => hs n (tally_ind P h0 hs n)

def tallyRec {X : Type} (x0 : X) (f : X → X) : Tally → X
  | .empty => x0
  | .extend n => f (tallyRec x0 f n)

theorem tallyRec_empty {X : Type} (x0 : X) (f : X → X) :
    tallyRec x0 f .empty = x0 := rfl

theorem tallyRec_extend {X : Type} (x0 : X) (f : X → X) (n : Tally) :
    tallyRec x0 f (.extend n) = f (tallyRec x0 f n) := rfl

theorem tally_initial {X : Type} (x0 : X) (f : X → X) :
    ∃ h : Tally → X,
      (h .empty = x0 ∧ ∀ n, h (.extend n) = f (h n)) ∧
      (∀ g : Tally → X, (g .empty = x0 ∧ ∀ n, g (.extend n) = f (g n)) → ∀ n, g n = h n) := by
  refine ⟨tallyRec x0 f, ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro g ⟨hg0, hgs⟩ n
  induction n with
  | empty => exact hg0
  | extend n ih => rw [hgs n, tallyRec_extend, ih]

theorem tally_ne_isApart : IsApart (fun x y : Tally => x ≠ y) where
  irrefl  := fun _ h => h rfl
  symm    := fun _ _ h => Ne.symm h
  cotrans := fun x y hxy z => by
    by_cases hxz : x = z
    · right; intro hzy; exact hxy (hxz.trans hzy)
    · left; exact hxz

def tAdd (a : Tally) : Tally → Tally
  | .empty    => a
  | .extend b => .extend (tAdd a b)

theorem tAdd_empty_right (a : Tally) : tAdd a .empty = a := rfl
theorem tAdd_extend_right (a b : Tally) : tAdd a (.extend b) = .extend (tAdd a b) := rfl

theorem tAdd_empty_left (a : Tally) : tAdd .empty a = a := by
  induction a with
  | empty => rfl
  | extend a ih => rw [tAdd_extend_right, ih]

theorem tAdd_extend_left (a b : Tally) : tAdd (.extend a) b = .extend (tAdd a b) := by
  induction b with
  | empty => rfl
  | extend b ih => rw [tAdd_extend_right, ih, tAdd_extend_right]

theorem tAdd_assoc (a b c : Tally) : tAdd (tAdd a b) c = tAdd a (tAdd b c) := by
  induction c with
  | empty => rfl
  | extend c ih => rw [tAdd_extend_right, tAdd_extend_right, tAdd_extend_right, ih]

theorem tAdd_comm (a b : Tally) : tAdd a b = tAdd b a := by
  induction b with
  | empty => exact (tAdd_empty_left a).symm
  | extend b ih => rw [tAdd_extend_right, tAdd_extend_left, ih]

theorem tAdd_cancel_right {a b c : Tally} (h : tAdd a c = tAdd b c) : a = b := by
  induction c with
  | empty => exact h
  | extend c ih => exact ih (tally_inj h)

theorem tAdd_cancel_left {a b c : Tally} (h : tAdd c a = tAdd c b) : a = b := by
  rw [tAdd_comm c a, tAdd_comm c b] at h
  exact tAdd_cancel_right h

theorem tAdd_eq_empty_iff (a b : Tally) :
    tAdd a b = .empty ↔ a = .empty ∧ b = .empty := by
  constructor
  · intro h
    cases b with
    | empty => exact ⟨h, rfl⟩
    | extend b => exact False.elim (tally_sep (tAdd a b) h)
  · intro ⟨ha, hb⟩
    rw [ha, hb]
    rfl

/-- Intrinsic multiplication on `Tally` (derived from `tAdd`, zero `Nat`). -/
def tMul (a : Tally) : Tally → Tally
  | .empty    => .empty
  | .extend b => tAdd (tMul a b) a

theorem tMul_empty_right (a : Tally) : tMul a .empty = .empty := rfl
theorem tMul_extend_right (a b : Tally) : tMul a (.extend b) = tAdd (tMul a b) a := rfl

theorem tMul_empty_left (b : Tally) : tMul .empty b = .empty := by
  induction b with
  | empty => rfl
  | extend b ih => rw [tMul_extend_right, ih]; rfl

theorem tMul_extend_left (a b : Tally) :
    tMul (.extend a) b = tAdd (tMul a b) b := by
  induction b with
  | empty => rfl
  | extend b ih =>
      rw [tMul_extend_right, ih, tMul_extend_right]
      rw [tAdd_extend_right, tAdd_extend_right]
      apply congrArg Tally.extend
      rw [tAdd_assoc, tAdd_comm b a, ← tAdd_assoc]

theorem tMul_comm (a b : Tally) : tMul a b = tMul b a := by
  induction b with
  | empty => exact (tMul_empty_left a).symm
  | extend b ih => rw [tMul_extend_right, tMul_extend_left, ih]

theorem tMul_one_right (a : Tally) : tMul a tOne = a := tAdd_empty_left a
theorem tMul_one_left (a : Tally) : tMul tOne a = a := (tMul_comm tOne a).trans (tMul_one_right a)

theorem tMul_distrib_left (a b c : Tally) :
    tMul a (tAdd b c) = tAdd (tMul a b) (tMul a c) := by
  induction c with
  | empty => rfl
  | extend c ih => rw [tAdd_extend_right, tMul_extend_right, ih, tMul_extend_right, tAdd_assoc]

theorem tMul_distrib_right (a b c : Tally) :
    tMul (tAdd a b) c = tAdd (tMul a c) (tMul b c) := by
  rw [tMul_comm (tAdd a b) c, tMul_distrib_left, tMul_comm c a, tMul_comm c b]

theorem tMul_assoc (a b c : Tally) :
    tMul (tMul a b) c = tMul a (tMul b c) := by
  induction c with
  | empty => rfl
  | extend c ih => rw [tMul_extend_right, ih, tMul_extend_right, tMul_distrib_left]

theorem tMul_eq_empty_iff (a b : Tally) :
    tMul a b = .empty ↔ a = .empty ∨ b = .empty := by
  constructor
  · intro h
    cases a with
    | empty => exact Or.inl rfl
    | extend a' =>
      cases b with
      | empty => exact Or.inr rfl
      | extend b' =>
        rw [tMul_extend_right, tAdd_extend_right] at h
        exact False.elim (tally_sep _ h)
  · intro h
    cases h with
    | inl ha => rw [ha]; exact tMul_empty_left b
    | inr hb => rw [hb]; rfl

inductive TallyLt : Tally → Tally → Prop where
  | zero_lt (n : Tally) : TallyLt .empty (.extend n)
  | extend_lt {m n : Tally} : TallyLt m n → TallyLt (.extend m) (.extend n)

theorem tallyLt_irrefl : ∀ n : Tally, ¬ TallyLt n n
  | .empty, h => nomatch h
  | .extend n, .extend_lt h => tallyLt_irrefl n h

theorem tallyLt_not_lt_empty (x : Tally) : ¬ TallyLt x .empty := by
  intro h; cases h

theorem tallyLt_trans : ∀ {a b c : Tally}, TallyLt a b → TallyLt b c → TallyLt a c
  | _, _, _, .zero_lt _, .extend_lt _ => .zero_lt _
  | _, _, _, .extend_lt hab, .extend_lt hbc => .extend_lt (tallyLt_trans hab hbc)

theorem tallyLt_extend_self : ∀ n : Tally, TallyLt n (.extend n)
  | .empty => .zero_lt .empty
  | .extend n => .extend_lt (tallyLt_extend_self n)

theorem tallyLt_of_add_right (a x : Tally) : ¬ TallyLt (tAdd a x) a := by
  induction a with
  | empty => exact tallyLt_not_lt_empty (tAdd .empty x)
  | extend a ih =>
      intro h
      rw [tAdd_extend_left] at h
      cases h with
      | extend_lt h' => exact ih h'

theorem tallyLt_of_lt_extend {k n : Tally} (h : TallyLt k (.extend n)) :
    k = n ∨ TallyLt k n := by
  induction k generalizing n with
  | empty =>
      cases n with
      | empty => exact Or.inl rfl
      | extend m => exact Or.inr (.zero_lt m)
  | extend k ih =>
      cases n with
      | empty =>
          cases h with
          | extend_lt h0 => exact nomatch h0
      | extend m =>
          cases h with
          | extend_lt hkm =>
              cases ih hkm with
              | inl heq => exact Or.inl (congrArg Tally.extend heq)
              | inr hlt => exact Or.inr (.extend_lt hlt)

theorem tallyLt_extend_iff {k n : Tally} :
    TallyLt k (.extend n) ↔ k = n ∨ TallyLt k n := by
  constructor
  · exact tallyLt_of_lt_extend
  · intro h
    cases h with
    | inl heq => rw [heq]; exact tallyLt_extend_self n
    | inr hlt => exact tallyLt_trans hlt (tallyLt_extend_self n)

/-! ## 2.3 Finite Repertoires & The Self-Counting Bridge (zero `Nat`, zero `List.length`) -/

inductive RepList (R : Type) : Type where
  | nil  : RepList R
  | cons : R → RepList R → RepList R

def MemList {R : Type} (x : R) : RepList R → Prop
  | .nil => False
  | .cons r xs => x = r ∨ MemList x xs

inductive Distinct {R : Type} : RepList R → Prop where
  | nil : Distinct .nil
  | cons {r : R} {xs : RepList R} : ¬ MemList r xs → Distinct xs → Distinct (.cons r xs)

structure Repertoire (R : Type) where
  entries  : RepList R
  distinct : Distinct entries

def Mem {R : Type} (x : R) (rep : Repertoire R) : Prop :=
  MemList x rep.entries

def repNil {R : Type} : Repertoire R :=
  ⟨.nil, .nil⟩

def repAdmit {R : Type} (r : R) (rep : Repertoire R) (hfresh : ¬ Mem r rep) : Repertoire R :=
  ⟨.cons r rep.entries, .cons hfresh rep.distinct⟩

def repListCount {R C : Type} (z : C) (s : C → C) : RepList R → C
  | .nil => z
  | .cons _ xs => s (repListCount z s xs)

def repCount {R C : Type} (z : C) (s : C → C) (rep : Repertoire R) : C :=
  repListCount z s rep.entries

theorem repCount_swap {R C : Type} (z : C) (s : C → C)
    (a b : R) (rep : Repertoire R)
    (hb : ¬ Mem b rep) (ha : ¬ Mem a (repAdmit b rep hb))
    (ha' : ¬ Mem a rep) (hb' : ¬ Mem b (repAdmit a rep ha')) :
    repCount z s (repAdmit a (repAdmit b rep hb) ha) =
    repCount z s (repAdmit b (repAdmit a rep ha') hb') := rfl

def repListRemove {R : Type} [DecidableEq R] (target : R) : RepList R → RepList R
  | .nil => .nil
  | .cons r xs => if r = target then xs else .cons r (repListRemove target xs)

theorem memList_remove_iff {R : Type} [DecidableEq R] (target x : R) :
    ∀ (xs : RepList R), Distinct xs →
      (MemList x (repListRemove target xs) ↔ x ≠ target ∧ MemList x xs)
  | .nil, .nil => ⟨fun h => False.elim h, fun ⟨_, h⟩ => False.elim h⟩
  | .cons r xs, .cons hfresh hdist => by
      dsimp only [repListRemove]
      split
      · rename_i hrt
        subst hrt
        constructor
        · intro hmx
          refine ⟨?_, Or.inr hmx⟩
          intro hxr; subst hxr; exact hfresh hmx
        · intro ⟨hne, hmem⟩
          cases hmem with
          | inl hxr => exact False.elim (hne hxr)
          | inr hmx => exact hmx
      · rename_i hrt
        have ih := memList_remove_iff target x xs hdist
        constructor
        · intro hmem
          cases hmem with
          | inl hxr => subst hxr; exact ⟨hrt, Or.inl rfl⟩
          | inr hmr => have ⟨hne, hmx⟩ := ih.mp hmr; exact ⟨hne, Or.inr hmx⟩
        · intro ⟨hne, hmem⟩
          cases hmem with
          | inl hxr => exact Or.inl hxr
          | inr hmx => exact Or.inr (ih.mpr ⟨hne, hmx⟩)

theorem distinct_remove {R : Type} [DecidableEq R] (target : R) :
    ∀ {xs : RepList R}, Distinct xs → Distinct (repListRemove target xs)
  | .nil, .nil => .nil
  | .cons r xs, .cons hfresh hdist => by
      dsimp only [repListRemove]
      split
      · exact hdist
      · refine .cons ?_ (distinct_remove target hdist)
        intro hmr
        exact hfresh ((memList_remove_iff target r xs hdist).mp hmr).2

theorem repListCount_remove {R C : Type} [DecidableEq R] (z : C) (s : C → C) (target : R) :
    ∀ (xs : RepList R), MemList target xs →
      repListCount z s xs = s (repListCount z s (repListRemove target xs))
  | .nil, h => False.elim h
  | .cons r xs, hmem => by
      dsimp only [repListRemove]
      split
      · rfl
      · rename_i hne
        cases hmem with
        | inl htr => exact False.elim (hne htr.symm)
        | inr hmx =>
            dsimp only [repListCount]
            rw [repListCount_remove z s target xs hmx]

theorem repListCount_ext {R C : Type} [DecidableEq R] (z : C) (s : C → C) :
    ∀ (xs ys : RepList R), Distinct xs → Distinct ys →
      (∀ x, MemList x xs ↔ MemList x ys) →
      repListCount z s xs = repListCount z s ys
  | .nil, .nil, _, _, _ => rfl
  | .nil, .cons y _, _, _, heq => False.elim ((heq y).mpr (Or.inl rfl))
  | .cons x xs, ys, .cons hfresh hdx, hdy, heq => by
      have hxys : MemList x ys := (heq x).mp (Or.inl rfl)
      have hsub : ∀ u, MemList u xs ↔ MemList u (repListRemove x ys) := by
        intro u
        rw [memList_remove_iff x u ys hdy]
        constructor
        · intro huxs
          refine ⟨?_, (heq u).mp (Or.inr huxs)⟩
          intro hux; subst hux; exact hfresh huxs
        · intro ⟨hne, huys⟩
          cases (heq u).mpr huys with
          | inl hux => exact False.elim (hne hux)
          | inr huxs => exact huxs
      rw [repListCount_remove z s x ys hxys]
      dsimp only [repListCount]
      exact congrArg s (repListCount_ext z s xs (repListRemove x ys) hdx (distinct_remove x hdy) hsub)

theorem repCount_ext {R C : Type} [DecidableEq R] (z : C) (s : C → C)
    (r₁ r₂ : Repertoire R) (heq : ∀ x, Mem x r₁ ↔ Mem x r₂) :
    repCount z s r₁ = repCount z s r₂ :=
  repListCount_ext z s r₁.entries r₂.entries r₁.distinct r₂.distinct heq

def rep013 : Repertoire Tally :=
  repAdmit tZero
    (repAdmit tOne
      (repAdmit tThree repNil (fun h => h))
      (by intro h; cases h with
        | inl heq => exact absurd heq (by decide)
        | inr h => exact h))
    (by intro h; cases h with
      | inl heq => exact absurd heq (by decide)
      | inr h =>
          cases h with
          | inl heq => exact absurd heq (by decide)
          | inr h => exact h)

theorem cm_repertoire_013_contains_own_count :
    repCount .empty .extend rep013 = tThree ∧ Mem (repCount .empty .extend rep013) rep013 :=
  ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩

def towerAux : (n : Tally) → { rep : Repertoire Tally // ∀ k, Mem k rep ↔ TallyLt k n }
  | .empty =>
      ⟨repNil, fun k => ⟨fun h => False.elim h, fun h => nomatch h⟩⟩
  | .extend n =>
      let ⟨prev, hprev⟩ := towerAux n
      have hfresh : ¬ Mem n prev := fun h => tallyLt_irrefl n ((hprev n).mp h)
      ⟨repAdmit n prev hfresh, fun k => by
        rw [tallyLt_extend_iff]
        constructor
        · intro hm
          cases hm with
          | inl heq => exact Or.inl heq
          | inr hmp => exact Or.inr ((hprev k).mp hmp)
        · intro h
          cases h with
          | inl heq => exact Or.inl heq
          | inr hlt => exact Or.inr ((hprev k).mpr hlt)⟩

def tower (n : Tally) : Repertoire Tally := (towerAux n).1

theorem tower_mem_iff (n k : Tally) : Mem k (tower n) ↔ TallyLt k n :=
  (towerAux n).2 k

theorem repCount_tower (n : Tally) :
    repCount .empty .extend (tower n) = n := by
  induction n with
  | empty => rfl
  | extend n ih =>
      show Tally.extend (repCount .empty .extend (tower n)) = Tally.extend n
      rw [ih]

theorem not_mem_tower (n : Tally) : ¬ Mem n (tower n) :=
  fun h => tallyLt_irrefl n ((tower_mem_iff n n).mp h)

theorem zero_distinct_from_occurrence_of_zero :
    repCount .empty .extend (tower tZero) = tZero ∧
    repCount .empty .extend (tower tOne) = tOne ∧
    Mem tZero (tower tOne) ∧
    tZero ≠ tOne :=
  ⟨rfl, rfl, Or.inl rfl, fun h => Tally.noConfusion h⟩

theorem admit_answers_preceding (n : Tally) :
    Mem n (tower (.extend n)) ∧
    ∀ k, Mem k (tower n) → Mem k (tower (.extend n)) :=
  ⟨Or.inl rfl, fun _ hk => Or.inr hk⟩

theorem renewed_demand (n : Tally) :
    repCount Tally.empty Tally.extend (tower (.extend n)) = Tally.extend n ∧
    ¬ Mem (.extend n) (tower (.extend n)) :=
  ⟨repCount_tower (.extend n), not_mem_tower (.extend n)⟩

/-! ## 2.4 Minimum-demand analysis and countermodels (`B_Nat = {D_sep, D_inj, D_gen}`) -/

structure PointedEndo where
  C : Type
  z : C
  s : C → C

def D_sep (M : PointedEndo) : Prop := ∀ x : M.C, M.s x ≠ M.z
def D_inj (M : PointedEndo) : Prop := ∀ x y : M.C, M.s x = M.s y → x = y
def D_gen (M : PointedEndo) : Prop :=
  ∀ P : M.C → Prop, P M.z → (∀ x, P x → P (M.s x)) → ∀ x, P x

theorem bNat_sufficient (M : PointedEndo)
    (hSep : D_sep M) (hInj : D_inj M) (hGen : D_gen M) :
    let φ : Tally → M.C := tallyRec M.z M.s
    (φ .empty = M.z ∧ ∀ n, φ (.extend n) = M.s (φ n)) ∧
    (∀ m n, φ m = φ n → m = n) ∧
    (∀ y : M.C, ∃ n : Tally, φ n = y) := by
  dsimp only
  refine ⟨⟨rfl, fun _ => rfl⟩, ?_, ?_⟩
  · intro m
    induction m with
    | empty =>
        intro n h
        cases n with
        | empty => rfl
        | extend n => exact False.elim (hSep (tallyRec M.z M.s n) h.symm)
    | extend m ih =>
        intro n h
        cases n with
        | empty => exact False.elim (hSep (tallyRec M.z M.s m) h)
        | extend n => exact congrArg Tally.extend (ih n (hInj _ _ h))
  · exact hGen (fun y => ∃ n : Tally, tallyRec M.z M.s n = y)
      ⟨.empty, rfl⟩
      (fun x ⟨n, hn⟩ => ⟨.extend n, by rw [tallyRec_extend, hn]⟩)

def cmCycle : PointedEndo := ⟨Bool, false, Bool.not⟩

theorem cm_drop_sep_cycle :
    ¬ D_sep cmCycle ∧ D_inj cmCycle ∧ D_gen cmCycle := by
  refine ⟨fun h => h true rfl, ?_, ?_⟩
  · intro x y h
    cases x <;> cases y <;> first | rfl | exact Bool.noConfusion h
  · intro P h0 hs x
    cases x with
    | false => exact h0
    | true => exact hs false h0

def cmFixedPoint : PointedEndo := ⟨Bool, false, fun _ => true⟩

theorem cm_drop_inj_fixedpoint :
    D_sep cmFixedPoint ∧ ¬ D_inj cmFixedPoint ∧ D_gen cmFixedPoint := by
  refine ⟨fun _ h => Bool.noConfusion h, fun h => Bool.noConfusion (h false true rfl), ?_⟩
  intro P h0 hs x
  cases x with
  | false => exact h0
  | true => exact hs false h0

def cmExtraCopy : PointedEndo :=
  ⟨Bool × Tally, (false, .empty), fun p => (p.1, .extend p.2)⟩

theorem cm_drop_gen_extra_copy :
    D_sep cmExtraCopy ∧ D_inj cmExtraCopy ∧ ¬ D_gen cmExtraCopy := by
  refine ⟨?_, ?_, ?_⟩
  · intro p h
    exact Tally.noConfusion (congrArg Prod.snd h)
  · intro p q h
    dsimp only [cmExtraCopy] at h
    have ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (tally_inj h2)
  · intro hGen
    have hfalse : ∀ p : Bool × Tally, p.1 = false :=
      hGen (fun p => p.1 = false) rfl (fun _ hx => hx)
    exact Bool.noConfusion (hfalse (true, .empty))

def partialStepFin3 : Fin 3 → Option (Fin 3)
  | ⟨0, _⟩ => some ⟨1, by decide⟩
  | ⟨1, _⟩ => some ⟨2, by decide⟩
  | ⟨2, _⟩ => none

theorem cm_missing_extension : partialStepFin3 ⟨2, by decide⟩ = none := rfl

def repTwoTokens : Repertoire Bool :=
  repAdmit false (repAdmit true repNil (fun h => h)) (fun h => by
    cases h with
    | inl hft => exact Bool.noConfusion hft
    | inr hf => exact hf)

def reboundMeaning : Bool → Tally
  | false => tTwo
  | true  => tOne

theorem cm_rebinding_meaning :
    repCount .empty .extend repTwoTokens = tTwo ∧
    ∃ tok : Bool, Mem tok repTwoTokens ∧ reboundMeaning tok = tTwo :=
  ⟨rfl, false, Or.inl rfl, rfl⟩

def collapsedRep : Repertoire Tally :=
  repAdmit tZero repNil (fun h => h)

theorem cm_erasing_distinctions :
    repCount .empty .extend (tower tTwo) = tTwo ∧
    repCount .empty .extend collapsedRep = tOne := ⟨rfl, rfl⟩

theorem cm_frozen_snapshot :
    repCount .empty .extend (tower tOne) = tOne ∧
    Mem (repCount .empty .extend (tower tOne)) (tower tTwo) :=
  ⟨rfl, Or.inl rfl⟩

theorem cm_idempotent_addition :
    (∀ a : Bool, (false || a) = a) ∧
    (∀ a b : Bool, (a || b) = (b || a)) ∧
    (∀ a b c : Bool, ((a || b) || c) = (a || (b || c))) ∧
    ((true || false) = (true || true) ∧ false ≠ true) := by
  refine ⟨?_, ?_, ?_, ⟨rfl, by decide⟩⟩
  · intro a; cases a <;> rfl
  · intro a b; cases a <;> cases b <;> rfl
  · intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-! ## 2.5 S(n) Presentation Budgets & `Ch03` Bridge (External Accounting in `Nat`/`Fin`) -/

theorem pigeonhole_fin (n : Nat) : ¬ ∃ f : Fin (n + 1) → Fin n, ∀ x y, f x = f y → x = y := by
  rintro ⟨f, hinj⟩
  rcases FirstAdmission.fin_pigeonhole f with ⟨i, j, hne, heq⟩
  exact hne (hinj i j heq)

theorem pigeonhole_lt {n m : Nat} (h : m < n) :
    ¬ ∃ f : Fin n → Fin m, ∀ x y, f x = f y → x = y := by
  intro ⟨f, hinj⟩
  apply pigeonhole_fin m
  refine ⟨fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩, ?_⟩
  intro x y hxy
  have hEq := hinj ⟨x.val, Nat.lt_of_lt_of_le x.isLt h⟩ ⟨y.val, Nat.lt_of_lt_of_le y.isLt h⟩ hxy
  exact Fin.ext (Fin.mk.inj hEq)

def natToTally : Nat → Tally
  | 0     => .empty
  | n + 1 => .extend (natToTally n)

theorem natToTally_inj : ∀ a b : Nat, natToTally a = natToTally b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Tally.noConfusion h)
  | _ + 1, 0, h => False.elim (Tally.noConfusion h)
  | a + 1, b + 1, h => congrArg Nat.succ (natToTally_inj a b (tally_inj h))

/-- Three related facts: consecutive self-counts are distinct; the supplied stage `S` is obstructed;
and a separate canonical finite stage built from `repS` has an exact cost-one extension.
No equation here identifies `S.rep` with `repS`. This theorem does not itself repair arbitrary `S`. -/
theorem ch03_bridge_tower_exact_obstruction (n : Nat)
    (S : FirstAdmission.Stage.{0, 0} (Fin (n + 2)))
    (hCnt : S.glyphCount = n + 1) (hCap : FirstAdmission.HasCapacity id S)
    (repS : Fin (n + 2) → Fin (n + 1)) :
    (∀ i j : Fin (n + 2),
      repCount Tally.empty Tally.extend (tower (natToTally i.val)) =
      repCount Tally.empty Tally.extend (tower (natToTally j.val)) → i = j) ∧
    (∃ _ : FirstAdmission.Obstruction (FirstAdmission.ReportTask.mk S.rep (id : Fin (n + 2) → Fin (n + 2))), True) ∧
    Nonempty (FirstAdmission.EvolutionStep
      { glyphCount := n + 1, Expr := Fin (n + 1), rep := repS }
      (id : Fin (n + 2) → Fin (n + 2))
      { Admissible := fun S' _ => FirstAdmission.HasCapacity id S' }) := by
  refine ⟨?_, (FirstAdmission.ch03_counting_obstruction_at_stage S hCnt hCap).1,
          ⟨FirstAdmission.ch03MinimalCountingStep n repS⟩⟩
  intro i j hEq
  rw [repCount_tower, repCount_tower] at hEq
  exact Fin.ext (natToTally_inj i.val j.val hEq)

theorem sep_and_inj_force_no_fin (n : Nat) (M : PointedEndo)
    (hC : M.C = Fin n) (hSep : D_sep M) (hInj : D_inj M) : False := by
  cases M with
  | mk C z s =>
      dsimp only at hC hSep hInj
      subst hC
      have hInjTally : ∀ a b : Tally, tallyRec z s a = tallyRec z s b → a = b := by
        intro a
        induction a with
        | empty =>
            intro b h
            cases b with
            | empty => rfl
            | extend b => exact False.elim (hSep (tallyRec z s b) h.symm)
        | extend a ih =>
            intro b h
            cases b with
            | empty => exact False.elim (hSep (tallyRec z s a) h)
            | extend b => exact congrArg Tally.extend (ih b (hInj _ _ h))
      apply pigeonhole_fin n
      refine ⟨fun i => tallyRec z s (natToTally i.val), ?_⟩
      intro x y hxy
      exact Fin.ext (natToTally_inj x.val y.val (hInjTally _ _ hxy))

theorem g1_exact_threshold (n : Nat) :
    (∃ enc : Fin n → Fin n, ∀ x y, enc x = enc y → x = y) ∧
    (∀ m : Nat, m < n → ¬ ∃ enc : Fin n → Fin m, ∀ x y, enc x = enc y → x = y) :=
  ⟨⟨id, fun _ _ h => h⟩, fun _ hm => pigeonhole_lt hm⟩

inductive UnaryGlyph where
  | mark  : UnaryGlyph
  | delim : UnaryGlyph
  deriving DecidableEq, Repr

def encodeUnary : Tally → List UnaryGlyph
  | .empty    => [.delim]
  | .extend n => .mark :: encodeUnary n

theorem encodeUnary_inj : ∀ m n : Tally, encodeUnary m = encodeUnary n → m = n
  | .empty, .empty, _ => rfl
  | .empty, .extend _, h => by cases h
  | .extend _, .empty, h => by cases h
  | .extend m, .extend n, h =>
      congrArg Tally.extend (encodeUnary_inj m n (List.cons.inj h).2)

theorem encodeUnary_prefix_free :
    ∀ m n : Tally, ∀ rest₁ rest₂ : List UnaryGlyph,
      encodeUnary m ++ rest₁ = encodeUnary n ++ rest₂ → m = n ∧ rest₁ = rest₂
  | .empty, .empty, r₁, r₂, h => by
      simp only [encodeUnary, List.cons_append, List.nil_append] at h
      exact ⟨rfl, (List.cons.inj h).2⟩
  | .empty, .extend _, _, _, h => by
      simp only [encodeUnary, List.cons_append, List.nil_append] at h; cases h
  | .extend _, .empty, _, _, h => by
      simp only [encodeUnary, List.cons_append, List.nil_append] at h; cases h
  | .extend m, .extend n, r₁, r₂, h => by
      simp only [encodeUnary, List.cons_append] at h
      have ⟨hmn, hr⟩ := encodeUnary_prefix_free m n r₁ r₂ (List.cons.inj h).2
      exact ⟨congrArg Tally.extend hmn, hr⟩

def bitsToFin : (L : Nat) → (Fin L → Bool) → Fin (2 ^ L)
  | 0, _ => ⟨0, by decide⟩
  | L + 1, f =>
      let tail := bitsToFin L (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      let bit : Nat := if f ⟨0, Nat.zero_lt_succ L⟩ then 1 else 0
      ⟨bit + 2 * tail.val, by
        have ht := tail.isLt
        have hpow : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
        have hbit : bit ≤ 1 := by dsimp only [bit]; split <;> decide
        omega⟩

theorem bitsToFin_inj : ∀ (L : Nat) (f g : Fin L → Bool),
    bitsToFin L f = bitsToFin L g → f = g
  | 0, _, _, _ => by
      funext i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | L + 1, f, g, h => by
      have hval := congrArg Fin.val h
      dsimp only [bitsToFin] at hval
      let z : Fin (L + 1) := ⟨0, Nat.zero_lt_succ L⟩
      have h0 : f z = g z := by
        cases hf0 : f z <;> cases hg0 : g z
        · rfl
        · rw [hf0, hg0] at hval; simp at hval; omega
        · rw [hf0, hg0] at hval; simp at hval; omega
        · rfl
      have htailVal :
          (bitsToFin L (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val =
          (bitsToFin L (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val := by
        have h0' : f ⟨0, Nat.zero_lt_succ L⟩ = g ⟨0, Nat.zero_lt_succ L⟩ := h0
        rw [h0'] at hval
        omega
      have htail := bitsToFin_inj L _ _ (Fin.ext htailVal)
      funext i
      cases hi : i.val with
      | zero =>
          have hi0 : i = z := Fin.ext hi
          rw [hi0]; exact h0
      | succ k =>
          have hklt : k < L := by have := i.isLt; omega
          have hi' : i = ⟨k + 1, Nat.succ_lt_succ hklt⟩ := Fin.ext hi
          rw [hi']; exact congrFun htail ⟨k, hklt⟩

theorem g3_binary_width_lower_bound (L n : Nat) (h : 2 ^ L < n) :
    ¬ ∃ enc : Fin n → (Fin L → Bool), ∀ x y, enc x = enc y → x = y := by
  intro ⟨enc, hinj⟩
  apply pigeonhole_lt h
  refine ⟨fun x => bitsToFin L (enc x), ?_⟩
  intro x y hxy
  exact hinj x y (bitsToFin_inj L _ _ hxy)

/-! ## 2.6 Post-construction comparison with conventional `Nat` -/

def tallyToNat : Tally → Nat
  | .empty    => 0
  | .extend n => Nat.succ (tallyToNat n)

theorem tallyToNat_natToTally (n : Nat) : tallyToNat (natToTally n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem natToTally_tallyToNat (t : Tally) : natToTally (tallyToNat t) = t := by
  induction t with
  | empty => rfl
  | extend t ih => exact congrArg Tally.extend ih

theorem tallyToNat_add (a b : Tally) :
    tallyToNat (tAdd a b) = tallyToNat a + tallyToNat b := by
  induction b with
  | empty => rfl
  | extend b ih => simp only [tAdd, tallyToNat, Nat.add_succ]; exact congrArg Nat.succ ih

theorem tallyToNat_mul (a b : Tally) :
    tallyToNat (tMul a b) = tallyToNat a * tallyToNat b := by
  induction b with
  | empty => rfl
  | extend b ih =>
      simp only [tMul, tallyToNat_add, tallyToNat, ih, Nat.mul_succ]

theorem tally_iso_nat :
    (∀ n : Nat, tallyToNat (natToTally n) = n) ∧
    (∀ t : Tally, natToTally (tallyToNat t) = t) ∧
    (tallyToNat .empty = 0) ∧
    (∀ t : Tally, tallyToNat (.extend t) = Nat.succ (tallyToNat t)) ∧
    (∀ a b : Tally, tallyToNat (tAdd a b) = tallyToNat a + tallyToNat b) ∧
    (∀ a b : Tally, tallyToNat (tMul a b) = tallyToNat a * tallyToNat b) :=
  ⟨tallyToNat_natToTally, natToTally_tallyToNat, rfl, fun _ => rfl, tallyToNat_add, tallyToNat_mul⟩

end SnNat

end ModCounting

section ModIntegers

/-!
# ANA-001 S(n): balance completion and integer presentations

Adapted from the supplied SnArithmetic.lean; source provenance is in provenance.json.
The host is Lean 4.33.0 with Init. See ANA-001_Sn.md for assumptions and scope.
-/


namespace SnInt

open SnNat

/-! ## 3.1 Concrete balance obstruction in positive counting (`Tally`) -/

theorem tally_no_neg_one : ¬ ∃ x : Tally, tAdd tOne x = tZero := by
  intro ⟨x, hx⟩
  rw [tOne, tAdd_extend_left] at hx
  exact tally_sep _ hx

theorem tally_balance_obstructed (a b : Tally) (h : TallyLt b a) :
    ¬ ∃ x : Tally, tAdd a x = b := by
  intro ⟨x, hx⟩
  rw [← hx] at h
  exact tallyLt_of_add_right a x h

/-! ## 3.2 Balance completion (`BalInt := Quotient balSetoid`) + Ring Multiplication -/

abbrev BalPair : Type := Tally × Tally

def balEquiv (p q : BalPair) : Prop :=
  tAdd p.1 q.2 = tAdd q.1 p.2

theorem balEquiv_refl (p : BalPair) : balEquiv p p := rfl
theorem balEquiv_symm {p q : BalPair} (h : balEquiv p q) : balEquiv q p := h.symm

private theorem tAdd_swap_mid (a b c d : Tally) :
    tAdd (tAdd a b) (tAdd c d) = tAdd (tAdd a d) (tAdd c b) := by
  calc
    tAdd (tAdd a b) (tAdd c d)
        = tAdd a (tAdd b (tAdd c d)) := tAdd_assoc a b (tAdd c d)
    _   = tAdd a (tAdd b (tAdd d c)) := by rw [tAdd_comm c d]
    _   = tAdd a (tAdd (tAdd b d) c) := by rw [← tAdd_assoc b d c]
    _   = tAdd a (tAdd (tAdd d b) c) := by rw [tAdd_comm b d]
    _   = tAdd a (tAdd d (tAdd b c)) := by rw [tAdd_assoc d b c]
    _   = tAdd a (tAdd d (tAdd c b)) := by rw [tAdd_comm b c]
    _   = tAdd (tAdd a d) (tAdd c b) := (tAdd_assoc a d (tAdd c b)).symm

private theorem tAdd_swap_inner (a b c d : Tally) :
    tAdd (tAdd a b) (tAdd c d) = tAdd (tAdd a c) (tAdd b d) := by
  calc
    tAdd (tAdd a b) (tAdd c d)
        = tAdd a (tAdd (tAdd b c) d) := by rw [tAdd_assoc a b (tAdd c d), ← tAdd_assoc b c d]
    _   = tAdd a (tAdd (tAdd c b) d) := by rw [tAdd_comm b c]
    _   = tAdd (tAdd a c) (tAdd b d) := by rw [tAdd_assoc c b d, ← tAdd_assoc a c (tAdd b d)]

theorem balEquiv_trans {p q r : BalPair} (hpq : balEquiv p q) (hqr : balEquiv q r) :
    balEquiv p r := by
  dsimp only [balEquiv] at hpq hqr ⊢
  have hsum : tAdd (tAdd p.1 r.2) (tAdd q.1 q.2) = tAdd (tAdd r.1 p.2) (tAdd q.1 q.2) := by
    calc
      tAdd (tAdd p.1 r.2) (tAdd q.1 q.2)
          = tAdd (tAdd p.1 q.2) (tAdd q.1 r.2) := tAdd_swap_mid p.1 r.2 q.1 q.2
      _   = tAdd (tAdd q.1 p.2) (tAdd r.1 q.2) := by rw [hpq, hqr]
      _   = tAdd (tAdd r.1 q.2) (tAdd q.1 p.2) := tAdd_comm _ _
      _   = tAdd (tAdd r.1 p.2) (tAdd q.1 q.2) := tAdd_swap_mid r.1 q.2 q.1 p.2
  exact tAdd_cancel_right hsum

def boolBalRel (p q : Bool × Bool) : Prop :=
  (p.1 || q.2) = (q.1 || p.2)

theorem cm_noncancellative_trans_fails :
    boolBalRel (false, false) (true, true) ∧
    boolBalRel (true, true) (true, false) ∧
    ¬ boolBalRel (false, false) (true, false) := by
  refine ⟨rfl, rfl, fun h => Bool.noConfusion h⟩

theorem balEquiv_shift (a b k : Tally) :
    balEquiv (tAdd a k, tAdd b k) (a, b) := by
  dsimp only [balEquiv]
  rw [tAdd_assoc a k b, tAdd_comm k b, ← tAdd_assoc a b k]

def balSetoid : Setoid BalPair where
  r := balEquiv
  iseqv := ⟨balEquiv_refl, balEquiv_symm, balEquiv_trans⟩

abbrev BalInt : Type := Quotient balSetoid

def bMk (a b : Tally) : BalInt := Quotient.mk balSetoid (a, b)

theorem bMk_sound {a b c d : Tally} (h : tAdd a d = tAdd c b) :
    bMk a b = bMk c d :=
  Quotient.sound h

theorem balRecord_distinct_same_balance :
    ((tOne, tOne) : BalPair) ≠ (tZero, tZero) ∧
    bMk tOne tOne = bMk tZero tZero :=
  ⟨by decide, bMk_sound rfl⟩

def bZero   : BalInt := bMk .empty .empty
def bOne    : BalInt := bMk tOne .empty
def bTwo    : BalInt := bMk tTwo .empty
def bNegOne : BalInt := bMk .empty tOne

theorem balAdd_respects {p₁ p₂ q₁ q₂ : BalPair}
    (hp : balEquiv p₁ p₂) (hq : balEquiv q₁ q₂) :
    balEquiv (tAdd p₁.1 q₁.1, tAdd p₁.2 q₁.2) (tAdd p₂.1 q₂.1, tAdd p₂.2 q₂.2) := by
  dsimp only [balEquiv] at hp hq ⊢
  calc
    tAdd (tAdd p₁.1 q₁.1) (tAdd p₂.2 q₂.2)
        = tAdd (tAdd p₁.1 p₂.2) (tAdd q₁.1 q₂.2) := tAdd_swap_inner p₁.1 q₁.1 p₂.2 q₂.2
    _   = tAdd (tAdd p₂.1 p₁.2) (tAdd q₂.1 q₁.2) := by rw [hp, hq]
    _   = tAdd (tAdd p₂.1 q₂.1) (tAdd p₁.2 q₁.2) := tAdd_swap_inner p₂.1 p₁.2 q₂.1 q₁.2

def bAdd : BalInt → BalInt → BalInt :=
  Quotient.lift₂
    (fun p q => bMk (tAdd p.1 q.1) (tAdd p.2 q.2))
    (fun _ _ _ _ hp hq => Quotient.sound (balAdd_respects hp hq))

theorem balNeg_respects {p q : BalPair} (h : balEquiv p q) :
    balEquiv (p.2, p.1) (q.2, q.1) := by
  dsimp only [balEquiv] at h ⊢
  rw [tAdd_comm p.2 q.1, tAdd_comm q.2 p.1]
  exact h.symm

def bNeg : BalInt → BalInt :=
  Quotient.lift
    (fun p => bMk p.2 p.1)
    (fun _ _ h => Quotient.sound (balNeg_respects h))

theorem bAdd_mk (a b c d : Tally) :
    bAdd (bMk a b) (bMk c d) = bMk (tAdd a c) (tAdd b d) := rfl

theorem bNeg_mk (a b : Tally) :
    bNeg (bMk a b) = bMk b a := rfl

theorem bAdd_zero_right (x : BalInt) : bAdd x bZero = x := by
  induction x using Quotient.ind with
  | _ p => cases p; exact bMk_sound rfl

theorem bAdd_zero_left (x : BalInt) : bAdd bZero x = x := by
  induction x using Quotient.ind with
  | _ p => cases p; apply bMk_sound; rw [tAdd_empty_left, tAdd_empty_left]

theorem bAdd_assoc (x y z : BalInt) : bAdd (bAdd x y) z = bAdd x (bAdd y z) := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      induction z using Quotient.ind with
      | _ pz =>
        cases px with | mk a b =>
        cases py with | mk c d =>
        cases pz with | mk e f =>
        apply bMk_sound
        rw [tAdd_assoc a c e, tAdd_assoc b d f]

theorem bAdd_comm (x y : BalInt) : bAdd x y = bAdd y x := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      cases px with | mk a b =>
      cases py with | mk c d =>
      apply bMk_sound
      rw [tAdd_comm a c, tAdd_comm b d]

theorem bAdd_neg_right (x : BalInt) : bAdd x (bNeg x) = bZero := by
  induction x using Quotient.ind with
  | _ p =>
    cases p with | mk a b =>
    apply bMk_sound
    rw [tAdd_empty_right, tAdd_empty_left, tAdd_comm]

theorem bAdd_neg_left (x : BalInt) : bAdd (bNeg x) x = bZero := by
  rw [bAdd_comm]
  exact bAdd_neg_right x

theorem bNeg_bNeg (x : BalInt) : bNeg (bNeg x) = x := by
  induction x using Quotient.ind with
  | _ p => cases p; rfl

theorem bNeg_bAdd (x y : BalInt) : bNeg (bAdd x y) = bAdd (bNeg x) (bNeg y) := by
  induction x using Quotient.ind with
  | _ px => induction y using Quotient.ind with
    | _ py => cases px; cases py; rfl

theorem bAdd_cancel_left {x y z : BalInt} (h : bAdd z x = bAdd z y) : x = y := by
  have h1 : bAdd (bNeg z) (bAdd z x) = bAdd (bNeg z) (bAdd z y) := congrArg (bAdd (bNeg z)) h
  rw [← bAdd_assoc, ← bAdd_assoc, bAdd_neg_left, bAdd_zero_left, bAdd_zero_left] at h1
  exact h1

theorem bAdd_cancel_right {x y z : BalInt} (h : bAdd x z = bAdd y z) : x = y := by
  rw [bAdd_comm x z, bAdd_comm y z] at h
  exact bAdd_cancel_left h

/-! ### Intrinsic ring multiplication `bMul` on `BalInt` -/

def balMulPair (p q : BalPair) : BalPair :=
  (tAdd (tMul p.1 q.1) (tMul p.2 q.2), tAdd (tMul p.1 q.2) (tMul p.2 q.1))

theorem balMulPair_comm (p q : BalPair) : balMulPair p q = balMulPair q p := by
  dsimp only [balMulPair]
  refine Prod.ext ?_ ?_
  · rw [tMul_comm p.1 q.1, tMul_comm p.2 q.2]
  · rw [tMul_comm p.1 q.2, tMul_comm p.2 q.1, tAdd_comm (tMul q.2 p.1) (tMul q.1 p.2)]

theorem balMul_respects_left {p₁ p₂ : BalPair} (hp : balEquiv p₁ p₂) (q : BalPair) :
    balEquiv (balMulPair p₁ q) (balMulPair p₂ q) := by
  cases p₁ with | mk a b =>
  cases p₂ with | mk a' b' =>
  cases q with | mk c d =>
  dsimp only [balEquiv] at hp
  dsimp only [balEquiv, balMulPair]
  calc
    tAdd (tAdd (tMul a c) (tMul b d)) (tAdd (tMul a' d) (tMul b' c))
        = tAdd (tAdd (tMul a c) (tMul b' c)) (tAdd (tMul a' d) (tMul b d)) :=
            tAdd_swap_mid (tMul a c) (tMul b d) (tMul a' d) (tMul b' c)
    _   = tAdd (tMul (tAdd a b') c) (tMul (tAdd a' b) d) := by
            rw [← tMul_distrib_right, ← tMul_distrib_right]
    _   = tAdd (tMul (tAdd a' b) c) (tMul (tAdd a b') d) := by rw [hp]
    _   = tAdd (tAdd (tMul a' c) (tMul b c)) (tAdd (tMul a d) (tMul b' d)) := by
            rw [tMul_distrib_right, tMul_distrib_right]
    _   = tAdd (tAdd (tMul a' c) (tMul b' d)) (tAdd (tMul a d) (tMul b c)) :=
            tAdd_swap_mid (tMul a' c) (tMul b c) (tMul a d) (tMul b' d)

theorem balMul_respects {p₁ p₂ q₁ q₂ : BalPair}
    (hp : balEquiv p₁ p₂) (hq : balEquiv q₁ q₂) :
    balEquiv (balMulPair p₁ q₁) (balMulPair p₂ q₂) := by
  refine balEquiv_trans (balMul_respects_left hp q₁) ?_
  rw [balMulPair_comm p₂ q₁, balMulPair_comm p₂ q₂]
  exact balMul_respects_left hq p₂

/-- Intrinsic ring multiplication on `BalInt` (`(a-b)*(c-d) = (ac+bd) - (ad+bc)`). -/
def bMul : BalInt → BalInt → BalInt :=
  Quotient.lift₂
    (fun p q => Quotient.mk balSetoid (balMulPair p q))
    (fun _ _ _ _ hp hq => Quotient.sound (balMul_respects hp hq))

theorem bMul_mk (a b c d : Tally) :
    bMul (bMk a b) (bMk c d) = bMk (tAdd (tMul a c) (tMul b d)) (tAdd (tMul a d) (tMul b c)) := rfl

theorem bMul_comm (x y : BalInt) : bMul x y = bMul y x := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      show Quotient.mk balSetoid (balMulPair px py) = Quotient.mk balSetoid (balMulPair py px)
      rw [balMulPair_comm px py]

theorem bMul_zero_right (x : BalInt) : bMul x bZero = bZero := by
  induction x using Quotient.ind with
  | _ p =>
    cases p with | mk a b =>
    apply bMk_sound
    rw [tMul_empty_right, tMul_empty_right, tAdd_empty_left, tAdd_empty_right]

theorem bMul_zero_left (x : BalInt) : bMul bZero x = bZero := by
  rw [bMul_comm]; exact bMul_zero_right x

theorem bMul_one_right (x : BalInt) : bMul x bOne = x := by
  induction x using Quotient.ind with
  | _ p =>
    cases p with | mk a b =>
    apply bMk_sound
    rw [tMul_one_right, tMul_empty_right, tMul_empty_right, tMul_one_right,
        tAdd_empty_right, tAdd_empty_left]

theorem bMul_one_left (x : BalInt) : bMul bOne x = x := by
  rw [bMul_comm]; exact bMul_one_right x

theorem bMul_distrib_left (x y z : BalInt) :
    bMul x (bAdd y z) = bAdd (bMul x y) (bMul x z) := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      induction z using Quotient.ind with
      | _ pz =>
        cases px with | mk a b =>
        cases py with | mk c d =>
        cases pz with | mk e f =>
        apply bMk_sound
        dsimp only [balMulPair]
        rw [tMul_distrib_left, tMul_distrib_left, tMul_distrib_left, tMul_distrib_left]
        have hFirst : tAdd (tAdd (tMul a c) (tMul a e)) (tAdd (tMul b d) (tMul b f)) =
                      tAdd (tAdd (tMul a c) (tMul b d)) (tAdd (tMul a e) (tMul b f)) :=
          tAdd_swap_inner (tMul a c) (tMul a e) (tMul b d) (tMul b f)
        have hSecond : tAdd (tAdd (tMul a d) (tMul b c)) (tAdd (tMul a f) (tMul b e)) =
                       tAdd (tAdd (tMul a d) (tMul a f)) (tAdd (tMul b c) (tMul b e)) :=
          (tAdd_swap_inner (tMul a d) (tMul a f) (tMul b c) (tMul b e)).symm
        rw [hFirst, hSecond]

theorem bMul_distrib_right (x y z : BalInt) :
    bMul (bAdd x y) z = bAdd (bMul x z) (bMul y z) := by
  rw [bMul_comm (bAdd x y) z, bMul_distrib_left, bMul_comm z x, bMul_comm z y]

theorem bMul_assoc (x y z : BalInt) :
    bMul (bMul x y) z = bMul x (bMul y z) := by
  induction x using Quotient.ind with
  | _ px =>
    induction y using Quotient.ind with
    | _ py =>
      induction z using Quotient.ind with
      | _ pz =>
        cases px with | mk a b =>
        cases py with | mk c d =>
        cases pz with | mk e f =>
        apply bMk_sound
        dsimp only [balMulPair]
        rw [tMul_distrib_right, tMul_distrib_right, tMul_distrib_right, tMul_distrib_right]
        rw [tMul_distrib_left, tMul_distrib_left, tMul_distrib_left, tMul_distrib_left]
        simp only [tMul_assoc]
        have h1 :
            tAdd (tAdd (tAdd (tMul a (tMul c e)) (tMul b (tMul d e)))
                       (tAdd (tMul a (tMul d f)) (tMul b (tMul c f))))
                 (tAdd (tAdd (tMul a (tMul c f)) (tMul a (tMul d e)))
                       (tAdd (tMul b (tMul c e)) (tMul b (tMul d f))))
            =
            tAdd (tAdd (tAdd (tMul a (tMul c e)) (tMul a (tMul d f)))
                       (tAdd (tMul b (tMul c f)) (tMul b (tMul d e))))
                 (tAdd (tAdd (tMul a (tMul c f)) (tMul b (tMul d f)))
                       (tAdd (tMul a (tMul d e)) (tMul b (tMul c e)))) := by
          rw [tAdd_swap_inner (tMul a (tMul c e)) (tMul b (tMul d e)) (tMul a (tMul d f)) (tMul b (tMul c f))]
          rw [tAdd_comm (tMul b (tMul d e)) (tMul b (tMul c f))]
          rw [tAdd_swap_mid (tMul a (tMul c f)) (tMul a (tMul d e)) (tMul b (tMul c e)) (tMul b (tMul d f))]
          rw [tAdd_comm (tMul b (tMul c e)) (tMul a (tMul d e))]
        exact h1

theorem bMul_neg_left (x y : BalInt) : bMul (bNeg x) y = bNeg (bMul x y) := by
  induction x using Quotient.ind with
  | _ px => induction y using Quotient.ind with
    | _ py =>
      cases px with | mk a b =>
      cases py with | mk c d =>
      apply bMk_sound
      dsimp only [balMulPair]
      rw [tAdd_comm (tMul b c) (tMul a d), tAdd_comm (tMul b d) (tMul a c)]

theorem bMul_neg_right (x y : BalInt) : bMul x (bNeg y) = bNeg (bMul x y) := by
  rw [bMul_comm, bMul_neg_left, bMul_comm]

def embedTally (n : Tally) : BalInt := bMk n .empty

theorem embedTally_zero : embedTally .empty = bZero := rfl
theorem embedTally_one  : embedTally tOne = bOne := rfl

theorem embedTally_add (a b : Tally) :
    embedTally (tAdd a b) = bAdd (embedTally a) (embedTally b) := rfl

theorem embedTally_mul (a b : Tally) :
    embedTally (tMul a b) = bMul (embedTally a) (embedTally b) := by
  apply bMk_sound
  rw [tMul_empty_left, tMul_empty_right, tMul_empty_left, tAdd_empty_right, tAdd_empty_right, tAdd_empty_right]

theorem embedTally_inj {a b : Tally} (h : embedTally a = embedTally b) : a = b :=
  Quotient.exact h

theorem balInt_is_difference (z : BalInt) :
    ∃ a b : Tally, z = bAdd (embedTally a) (bNeg (embedTally b)) := by
  induction z using Quotient.ind with
  | _ p =>
    cases p with | mk a b =>
    refine ⟨a, b, ?_⟩
    apply bMk_sound
    rw [tAdd_empty_right, tAdd_empty_left]

theorem balInt_solves_all_balances (a b : Tally) :
    (∃ x : BalInt, bAdd (embedTally a) x = embedTally b) ∧
    (∀ x y : BalInt, bAdd (embedTally a) x = embedTally b →
      bAdd (embedTally a) y = embedTally b → x = y) := by
  refine ⟨⟨bMk b a, ?_⟩, fun x y hx hy => bAdd_cancel_left (hx.trans hy.symm)⟩
  apply bMk_sound
  rw [tAdd_empty_right, tAdd_empty_left, tAdd_comm]

/-! ### Universal property of `BalInt` -/

structure GroupStruct (G : Type) where
  zero     : G
  add      : G → G → G
  neg      : G → G
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  assoc    : ∀ x y z, add (add x y) z = add x (add y z)
  add_neg  : ∀ x, add x (neg x) = zero
  neg_add  : ∀ x, add (neg x) x = zero

theorem group_cancel_left {G : Type} (g : GroupStruct G) {x y z : G}
    (h : g.add z x = g.add z y) : x = y := by
  have h1 := congrArg (g.add (g.neg z)) h
  rw [← g.assoc, ← g.assoc, g.neg_add, g.zero_add, g.zero_add] at h1
  exact h1

theorem group_cancel_right {G : Type} (g : GroupStruct G) {x y z : G}
    (h : g.add x z = g.add y z) : x = y := by
  have h1 := congrArg (fun u => g.add u (g.neg z)) h
  rw [g.assoc, g.assoc, g.add_neg, g.add_zero, g.add_zero] at h1
  exact h1

theorem group_neg_unique {G : Type} (g : GroupStruct G) {x y : G}
    (h : g.add x y = g.zero) : y = g.neg x :=
  group_cancel_left g (h.trans (g.add_neg x).symm)

theorem group_neg_add_rev {G : Type} (g : GroupStruct G) (x y : G) :
    g.neg (g.add x y) = g.add (g.neg y) (g.neg x) := by
  apply (group_neg_unique g _).symm
  rw [g.assoc, ← g.assoc y (g.neg y), g.add_neg, g.zero_add, g.add_neg]

theorem group_neg_zero {G : Type} (g : GroupStruct G) : g.neg g.zero = g.zero :=
  (group_neg_unique g (g.add_zero g.zero)).symm

theorem tally_hom_comm {G : Type} (g : GroupStruct G) (φ : Tally → G)
    (hadd : ∀ a b, φ (tAdd a b) = g.add (φ a) (φ b))
    (a b : Tally) : g.add (φ a) (φ b) = g.add (φ b) (φ a) := by
  rw [← hadd a b, tAdd_comm, hadd b a]

theorem tally_hom_comm_neg {G : Type} (g : GroupStruct G) (φ : Tally → G)
    (hadd : ∀ a b, φ (tAdd a b) = g.add (φ a) (φ b))
    (a b : Tally) : g.add (φ a) (g.neg (φ b)) = g.add (g.neg (φ b)) (φ a) := by
  apply group_cancel_left g (z := φ b)
  apply group_cancel_right g (z := φ b)
  calc
    g.add (g.add (φ b) (g.add (φ a) (g.neg (φ b)))) (φ b)
        = g.add (φ b) (g.add (g.add (φ a) (g.neg (φ b))) (φ b)) := g.assoc _ _ _
    _   = g.add (φ b) (g.add (φ a) (g.add (g.neg (φ b)) (φ b))) := by rw [g.assoc]
    _   = g.add (φ b) (φ a) := by rw [g.neg_add, g.add_zero]
    _   = g.add (φ a) (φ b) := tally_hom_comm g φ hadd b a
    _   = g.add (g.add (g.add (φ b) (g.neg (φ b))) (φ a)) (φ b) := by rw [g.add_neg, g.zero_add]
    _   = g.add (g.add (φ b) (g.add (g.neg (φ b)) (φ a))) (φ b) := by rw [g.assoc (φ b) (g.neg (φ b)) (φ a)]

theorem tally_hom_neg_comm_neg {G : Type} (g : GroupStruct G) (φ : Tally → G)
    (hadd : ∀ a b, φ (tAdd a b) = g.add (φ a) (φ b))
    (a b : Tally) : g.add (g.neg (φ a)) (g.neg (φ b)) = g.add (g.neg (φ b)) (g.neg (φ a)) := by
  rw [← group_neg_add_rev g (φ b) (φ a), ← group_neg_add_rev g (φ a) (φ b),
      tally_hom_comm g φ hadd b a]

theorem balInt_universal_property {G : Type} (g : GroupStruct G) (φ : Tally → G)
    (h0 : φ .empty = g.zero) (hadd : ∀ a b, φ (tAdd a b) = g.add (φ a) (φ b)) :
    ∃ Φ : BalInt → G,
      (∀ x y, Φ (bAdd x y) = g.add (Φ x) (Φ y)) ∧
      (∀ n, Φ (embedTally n) = φ n) ∧
      (∀ Ψ : BalInt → G,
        (∀ x y, Ψ (bAdd x y) = g.add (Ψ x) (Ψ y)) →
        (∀ n, Ψ (embedTally n) = φ n) →
        ∀ z, Ψ z = Φ z) := by
  have hresp : ∀ p q : BalPair, balEquiv p q →
      g.add (φ p.1) (g.neg (φ p.2)) = g.add (φ q.1) (g.neg (φ q.2)) := by
    intro ⟨a, b⟩ ⟨c, d⟩ hab
    dsimp only [balEquiv] at hab
    have hφ : g.add (φ a) (φ d) = g.add (φ c) (φ b) := by
      rw [← hadd, ← hadd, hab]
    apply group_cancel_right g (z := φ d)
    apply group_cancel_right g (z := φ b)
    calc
      g.add (g.add (g.add (φ a) (g.neg (φ b))) (φ d)) (φ b)
          = g.add (g.add (φ a) (g.add (g.neg (φ b)) (φ d))) (φ b) := by rw [g.assoc (φ a) (g.neg (φ b)) (φ d)]
      _   = g.add (g.add (φ a) (g.add (φ d) (g.neg (φ b)))) (φ b) := by rw [← tally_hom_comm_neg g φ hadd d b]
      _   = g.add (g.add (g.add (φ a) (φ d)) (g.neg (φ b))) (φ b) := by rw [← g.assoc (φ a) (φ d) (g.neg (φ b))]
      _   = g.add (g.add (φ a) (φ d)) (g.add (g.neg (φ b)) (φ b)) := g.assoc _ _ _
      _   = g.add (φ a) (φ d) := by rw [g.neg_add, g.add_zero]
      _   = g.add (φ c) (φ b) := hφ
      _   = g.add (g.add (φ c) (g.add (g.neg (φ d)) (φ d))) (φ b) := by rw [g.neg_add, g.add_zero]
      _   = g.add (g.add (g.add (φ c) (g.neg (φ d))) (φ d)) (φ b) := by rw [← g.assoc (φ c) (g.neg (φ d)) (φ d)]
  let Φ : BalInt → G := Quotient.lift (fun p => g.add (φ p.1) (g.neg (φ p.2))) hresp
  have hΦadd : ∀ x y, Φ (bAdd x y) = g.add (Φ x) (Φ y) := by
    intro x y
    induction x using Quotient.ind with
    | _ px =>
      induction y using Quotient.ind with
      | _ py =>
        cases px with | mk a b =>
        cases py with | mk c d =>
        show g.add (φ (tAdd a c)) (g.neg (φ (tAdd b d))) =
             g.add (g.add (φ a) (g.neg (φ b))) (g.add (φ c) (g.neg (φ d)))
        rw [hadd a c, hadd b d, group_neg_add_rev g (φ b) (φ d)]
        calc
          g.add (g.add (φ a) (φ c)) (g.add (g.neg (φ d)) (g.neg (φ b)))
              = g.add (φ a) (g.add (φ c) (g.add (g.neg (φ d)) (g.neg (φ b)))) := g.assoc _ _ _
          _   = g.add (φ a) (g.add (φ c) (g.add (g.neg (φ b)) (g.neg (φ d)))) := by
                  rw [tally_hom_neg_comm_neg g φ hadd d b]
          _   = g.add (φ a) (g.add (g.add (φ c) (g.neg (φ b))) (g.neg (φ d))) := by
                  rw [← g.assoc (φ c) (g.neg (φ b)) (g.neg (φ d))]
          _   = g.add (φ a) (g.add (g.add (g.neg (φ b)) (φ c)) (g.neg (φ d))) := by
                  rw [tally_hom_comm_neg g φ hadd c b]
          _   = g.add (φ a) (g.add (g.neg (φ b)) (g.add (φ c) (g.neg (φ d)))) := by
                  rw [g.assoc (g.neg (φ b)) (φ c) (g.neg (φ d))]
          _   = g.add (g.add (φ a) (g.neg (φ b))) (g.add (φ c) (g.neg (φ d))) :=
                  (g.assoc _ _ _).symm
  have hΦemb : ∀ n, Φ (embedTally n) = φ n := by
    intro n
    show g.add (φ n) (g.neg (φ .empty)) = φ n
    rw [h0, group_neg_zero g, g.add_zero]
  have hΦzero : Φ bZero = g.zero := (hΦemb .empty).trans h0
  refine ⟨Φ, hΦadd, hΦemb, ?_⟩
  intro Ψ hΨadd hΨemb z
  have hΨzero : Ψ bZero = g.zero := (hΨemb .empty).trans h0
  have hΨneg : ∀ u, Ψ (bNeg u) = g.neg (Ψ u) := by
    intro u; apply group_neg_unique g; rw [← hΨadd, bAdd_neg_right, hΨzero]
  have hΦneg : ∀ u, Φ (bNeg u) = g.neg (Φ u) := by
    intro u; apply group_neg_unique g; rw [← hΦadd, bAdd_neg_right, hΦzero]
  obtain ⟨a, b, rfl⟩ := balInt_is_difference z
  rw [hΨadd, hΨneg, hΨemb, hΨemb, hΦadd, hΦneg, hΦemb, hΦemb]

/-! ### Normalized Signed Records (`SignedInt`), Derived `DecidableEq`, and Quadratic Obstruction -/

inductive SignedInt : Type where
  | zero : SignedInt
  | pos  : Tally → SignedInt
  | neg  : Tally → SignedInt
  deriving DecidableEq, Repr

def normalizePair : Tally → Tally → SignedInt
  | .empty, .empty => .zero
  | .extend a, .empty => .pos a
  | .empty, .extend b => .neg b
  | .extend a, .extend b => normalizePair a b

theorem normalizePair_add_cancel (a b k : Tally) :
    normalizePair (tAdd a k) (tAdd b k) = normalizePair a b := by
  induction k with
  | empty => rfl
  | extend k ih => rw [tAdd_extend_right, tAdd_extend_right]; exact ih

theorem normalizePair_respects {p q : BalPair} (h : balEquiv p q) :
    normalizePair p.1 p.2 = normalizePair q.1 q.2 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  dsimp only [balEquiv] at h
  calc
    normalizePair a b
        = normalizePair (tAdd a d) (tAdd b d) := (normalizePair_add_cancel a b d).symm
    _   = normalizePair (tAdd c b) (tAdd d b) := by rw [h, tAdd_comm b d]
    _   = normalizePair c d                   := normalizePair_add_cancel c d b

def balIntToSigned : BalInt → SignedInt :=
  Quotient.lift (fun p => normalizePair p.1 p.2) (fun _ _ h => normalizePair_respects h)

def signedToBalInt : SignedInt → BalInt
  | .zero  => bZero
  | .pos a => bMk (.extend a) .empty
  | .neg b => bMk .empty (.extend b)

theorem balIntToSigned_signedToBalInt (s : SignedInt) :
    balIntToSigned (signedToBalInt s) = s := by
  cases s <;> rfl

theorem signedToBalInt_normalizePair (a b : Tally) :
    signedToBalInt (normalizePair a b) = bMk a b := by
  induction a generalizing b with
  | empty => cases b <;> rfl
  | extend a ih =>
      cases b with
      | empty => rfl
      | extend b =>
          show signedToBalInt (normalizePair a b) = bMk (.extend a) (.extend b)
          rw [ih b]
          apply bMk_sound
          rw [tAdd_extend_right, tAdd_extend_left]

theorem signedToBalInt_balIntToSigned (z : BalInt) :
    signedToBalInt (balIntToSigned z) = z := by
  induction z using Quotient.ind with
  | _ p => cases p with | mk a b => exact signedToBalInt_normalizePair a b

instance : DecidableEq BalInt := fun x y =>
  if h : balIntToSigned x = balIntToSigned y then
    isTrue (by rw [← signedToBalInt_balIntToSigned x, ← signedToBalInt_balIntToSigned y, h])
  else
    isFalse (fun hxy => h (congrArg balIntToSigned hxy))

theorem balInt_ne_isApart : IsApart (fun x y : BalInt => x ≠ y) where
  irrefl  := fun _ h => h rfl
  symm    := fun _ _ h => Ne.symm h
  cotrans := fun x y hxy z => by
    by_cases hxz : x = z
    · right; intro hzy; exact hxy (hxz.trans hzy)
    · left; exact hxz

/-- Every square in `BalInt` equals an embedded positive count (`x^2 ≥ 0`). -/
theorem bMul_self_eq_embedTally (x : BalInt) :
    ∃ m : Tally, bMul x x = embedTally m := by
  rw [← signedToBalInt_balIntToSigned x]
  cases balIntToSigned x with
  | zero => exact ⟨.empty, by rw [signedToBalInt, bMul_zero_right]; rfl⟩
  | pos a =>
      refine ⟨tMul (.extend a) (.extend a), ?_⟩
      exact (embedTally_mul (.extend a) (.extend a)).symm
  | neg b =>
      refine ⟨tMul (.extend b) (.extend b), ?_⟩
      show bMul (bNeg (embedTally (.extend b))) (bNeg (embedTally (.extend b))) =
           embedTally (tMul (.extend b) (.extend b))
      rw [bMul_neg_left, bMul_neg_right, bNeg_bNeg, embedTally_mul]

/-- Zero-product / integral-domain property on `BalInt`. -/
theorem balInt_mul_eq_zero_iff (x y : BalInt) :
    bMul x y = bZero ↔ x = bZero ∨ y = bZero := by
  constructor
  · intro h
    rw [← signedToBalInt_balIntToSigned x, ← signedToBalInt_balIntToSigned y] at h
    cases hx : balIntToSigned x with
    | zero => exact Or.inl (by rw [← signedToBalInt_balIntToSigned x, hx]; rfl)
    | pos a =>
      cases hy : balIntToSigned y with
      | zero => exact Or.inr (by rw [← signedToBalInt_balIntToSigned y, hy]; rfl)
      | pos c =>
        rw [hx, hy] at h
        have h' : embedTally (tMul (.extend a) (.extend c)) = embedTally .empty := by
          change bMul (embedTally (.extend a)) (embedTally (.extend c)) = bZero at h
          rwa [← embedTally_mul] at h
        have hm := (tMul_eq_empty_iff (.extend a) (.extend c)).mp (embedTally_inj h')
        cases hm with
        | inl h0 => exact False.elim (tally_sep a h0)
        | inr h0 => exact False.elim (tally_sep c h0)
      | neg d =>
        rw [hx, hy] at h
        have h' : bNeg (embedTally (tMul (.extend a) (.extend d))) = bZero := by
          change bMul (embedTally (.extend a)) (bNeg (embedTally (.extend d))) = bZero at h
          rwa [bMul_neg_right, ← embedTally_mul] at h
        have h0 : embedTally (tMul (.extend a) (.extend d)) = embedTally .empty := by
          have hb := congrArg bNeg h'
          rwa [bNeg_bNeg] at hb
        have hm := (tMul_eq_empty_iff (.extend a) (.extend d)).mp (embedTally_inj h0)
        cases hm with
        | inl ha => exact False.elim (tally_sep a ha)
        | inr hd => exact False.elim (tally_sep d hd)
    | neg b =>
      cases hy : balIntToSigned y with
      | zero => exact Or.inr (by rw [← signedToBalInt_balIntToSigned y, hy]; rfl)
      | pos c =>
        rw [hx, hy] at h
        have h' : bNeg (embedTally (tMul (.extend b) (.extend c))) = bZero := by
          change bMul (bNeg (embedTally (.extend b))) (embedTally (.extend c)) = bZero at h
          rwa [bMul_neg_left, ← embedTally_mul] at h
        have h0 : embedTally (tMul (.extend b) (.extend c)) = embedTally .empty := by
          have hb := congrArg bNeg h'
          rwa [bNeg_bNeg] at hb
        have hm := (tMul_eq_empty_iff (.extend b) (.extend c)).mp (embedTally_inj h0)
        cases hm with
        | inl hb => exact False.elim (tally_sep b hb)
        | inr hc => exact False.elim (tally_sep c hc)
      | neg d =>
        rw [hx, hy] at h
        have h0 : embedTally (tMul (.extend b) (.extend d)) = embedTally .empty := by
          change bMul (bNeg (embedTally (.extend b))) (bNeg (embedTally (.extend d))) = bZero at h
          rwa [bMul_neg_left, bMul_neg_right, bNeg_bNeg, ← embedTally_mul] at h
        have hm := (tMul_eq_empty_iff (.extend b) (.extend d)).mp (embedTally_inj h0)
        cases hm with
        | inl hb => exact False.elim (tally_sep b hb)
        | inr hd => exact False.elim (tally_sep d hd)
  · intro h
    cases h with
    | inl hx => rw [hx, bMul_zero_left]
    | inr hy => rw [hy, bMul_zero_right]

theorem bMul_self_eq_zero_iff (x : BalInt) : bMul x x = bZero ↔ x = bZero := by
  constructor
  · intro h
    cases (balInt_mul_eq_zero_iff x x).mp h with
    | inl hx => exact hx
    | inr hx => exact hx
  · intro hx; rw [hx, bMul_zero_left]

theorem balInt_sq_add_sq_eq_zero_iff (a b : BalInt) :
    bAdd (bMul a a) (bMul b b) = bZero ↔ a = bZero ∧ b = bZero := by
  constructor
  · intro h
    obtain ⟨ma, hma⟩ := bMul_self_eq_embedTally a
    obtain ⟨mb, hmb⟩ := bMul_self_eq_embedTally b
    rw [hma, hmb, ← embedTally_add] at h
    have ⟨hma0, hmb0⟩ := (tAdd_eq_empty_iff ma mb).mp (embedTally_inj h)
    rw [hma0] at hma
    rw [hmb0] at hmb
    exact ⟨(bMul_self_eq_zero_iff a).mp hma, (bMul_self_eq_zero_iff b).mp hmb⟩
  · intro ⟨ha, hb⟩
    rw [ha, hb, bMul_zero_left, bAdd_zero_right]

/-- **Concrete quadratic obstruction inside `BalInt`:**
`x^2 + 1 = 0` has NO solution in `BalInt` (driving the quadratic/complex extension `SnGauss`). -/
theorem balInt_no_sqrt_neg_one : ¬ ∃ x : BalInt, bAdd (bMul x x) bOne = bZero := by
  rintro ⟨x, hx⟩
  obtain ⟨m, hm⟩ := bMul_self_eq_embedTally x
  rw [hm] at hx
  have hExt : embedTally (.extend m) = embedTally .empty := by
    calc
      embedTally (.extend m) = embedTally (tAdd m tOne) := by rfl
      _ = bAdd (embedTally m) bOne := embedTally_add m tOne
      _ = bZero := hx
  exact tally_sep m (embedTally_inj hExt)

/-! ## 3.3 Derived Commutativity and Declared Demand Conditions (`B_Int`)

These are conditions within `TallyExtension`, not a globally minimal axiom system.
`I_inv` asserts existence of inverses. The sufficiency theorem below separately
requires a supplied inverse function `negE` and its two inverse laws; this file
does not extract that function from `I_inv` alone. Uniqueness in the accompanying
universal property is relative to the fixed embedding of `Tally`.
-/

structure TallyExtension where
  G        : Type
  zero     : G
  add      : G → G → G
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  ι        : Tally → G

def I_assoc (E : TallyExtension) : Prop :=
  ∀ x y z : E.G, E.add (E.add x y) z = E.add x (E.add y z)
def I_inv (E : TallyExtension) : Prop :=
  ∀ x : E.G, ∃ y : E.G, E.add x y = E.zero ∧ E.add y x = E.zero
def I_hom (E : TallyExtension) : Prop :=
  E.ι .empty = E.zero ∧ ∀ a b : Tally, E.ι (tAdd a b) = E.add (E.ι a) (E.ι b)
def I_inj (E : TallyExtension) : Prop :=
  ∀ a b : Tally, E.ι a = E.ι b → a = b
def I_gen (E : TallyExtension) : Prop :=
  ∀ x : E.G, ∃ a b : Tally, ∃ y : E.G,
    E.add (E.ι b) y = E.zero ∧ E.add y (E.ι b) = E.zero ∧ x = E.add (E.ι a) y

theorem group_generated_by_tally_is_comm (E : TallyExtension)
    (hAssoc : I_assoc E) (hHom : I_hom E) (hGen : I_gen E) :
    ∀ x y : E.G, E.add x y = E.add y x := by
  have hCommI : ∀ a b : Tally, E.add (E.ι a) (E.ι b) = E.add (E.ι b) (E.ι a) := by
    intro a b; rw [← hHom.2 a b, tAdd_comm, hHom.2 b a]
  have hCancelL : ∀ {u v w w' : E.G},
      E.add w' w = E.zero → E.add w u = E.add w v → u = v := by
    intro u v w w' hww' h
    have h1 := congrArg (E.add w') h
    rw [← hAssoc, ← hAssoc, hww', E.zero_add, E.zero_add] at h1
    exact h1
  have hCancelR : ∀ {u v w w' : E.G},
      E.add w w' = E.zero → E.add u w = E.add v w → u = v := by
    intro u v w w' hww' h
    have h1 := congrArg (fun t => E.add t w') h
    rw [hAssoc, hAssoc, hww', E.add_zero, E.add_zero] at h1
    exact h1
  have hCommINeg : ∀ (a b : Tally) (yb : E.G),
      E.add (E.ι b) yb = E.zero → E.add yb (E.ι b) = E.zero →
      E.add (E.ι a) yb = E.add yb (E.ι a) := by
    intro a b yb h1 h2
    apply hCancelL (w := E.ι b) (w' := yb) h2
    apply hCancelR (w := E.ι b) (w' := yb) h1
    calc
      E.add (E.add (E.ι b) (E.add (E.ι a) yb)) (E.ι b)
          = E.add (E.ι b) (E.add (E.add (E.ι a) yb) (E.ι b)) := hAssoc _ _ _
      _   = E.add (E.ι b) (E.add (E.ι a) (E.add yb (E.ι b))) := by rw [hAssoc]
      _   = E.add (E.ι b) (E.ι a) := by rw [h2, E.add_zero]
      _   = E.add (E.ι a) (E.ι b) := hCommI b a
      _   = E.add (E.add (E.add (E.ι b) yb) (E.ι a)) (E.ι b) := by rw [h1, E.zero_add]
      _   = E.add (E.add (E.ι b) (E.add yb (E.ι a))) (E.ι b) := by rw [hAssoc (E.ι b) yb (E.ι a)]
  have hCommNegNeg : ∀ (b d : Tally) (yb yd : E.G),
      E.add (E.ι b) yb = E.zero → E.add yb (E.ι b) = E.zero →
      E.add (E.ι d) yd = E.zero → E.add yd (E.ι d) = E.zero →
      E.add yb yd = E.add yd yb := by
    intro b d yb yd hb1 hb2 hd1 hd2
    apply hCancelL (w := E.ι b) (w' := yb) hb2
    apply hCancelL (w := E.ι d) (w' := yd) hd2
    calc
      E.add (E.ι d) (E.add (E.ι b) (E.add yb yd))
          = E.add (E.ι d) (E.add (E.add (E.ι b) yb) yd) := by rw [← hAssoc (E.ι b) yb yd]
      _   = E.zero := by rw [hb1, E.zero_add, hd1]
      _   = E.add (E.ι b) (E.add (E.add (E.ι d) yd) yb) := by rw [hd1, E.zero_add, hb1]
      _   = E.add (E.ι b) (E.add (E.ι d) (E.add yd yb)) := by rw [hAssoc (E.ι d) yd yb]
      _   = E.add (E.add (E.ι b) (E.ι d)) (E.add yd yb) := (hAssoc _ _ _).symm
      _   = E.add (E.add (E.ι d) (E.ι b)) (E.add yd yb) := by rw [hCommI b d]
      _   = E.add (E.ι d) (E.add (E.ι b) (E.add yd yb)) := hAssoc _ _ _
  intro x y
  obtain ⟨a, b, yb, hb1, hb2, rfl⟩ := hGen x
  obtain ⟨c, d, yd, hd1, hd2, rfl⟩ := hGen y
  calc
    E.add (E.add (E.ι a) yb) (E.add (E.ι c) yd)
        = E.add (E.ι a) (E.add yb (E.add (E.ι c) yd)) := hAssoc _ _ _
    _   = E.add (E.ι a) (E.add (E.add yb (E.ι c)) yd) := by rw [← hAssoc yb (E.ι c) yd]
    _   = E.add (E.ι a) (E.add (E.add (E.ι c) yb) yd) := by rw [← hCommINeg c b yb hb1 hb2]
    _   = E.add (E.ι a) (E.add (E.ι c) (E.add yb yd)) := by rw [hAssoc (E.ι c) yb yd]
    _   = E.add (E.add (E.ι a) (E.ι c)) (E.add yb yd) := (hAssoc _ _ _).symm
    _   = E.add (E.add (E.ι c) (E.ι a)) (E.add yd yb) := by rw [hCommI a c, hCommNegNeg b d yb yd hb1 hb2 hd1 hd2]
    _   = E.add (E.ι c) (E.add (E.ι a) (E.add yd yb)) := hAssoc _ _ _
    _   = E.add (E.ι c) (E.add (E.add (E.ι a) yd) yb) := by rw [← hAssoc (E.ι a) yd yb]
    _   = E.add (E.ι c) (E.add (E.add yd (E.ι a)) yb) := by rw [hCommINeg a d yd hd1 hd2]
    _   = E.add (E.ι c) (E.add yd (E.add (E.ι a) yb)) := by rw [hAssoc yd (E.ι a) yb]
    _   = E.add (E.add (E.ι c) yd) (E.add (E.ι a) yb) := (hAssoc _ _ _).symm

theorem bInt_sufficient (E : TallyExtension) (negE : E.G → E.G)
    (hAssoc : I_assoc E)
    (hNegR : ∀ x, E.add x (negE x) = E.zero)
    (hNegL : ∀ x, E.add (negE x) x = E.zero)
    (hHom : I_hom E) (hInj : I_inj E) (hGen : I_gen E) :
    ∃ Φ : BalInt → E.G,
      (∀ x y, Φ (bAdd x y) = E.add (Φ x) (Φ y)) ∧
      (∀ n, Φ (embedTally n) = E.ι n) ∧
      (∀ x y, Φ x = Φ y → x = y) ∧
      (∀ g : E.G, ∃ z : BalInt, Φ z = g) := by
  let grp : GroupStruct E.G :=
    { zero := E.zero, add := E.add, neg := negE,
      zero_add := E.zero_add, add_zero := E.add_zero,
      assoc := hAssoc, add_neg := hNegR, neg_add := hNegL }
  obtain ⟨Φ, hΦadd, hΦemb, _⟩ := balInt_universal_property grp E.ι hHom.1 hHom.2
  have hΦzero : Φ bZero = E.zero := (hΦemb .empty).trans hHom.1
  have hΦneg : ∀ u, Φ (bNeg u) = negE (Φ u) := by
    intro u; apply group_neg_unique grp; rw [← hΦadd, bAdd_neg_right, hΦzero]
  refine ⟨Φ, hΦadd, hΦemb, ?_, ?_⟩
  · intro x y hxy
    induction x using Quotient.ind with
    | _ px =>
      induction y using Quotient.ind with
      | _ py =>
        cases px with | mk a b =>
        cases py with | mk c d =>
        have ha : bMk a b = bAdd (embedTally a) (bNeg (embedTally b)) :=
          bMk_sound (by rw [tAdd_empty_right, tAdd_empty_left])
        have hc : bMk c d = bAdd (embedTally c) (bNeg (embedTally d)) :=
          bMk_sound (by rw [tAdd_empty_right, tAdd_empty_left])
        have h1 : Φ (bAdd (embedTally a) (bNeg (embedTally b))) =
                  Φ (bAdd (embedTally c) (bNeg (embedTally d))) := by
          rw [← ha, ← hc]; exact hxy
        have h2 : Φ (embedTally (tAdd a d)) = Φ (embedTally (tAdd c b)) := by
          rw [embedTally_add, embedTally_add, hΦadd, hΦadd, hΦemb, hΦemb, hΦemb, hΦemb]
          rw [hΦadd, hΦadd, hΦneg, hΦneg, hΦemb, hΦemb, hΦemb, hΦemb] at h1
          have hcomm := group_generated_by_tally_is_comm E hAssoc hHom hGen
          have hstep := congrArg (fun u => E.add (E.add u (E.ι b)) (E.ι d)) h1
          calc
            E.add (E.ι a) (E.ι d)
                = E.add (E.add (E.ι a) (E.add (negE (E.ι b)) (E.ι b))) (E.ι d) := by rw [hNegL, E.add_zero]
            _   = E.add (E.add (E.add (E.ι a) (negE (E.ι b))) (E.ι b)) (E.ι d) := by rw [← hAssoc (E.ι a) (negE (E.ι b)) (E.ι b)]
            _   = E.add (E.add (E.add (E.ι c) (negE (E.ι d))) (E.ι b)) (E.ι d) := hstep
            _   = E.add (E.add (E.add (E.ι c) (negE (E.ι d))) (E.ι d)) (E.ι b) := by rw [hAssoc, hcomm (E.ι b) (E.ι d), ← hAssoc]
            _   = E.add (E.add (E.ι c) (E.add (negE (E.ι d)) (E.ι d))) (E.ι b) := by rw [hAssoc (E.ι c) (negE (E.ι d)) (E.ι d)]
            _   = E.add (E.ι c) (E.ι b) := by rw [hNegL, E.add_zero]
        rw [hΦemb, hΦemb] at h2
        exact bMk_sound (hInj (tAdd a d) (tAdd c b) h2)
  · intro gVal
    obtain ⟨a, b, yb, hb1, _, rfl⟩ := hGen gVal
    have hyb : yb = negE (E.ι b) := group_neg_unique grp hb1
    refine ⟨bAdd (embedTally a) (bNeg (embedTally b)), ?_⟩
    rw [hΦadd, hΦneg, hΦemb, hΦemb, ← hyb]

def tallyParity : Tally → Bool
  | .empty => false
  | .extend n => !(tallyParity n)

theorem tallyParity_add (a b : Tally) :
    tallyParity (tAdd a b) = xor (tallyParity a) (tallyParity b) := by
  induction b with
  | empty => rw [tAdd_empty_right]; cases tallyParity a <;> rfl
  | extend b ih => rw [tAdd_extend_right]; dsimp only [tallyParity]; rw [ih]; cases tallyParity a <;> cases tallyParity b <;> rfl

def cmIntZ2 : TallyExtension where
  G := Bool
  zero := false
  add := xor
  zero_add := fun x => by cases x <;> rfl
  add_zero := fun x => by cases x <;> rfl
  ι := tallyParity

theorem cm_int_drop_inj_z2 :
    I_assoc cmIntZ2 ∧ I_inv cmIntZ2 ∧ I_hom cmIntZ2 ∧ ¬ I_inj cmIntZ2 ∧ I_gen cmIntZ2 := by
  refine ⟨?_, ?_, ⟨rfl, tallyParity_add⟩, ?_, ?_⟩
  · intro x y z; cases x <;> cases y <;> cases z <;> rfl
  · intro x; exact ⟨x, by cases x <;> rfl, by cases x <;> rfl⟩
  · intro hInj; exact Tally.noConfusion (hInj tZero tTwo rfl)
  · intro x
    cases x with
    | false => exact ⟨tZero, tZero, false, rfl, rfl, rfl⟩
    | true  => exact ⟨tOne, tZero, false, rfl, rfl, rfl⟩

def fin3Add (x y : Fin 3) : Fin 3 := ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by decide)⟩
def fin3Neg (x : Fin 3) : Fin 3 := ⟨(3 - x.val) % 3, Nat.mod_lt _ (by decide)⟩

def tallyMod3 : Tally → Fin 3
  | .empty    => ⟨0, by decide⟩
  | .extend n => fin3Add (tallyMod3 n) ⟨1, by decide⟩

theorem tallyMod3_add (a b : Tally) :
    tallyMod3 (tAdd a b) = fin3Add (tallyMod3 a) (tallyMod3 b) := by
  induction b with
  | empty =>
      rw [tAdd_empty_right]
      cases h : tallyMod3 a with
      | mk v hv => apply Fin.ext; dsimp only [fin3Add, tallyMod3]; omega
  | extend b ih =>
      rw [tAdd_extend_right]; dsimp only [tallyMod3]; rw [ih]
      cases tallyMod3 a with | mk va hva => cases tallyMod3 b with | mk vb hvb =>
      apply Fin.ext; dsimp only [fin3Add]; omega

def cmIntZ3 : TallyExtension where
  G := Fin 3
  zero := ⟨0, by decide⟩
  add := fin3Add
  zero_add := fun x => by cases x; apply Fin.ext; dsimp only [fin3Add]; omega
  add_zero := fun x => by cases x; apply Fin.ext; dsimp only [fin3Add]; omega
  ι := tallyMod3

theorem cm_int_drop_inj_z3 :
    I_assoc cmIntZ3 ∧ I_inv cmIntZ3 ∧ I_hom cmIntZ3 ∧ ¬ I_inj cmIntZ3 ∧ I_gen cmIntZ3 := by
  refine ⟨?_, ?_, ⟨rfl, tallyMod3_add⟩, ?_, ?_⟩
  · intro x y z
    cases x with | mk vx _ => cases y with | mk vy _ => cases z with | mk vz _ =>
    apply Fin.ext; dsimp only [cmIntZ3, fin3Add]; omega
  · intro x
    refine ⟨fin3Neg x, ?_, ?_⟩ <;>
      (cases x; apply Fin.ext; dsimp only [cmIntZ3, fin3Add, fin3Neg]; omega)
  · intro hInj; exact Tally.noConfusion (hInj tZero tThree rfl)
  · intro x
    cases x with | mk v hv =>
      match v, hv with
      | 0, _ => exact ⟨tZero, tZero, ⟨0, by decide⟩, rfl, rfl, rfl⟩
      | 1, _ => exact ⟨tOne, tZero, ⟨0, by decide⟩, rfl, rfl, rfl⟩
      | 2, _ => exact ⟨tTwo, tZero, ⟨0, by decide⟩, rfl, rfl, rfl⟩

def cmIntTally : TallyExtension where
  G := Tally
  zero := .empty
  add := tAdd
  zero_add := tAdd_empty_left
  add_zero := tAdd_empty_right
  ι := id

theorem cm_int_drop_inv_tally :
    I_assoc cmIntTally ∧ ¬ I_inv cmIntTally ∧ I_hom cmIntTally ∧ I_inj cmIntTally ∧ I_gen cmIntTally := by
  refine ⟨tAdd_assoc, ?_, ⟨rfl, fun _ _ => rfl⟩, fun _ _ h => h, ?_⟩
  · intro hInv; obtain ⟨y, hy, _⟩ := hInv tOne; exact tally_no_neg_one ⟨y, hy⟩
  · intro x; exact ⟨x, .empty, .empty, rfl, rfl, rfl⟩

def cmIntExtraGen : TallyExtension where
  G := BalInt × Bool
  zero := (bZero, false)
  add := fun p q => (bAdd p.1 q.1, xor p.2 q.2)
  zero_add := fun ⟨a, b⟩ => Prod.ext (bAdd_zero_left a) (by cases b <;> rfl)
  add_zero := fun ⟨a, b⟩ => Prod.ext (bAdd_zero_right a) (by cases b <;> rfl)
  ι := fun n => (embedTally n, false)

theorem cm_int_drop_gen_extra :
    I_assoc cmIntExtraGen ∧ I_inv cmIntExtraGen ∧ I_hom cmIntExtraGen ∧
    I_inj cmIntExtraGen ∧ ¬ I_gen cmIntExtraGen := by
  refine ⟨?_, ?_, ⟨rfl, fun _ _ => rfl⟩, fun _ _ h => embedTally_inj (congrArg Prod.fst h), ?_⟩
  · intro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
    exact Prod.ext (bAdd_assoc a1 a2 a3) (by cases b1 <;> cases b2 <;> cases b3 <;> rfl)
  · intro ⟨a, b⟩
    refine ⟨(bNeg a, b), Prod.ext (bAdd_neg_right a) (by cases b <;> rfl),
                         Prod.ext (bAdd_neg_left a) (by cases b <;> rfl)⟩
  · intro hGen
    obtain ⟨_, _, ⟨_, yb⟩, h1, _, hEq⟩ := hGen (bZero, true)
    have hyb : yb = false := by
      have hs := congrArg Prod.snd h1
      cases yb <;> simp [cmIntExtraGen] at hs ⊢
    have htrue := congrArg Prod.snd hEq
    rw [hyb] at htrue
    exact Bool.noConfusion htrue

def cmIntShifted : TallyExtension where
  G := BalInt
  zero := bZero
  add := bAdd
  zero_add := bAdd_zero_left
  add_zero := bAdd_zero_right
  ι := fun n => embedTally (.extend n)

theorem cm_int_drop_hom_shifted :
    I_assoc cmIntShifted ∧ I_inv cmIntShifted ∧ ¬ I_hom cmIntShifted ∧
    I_inj cmIntShifted ∧ I_gen cmIntShifted := by
  refine ⟨bAdd_assoc, fun x => ⟨bNeg x, bAdd_neg_right x, bAdd_neg_left x⟩, ?_, ?_, ?_⟩
  · intro ⟨h0, _⟩; exact tally_sep .empty (embedTally_inj h0)
  · intro _ _ h; exact tally_inj (embedTally_inj h)
  · intro x
    obtain ⟨a, b, rfl⟩ := balInt_is_difference x
    refine ⟨a, b, bNeg (embedTally (.extend b)),
            bAdd_neg_right (embedTally (.extend b)),
            bAdd_neg_left (embedTally (.extend b)), ?_⟩
    show bAdd (embedTally a) (bNeg (embedTally b)) =
         bAdd (embedTally (.extend a)) (bNeg (embedTally (.extend b)))
    apply bMk_sound
    rw [tAdd_empty_right, tAdd_empty_right, tAdd_empty_left, tAdd_empty_left,
        tAdd_extend_right, tAdd_extend_left]

def bAddTweaked (x y : BalInt) : BalInt :=
  if x = bNegOne ∧ y = bNegOne then bMk .empty tThree else bAdd x y

theorem bAddTweaked_nonneg_left (a : Tally) (y : BalInt) :
    bAddTweaked (embedTally a) y = bAdd (embedTally a) y := by
  dsimp only [bAddTweaked]
  split
  · rename_i h; have h1 := congrArg balIntToSigned h.1; cases a <;> cases h1
  · rfl

theorem bAddTweaked_zero_right (x : BalInt) : bAddTweaked x bZero = x := by
  dsimp only [bAddTweaked]
  split
  · rename_i h; have h2 := congrArg balIntToSigned h.2; cases h2
  · exact bAdd_zero_right x

def cmIntNonAssoc : TallyExtension where
  G := BalInt
  zero := bZero
  add := bAddTweaked
  zero_add := fun x => by rw [← embedTally_zero, bAddTweaked_nonneg_left, embedTally_zero, bAdd_zero_left]
  add_zero := bAddTweaked_zero_right
  ι := embedTally

theorem cm_int_drop_assoc_loop :
    ¬ I_assoc cmIntNonAssoc ∧ I_inv cmIntNonAssoc ∧ I_hom cmIntNonAssoc ∧
    I_inj cmIntNonAssoc ∧ I_gen cmIntNonAssoc := by
  refine ⟨?_, ?_, ⟨rfl, fun a b => (bAddTweaked_nonneg_left a (embedTally b)).symm⟩,
          fun _ _ => embedTally_inj, ?_⟩
  · intro hAssoc
    have h := hAssoc bNegOne bNegOne bOne
    have hL : bAddTweaked (bAddTweaked bNegOne bNegOne) bOne = bMk .empty tTwo := by
      have h1 : bAddTweaked bNegOne bNegOne = bMk .empty tThree := by simp [bAddTweaked]
      rw [h1]; dsimp only [bAddTweaked]
      split
      · rename_i hc; have h2 := congrArg balIntToSigned hc.2; cases h2
      · exact bMk_sound rfl
    have hR : bAddTweaked bNegOne (bAddTweaked bNegOne bOne) = bNegOne := by
      have h1 : bAddTweaked bNegOne bOne = bZero := by
        dsimp only [bAddTweaked]; split
        · rename_i hc; have h2 := congrArg balIntToSigned hc.2; cases h2
        · exact bMk_sound rfl
      rw [h1, bAddTweaked_zero_right]
    change bAddTweaked (bAddTweaked bNegOne bNegOne) bOne =
           bAddTweaked bNegOne (bAddTweaked bNegOne bOne) at h
    rw [hL, hR] at h
    cases congrArg balIntToSigned h
  · intro x
    refine ⟨bNeg x, ?_, ?_⟩
    · change bAddTweaked x (bNeg x) = bZero; dsimp only [bAddTweaked]; split
      · rename_i hc; have hx := hc.1; have hnx := hc.2; rw [hx] at hnx; cases congrArg balIntToSigned hnx
      · exact bAdd_neg_right x
    · change bAddTweaked (bNeg x) x = bZero; dsimp only [bAddTweaked]; split
      · rename_i hc; have hx := hc.2; have hnx := hc.1; rw [hx] at hnx; cases congrArg balIntToSigned hnx
      · exact bAdd_neg_left x
  · intro x
    obtain ⟨a, b, rfl⟩ := balInt_is_difference x
    refine ⟨a, b, bNeg (embedTally b), ?_, ?_, ?_⟩
    · show bAddTweaked (embedTally b) (bNeg (embedTally b)) = bZero
      rw [bAddTweaked_nonneg_left]; exact bAdd_neg_right _
    · show bAddTweaked (bNeg (embedTally b)) (embedTally b) = bZero
      dsimp only [bAddTweaked]; split
      · rename_i hc; have hs := congrArg balIntToSigned hc.2; cases b <;> cases hs
      · exact bAdd_neg_left _
    · exact (bAddTweaked_nonneg_left a (bNeg (embedTally b))).symm

/-! ## 3.4 Explicit Integer Encodings and Finite-Range Accounting

The signed encoding uses three glyph types; the paired encoding uses two.
Their injectivity is proved. Absence of a negative balance from the `Tally`
image is a semantic obstruction, not a lower bound against all encodings over
an unchanged alphabet. Any exact fresh-glyph minimum needs a declared rival
class of grammars/readers in addition to these constructions.
-/

inductive SignedUnaryGlyph where
  | mark  : SignedUnaryGlyph
  | delim : SignedUnaryGlyph
  | minus : SignedUnaryGlyph
  deriving DecidableEq, Repr

def encodePosUnary : Tally → List SignedUnaryGlyph
  | .empty    => [.delim]
  | .extend n => .mark :: encodePosUnary n

theorem encodePosUnary_inj : ∀ m n : Tally, encodePosUnary m = encodePosUnary n → m = n
  | .empty, .empty, _ => rfl
  | .empty, .extend _, h => by cases h
  | .extend _, .empty, h => by cases h
  | .extend m, .extend n, h =>
      congrArg Tally.extend (encodePosUnary_inj m n (List.cons.inj h).2)

theorem encodePosUnary_prefix_free :
    ∀ m n : Tally, ∀ r₁ r₂ : List SignedUnaryGlyph,
      encodePosUnary m ++ r₁ = encodePosUnary n ++ r₂ → m = n ∧ r₁ = r₂
  | .empty, .empty, _, _, h => by
      simp only [encodePosUnary, List.cons_append, List.nil_append] at h
      exact ⟨rfl, (List.cons.inj h).2⟩
  | .empty, .extend _, _, _, h => by
      simp only [encodePosUnary, List.cons_append, List.nil_append] at h; cases h
  | .extend _, .empty, _, _, h => by
      simp only [encodePosUnary, List.cons_append, List.nil_append] at h; cases h
  | .extend m, .extend n, r₁, r₂, h => by
      simp only [encodePosUnary, List.cons_append] at h
      have ⟨hmn, hr⟩ := encodePosUnary_prefix_free m n r₁ r₂ (List.cons.inj h).2
      exact ⟨congrArg Tally.extend hmn, hr⟩

def encodeSignedUnaryAux : SignedInt → List SignedUnaryGlyph
  | .zero  => [.delim]
  | .pos n => .mark :: encodePosUnary n
  | .neg n => .minus :: .mark :: encodePosUnary n

def encodeSignedUnary (z : BalInt) : List SignedUnaryGlyph :=
  encodeSignedUnaryAux (balIntToSigned z)

theorem encodeSignedUnaryAux_inj : ∀ s₁ s₂ : SignedInt,
    encodeSignedUnaryAux s₁ = encodeSignedUnaryAux s₂ → s₁ = s₂
  | .zero, .zero, _ => rfl
  | .zero, .pos _, h => by cases h
  | .zero, .neg _, h => by cases h
  | .pos _, .zero, h => by cases h
  | .pos a, .pos b, h => congrArg SignedInt.pos (encodePosUnary_inj a b (List.cons.inj h).2)
  | .pos _, .neg _, h => by cases h
  | .neg _, .zero, h => by cases h
  | .neg _, .pos _, h => by cases h
  | .neg a, .neg b, h =>
      congrArg SignedInt.neg (encodePosUnary_inj a b (List.cons.inj (List.cons.inj h).2).2)

theorem encodeSignedUnaryAux_prefix_free :
    ∀ s₁ s₂ : SignedInt, ∀ r₁ r₂ : List SignedUnaryGlyph,
      encodeSignedUnaryAux s₁ ++ r₁ = encodeSignedUnaryAux s₂ ++ r₂ → s₁ = s₂ ∧ r₁ = r₂
  | .zero, .zero, _, _, h => by
      simp only [encodeSignedUnaryAux, List.cons_append, List.nil_append] at h
      exact ⟨rfl, (List.cons.inj h).2⟩
  | .zero, .pos _, _, _, h => by simp only [encodeSignedUnaryAux, List.cons_append, List.nil_append] at h; cases h
  | .zero, .neg _, _, _, h => by simp only [encodeSignedUnaryAux, List.cons_append, List.nil_append] at h; cases h
  | .pos _, .zero, _, _, h => by simp only [encodeSignedUnaryAux, List.cons_append, List.nil_append] at h; cases h
  | .pos a, .pos b, r₁, r₂, h => by
      simp only [encodeSignedUnaryAux, List.cons_append] at h
      have ⟨hab, hr⟩ := encodePosUnary_prefix_free a b r₁ r₂ (List.cons.inj h).2
      exact ⟨congrArg SignedInt.pos hab, hr⟩
  | .pos _, .neg _, _, _, h => by simp only [encodeSignedUnaryAux, List.cons_append] at h; cases h
  | .neg _, .zero, _, _, h => by simp only [encodeSignedUnaryAux, List.cons_append, List.nil_append] at h; cases h
  | .neg _, .pos _, _, _, h => by simp only [encodeSignedUnaryAux, List.cons_append] at h; cases h
  | .neg a, .neg b, r₁, r₂, h => by
      simp only [encodeSignedUnaryAux, List.cons_append] at h
      have ⟨hab, hr⟩ := encodePosUnary_prefix_free a b r₁ r₂ (List.cons.inj (List.cons.inj h).2).2
      exact ⟨congrArg SignedInt.neg hab, hr⟩

theorem encodeSignedUnary_inj (x y : BalInt)
    (h : encodeSignedUnary x = encodeSignedUnary y) : x = y := by
  have hs := encodeSignedUnaryAux_inj (balIntToSigned x) (balIntToSigned y) h
  rw [← signedToBalInt_balIntToSigned x, ← signedToBalInt_balIntToSigned y, hs]

/-- Minus one is absent from the old value image. This is not a lower bound over all encoders. -/
theorem neg_one_not_in_tally_image :
    ¬ ∃ n : Tally, embedTally n = bNegOne := by
  intro ⟨n, hn⟩
  cases n <;> cases congrArg balIntToSigned hn

def encodePairUnaryAux : SignedInt → List UnaryGlyph
  | .zero  => encodeUnary .empty ++ encodeUnary .empty
  | .pos a => encodeUnary (.extend a) ++ encodeUnary .empty
  | .neg b => encodeUnary .empty ++ encodeUnary (.extend b)

def encodePairUnary (z : BalInt) : List UnaryGlyph :=
  encodePairUnaryAux (balIntToSigned z)

theorem encodePairUnaryAux_prefix_free :
    ∀ s₁ s₂ : SignedInt, ∀ r₁ r₂ : List UnaryGlyph,
      encodePairUnaryAux s₁ ++ r₁ = encodePairUnaryAux s₂ ++ r₂ → s₁ = s₂ ∧ r₁ = r₂
  | .zero, .zero, r₁, r₂, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨_, h2⟩ := encodeUnary_prefix_free .empty .empty _ _ h
      have ⟨_, h3⟩ := encodeUnary_prefix_free .empty .empty r₁ r₂ h2
      exact ⟨rfl, h3⟩
  | .zero, .pos a, _, _, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨h1, _⟩ := encodeUnary_prefix_free .empty (.extend a) _ _ h
      cases h1
  | .zero, .neg b, _, _, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨_, h2⟩ := encodeUnary_prefix_free .empty .empty _ _ h
      have ⟨h3, _⟩ := encodeUnary_prefix_free .empty (.extend b) _ _ h2
      cases h3
  | .pos a, .zero, _, _, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨h1, _⟩ := encodeUnary_prefix_free (.extend a) .empty _ _ h
      cases h1
  | .pos a, .pos b, r₁, r₂, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨h1, h2⟩ := encodeUnary_prefix_free (.extend a) (.extend b) _ _ h
      have ⟨_, h3⟩ := encodeUnary_prefix_free .empty .empty r₁ r₂ h2
      exact ⟨congrArg SignedInt.pos (tally_inj h1), h3⟩
  | .pos a, .neg b, _, _, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨h1, _⟩ := encodeUnary_prefix_free (.extend a) .empty _ _ h
      cases h1
  | .neg a, .zero, _, _, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨_, h2⟩ := encodeUnary_prefix_free .empty .empty _ _ h
      have ⟨h3, _⟩ := encodeUnary_prefix_free (.extend a) .empty _ _ h2
      cases h3
  | .neg a, .pos b, _, _, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨h1, _⟩ := encodeUnary_prefix_free .empty (.extend b) _ _ h
      cases h1
  | .neg a, .neg b, r₁, r₂, h => by
      simp only [encodePairUnaryAux, List.append_assoc] at h
      have ⟨_, h2⟩ := encodeUnary_prefix_free .empty .empty _ _ h
      have ⟨h3, h4⟩ := encodeUnary_prefix_free (.extend a) (.extend b) r₁ r₂ h2
      exact ⟨congrArg SignedInt.neg (tally_inj h3), h4⟩

theorem encodePairUnary_inj (x y : BalInt)
    (h : encodePairUnary x = encodePairUnary y) : x = y := by
  have hApp : encodePairUnaryAux (balIntToSigned x) ++ [] =
              encodePairUnaryAux (balIntToSigned y) ++ [] := by simpa [encodePairUnary] using h
  have hs := (encodePairUnaryAux_prefix_free _ _ [] [] hApp).1
  rw [← signedToBalInt_balIntToSigned x, ← signedToBalInt_balIntToSigned y, hs]

def symmetricRange (M : Nat) (i : Fin (2 * M + 1)) : BalInt :=
  if i.val ≤ M then
    bMk (natToTally i.val) .empty
  else
    bMk .empty (natToTally (i.val - M))

theorem symmetricRange_inj (M : Nat) (i j : Fin (2 * M + 1))
    (h : symmetricRange M i = symmetricRange M j) : i = j := by
  unfold symmetricRange at h
  split at h <;> split at h
  · exact Fin.ext (natToTally_inj i.val j.val (embedTally_inj h))
  · rename_i hi hj
    have heq : balEquiv (natToTally i.val, .empty) (.empty, natToTally (j.val - M)) := Quotient.exact h
    dsimp only [balEquiv] at heq; rw [tAdd_empty_left] at heq
    cases hjSub : j.val - M with
    | zero => omega
    | succ k => rw [hjSub] at heq; exact False.elim (tally_sep _ heq)
  · rename_i hi hj
    have heq : balEquiv (.empty, natToTally (i.val - M)) (natToTally j.val, .empty) := Quotient.exact h
    dsimp only [balEquiv] at heq; rw [tAdd_empty_left] at heq
    cases hiSub : i.val - M with
    | zero => omega
    | succ k => rw [hiSub] at heq; exact False.elim (tally_sep _ heq.symm)
  · rename_i hi hj
    have heq : balEquiv (.empty, natToTally (i.val - M)) (.empty, natToTally (j.val - M)) := Quotient.exact h
    dsimp only [balEquiv] at heq; rw [tAdd_empty_left, tAdd_empty_left] at heq
    have hsub := natToTally_inj (j.val - M) (i.val - M) heq
    exact Fin.ext (by omega)

/-! ## 3.5 Post-construction comparison with conventional `Int` -/

def balIntToInt : BalInt → Int :=
  Quotient.lift
    (fun p => (tallyToNat p.1 : Int) - (tallyToNat p.2 : Int))
    (fun ⟨a, b⟩ ⟨c, d⟩ h => by
      dsimp only
      have h' : tAdd a d = tAdd c b := h
      have hn : tallyToNat a + tallyToNat d = tallyToNat c + tallyToNat b := by
        rw [← tallyToNat_add, ← tallyToNat_add, h']
      omega)

def intToBalInt : Int → BalInt
  | Int.ofNat n   => bMk (natToTally n) .empty
  | Int.negSucc n => bMk .empty (natToTally (n + 1))

theorem balIntToInt_intToBalInt (k : Int) : balIntToInt (intToBalInt k) = k := by
  cases k with
  | ofNat n =>
      show (tallyToNat (natToTally n) : Int) - (tallyToNat .empty : Int) = Int.ofNat n
      rw [tallyToNat_natToTally]; show (n : Int) - 0 = (n : Int); omega
  | negSucc n =>
      show (tallyToNat .empty : Int) - (tallyToNat (natToTally (n + 1)) : Int) = Int.negSucc n
      rw [tallyToNat_natToTally]; show (0 : Int) - ((n + 1 : Nat) : Int) = Int.negSucc n; omega

theorem intToBalInt_balIntToInt (z : BalInt) : intToBalInt (balIntToInt z) = z := by
  induction z using Quotient.ind with
  | _ p =>
    cases p with | mk a b =>
    show intToBalInt ((tallyToNat a : Int) - (tallyToNat b : Int)) = bMk a b
    cases h : ((tallyToNat a : Int) - (tallyToNat b : Int)) with
    | ofNat n =>
        show bMk (natToTally n) .empty = bMk a b
        apply bMk_sound
        have h' : (tallyToNat a : Int) - (tallyToNat b : Int) = (n : Int) := h
        have hn : n + tallyToNat b = tallyToNat a := by omega
        have ht : tAdd (natToTally n) b = a := by
          rw [← natToTally_tallyToNat (tAdd (natToTally n) b),
              tallyToNat_add, tallyToNat_natToTally, hn, natToTally_tallyToNat]
        rw [tAdd_empty_right]; exact ht
    | negSucc n =>
        show bMk .empty (natToTally (n + 1)) = bMk a b
        apply bMk_sound
        have h' : (tallyToNat a : Int) - (tallyToNat b : Int) = -((n + 1 : Nat) : Int) := h
        have hn : tallyToNat a + (n + 1) = tallyToNat b := by omega
        have ht : tAdd a (natToTally (n + 1)) = b := by
          rw [← natToTally_tallyToNat (tAdd a (natToTally (n + 1))),
              tallyToNat_add, tallyToNat_natToTally, hn, natToTally_tallyToNat]
        rw [tAdd_empty_left]; exact ht.symm

theorem balIntToInt_add (x y : BalInt) :
    balIntToInt (bAdd x y) = balIntToInt x + balIntToInt y := by
  induction x using Quotient.ind with
  | _ px => induction y using Quotient.ind with
    | _ py =>
      cases px with | mk a b => cases py with | mk c d =>
      show (tallyToNat (tAdd a c) : Int) - (tallyToNat (tAdd b d) : Int) =
           ((tallyToNat a : Int) - (tallyToNat b : Int)) +
           ((tallyToNat c : Int) - (tallyToNat d : Int))
      rw [tallyToNat_add, tallyToNat_add]; omega

theorem balIntToInt_neg (x : BalInt) :
    balIntToInt (bNeg x) = - balIntToInt x := by
  induction x using Quotient.ind with
  | _ p => cases p with | mk a b =>
    show (tallyToNat b : Int) - (tallyToNat a : Int) = - ((tallyToNat a : Int) - (tallyToNat b : Int))
    omega

theorem balIntToInt_mul (x y : BalInt) :
    balIntToInt (bMul x y) = balIntToInt x * balIntToInt y := by
  induction x using Quotient.ind with
  | _ px => induction y using Quotient.ind with
    | _ py =>
      cases px with | mk a b => cases py with | mk c d =>
      show (tallyToNat (tAdd (tMul a c) (tMul b d)) : Int) -
           (tallyToNat (tAdd (tMul a d) (tMul b c)) : Int) =
           ((tallyToNat a : Int) - (tallyToNat b : Int)) *
           ((tallyToNat c : Int) - (tallyToNat d : Int))
      rw [tallyToNat_add, tallyToNat_add, tallyToNat_mul, tallyToNat_mul, tallyToNat_mul, tallyToNat_mul]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      simp only [Int.natCast_add, Int.natCast_mul]
      omega

theorem balIntToInt_embed (n : Tally) :
    balIntToInt (embedTally n) = (tallyToNat n : Int) := by
  show (tallyToNat n : Int) - 0 = (tallyToNat n : Int); omega

theorem balInt_iso_int :
    (∀ k : Int, balIntToInt (intToBalInt k) = k) ∧
    (∀ z : BalInt, intToBalInt (balIntToInt z) = z) ∧
    (balIntToInt bZero = 0) ∧
    (balIntToInt bOne = 1) ∧
    (∀ x y : BalInt, balIntToInt (bAdd x y) = balIntToInt x + balIntToInt y) ∧
    (∀ x : BalInt, balIntToInt (bNeg x) = - balIntToInt x) ∧
    (∀ x y : BalInt, balIntToInt (bMul x y) = balIntToInt x * balIntToInt y) ∧
    (∀ n : Tally, balIntToInt (embedTally n) = (tallyToNat n : Int)) :=
  ⟨balIntToInt_intToBalInt, intToBalInt_balIntToInt, rfl, rfl,
   balIntToInt_add, balIntToInt_neg, balIntToInt_mul, balIntToInt_embed⟩

end SnInt

end ModIntegers

section ModGaussianIntegers

/-!
# ANA-001 S(n): a ring with a square root of minus one

Adapted from the supplied SnArithmetic.lean; source provenance is in provenance.json.
The host is Lean 4.33.0 with Init. See ANA-001_Sn.md for assumptions and scope.
-/


namespace SnComplex

open SnNat
open SnInt

/-! ## 4.1 Gaussian Integer Carrier `SnGauss` & Commutative Ring Structure -/

/-- Complex / Gaussian integer balance pair `(re, im)` over `BalInt` (`Z[i]`).
Retains analytic continuum completion `Q[i] → C` explicitly as a separate boundary. -/
structure SnGauss where
  re : BalInt
  im : BalInt
  deriving DecidableEq

theorem snGauss_ext {z w : SnGauss} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

theorem snGauss_ne_isApart : IsApart (fun x y : SnGauss => x ≠ y) where
  irrefl  := fun _ h => h rfl
  symm    := fun _ _ h => Ne.symm h
  cotrans := fun x y hxy z => by
    by_cases hxz : x = z
    · right; intro hzy; exact hxy (hxz.trans hzy)
    · left; exact hxz

def gZero : SnGauss := ⟨bZero, bZero⟩
def gOne  : SnGauss := ⟨bOne, bZero⟩
def gI    : SnGauss := ⟨bZero, bOne⟩

def gAdd (z w : SnGauss) : SnGauss := ⟨bAdd z.re w.re, bAdd z.im w.im⟩
def gNeg (z : SnGauss) : SnGauss := ⟨bNeg z.re, bNeg z.im⟩

def bSub (x y : BalInt) : BalInt := bAdd x (bNeg y)

def gMul (z w : SnGauss) : SnGauss :=
  ⟨bSub (bMul z.re w.re) (bMul z.im w.im), bAdd (bMul z.re w.im) (bMul z.im w.re)⟩

def gConj (z : SnGauss) : SnGauss := ⟨z.re, bNeg z.im⟩
def gNorm (z : SnGauss) : BalInt := bAdd (bMul z.re z.re) (bMul z.im z.im)

private theorem bSub_neg_neg (x y : BalInt) : bNeg (bSub x y) = bSub (bNeg x) (bNeg y) := by
  dsimp only [bSub]; rw [bNeg_bAdd]

private theorem bAdd_sub_assoc (a b c : BalInt) : bAdd (bAdd a b) (bNeg c) = bAdd a (bAdd b (bNeg c)) :=
  bAdd_assoc a b (bNeg c)

private theorem bBal_swap_mid (a b c d : BalInt) :
    bAdd (bAdd a b) (bAdd c d) = bAdd (bAdd a d) (bAdd c b) := by
  calc
    bAdd (bAdd a b) (bAdd c d)
        = bAdd a (bAdd b (bAdd c d)) := bAdd_assoc a b (bAdd c d)
    _   = bAdd a (bAdd b (bAdd d c)) := by rw [bAdd_comm c d]
    _   = bAdd a (bAdd (bAdd b d) c) := by rw [← bAdd_assoc b d c]
    _   = bAdd a (bAdd (bAdd d b) c) := by rw [bAdd_comm b d]
    _   = bAdd a (bAdd d (bAdd b c)) := by rw [bAdd_assoc d b c]
    _   = bAdd a (bAdd d (bAdd c b)) := by rw [bAdd_comm b c]
    _   = bAdd (bAdd a d) (bAdd c b) := (bAdd_assoc a d (bAdd c b)).symm

private theorem bBal_swap_inner (a b c d : BalInt) :
    bAdd (bAdd a b) (bAdd c d) = bAdd (bAdd a c) (bAdd b d) := by
  calc
    bAdd (bAdd a b) (bAdd c d)
        = bAdd a (bAdd (bAdd b c) d) := by rw [bAdd_assoc a b (bAdd c d), ← bAdd_assoc b c d]
    _   = bAdd a (bAdd (bAdd c b) d) := by rw [bAdd_comm b c]
    _   = bAdd (bAdd a c) (bAdd b d) := by rw [bAdd_assoc c b d, ← bAdd_assoc a c (bAdd b d)]

private theorem bMul_sub_left (x y z : BalInt) :
    bMul x (bSub y z) = bSub (bMul x y) (bMul x z) := by
  dsimp only [bSub]; rw [bMul_distrib_left, bMul_neg_right]

private theorem bMul_sub_right (x y z : BalInt) :
    bMul (bSub x y) z = bSub (bMul x z) (bMul y z) := by
  dsimp only [bSub]; rw [bMul_distrib_right, bMul_neg_left]

theorem gAdd_assoc (x y z : SnGauss) : gAdd (gAdd x y) z = gAdd x (gAdd y z) :=
  snGauss_ext (bAdd_assoc x.re y.re z.re) (bAdd_assoc x.im y.im z.im)

theorem gAdd_comm (x y : SnGauss) : gAdd x y = gAdd y x :=
  snGauss_ext (bAdd_comm x.re y.re) (bAdd_comm x.im y.im)

theorem gAdd_zero_right (x : SnGauss) : gAdd x gZero = x :=
  snGauss_ext (bAdd_zero_right x.re) (bAdd_zero_right x.im)

theorem gAdd_zero_left (x : SnGauss) : gAdd gZero x = x :=
  snGauss_ext (bAdd_zero_left x.re) (bAdd_zero_left x.im)

theorem gAdd_neg_right (x : SnGauss) : gAdd x (gNeg x) = gZero :=
  snGauss_ext (bAdd_neg_right x.re) (bAdd_neg_right x.im)

theorem gAdd_neg_left (x : SnGauss) : gAdd (gNeg x) x = gZero :=
  snGauss_ext (bAdd_neg_left x.re) (bAdd_neg_left x.im)

theorem gMul_comm (x y : SnGauss) : gMul x y = gMul y x := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gMul, bSub]; rw [bMul_comm x.re y.re, bMul_comm x.im y.im]
  · dsimp only [gMul]; rw [bMul_comm x.re y.im, bMul_comm x.im y.re, bAdd_comm]

theorem gMul_zero_right (x : SnGauss) : gMul x gZero = gZero := by
  refine snGauss_ext ?_ ?_ <;>
    simp only [gMul, gZero, bSub, bMul_zero_right, bAdd_zero_right]; rfl

theorem gMul_zero_left (x : SnGauss) : gMul gZero x = gZero :=
  (gMul_comm gZero x).trans (gMul_zero_right x)

theorem gMul_one_right (x : SnGauss) : gMul x gOne = x := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gMul, gOne, bSub]
    rw [bMul_one_right, bMul_zero_right]; have : bNeg bZero = bZero := rfl; rw [this, bAdd_zero_right]
  · dsimp only [gMul, gOne]
    rw [bMul_zero_right, bMul_one_right, bAdd_zero_left]

theorem gMul_one_left (x : SnGauss) : gMul gOne x = x :=
  (gMul_comm gOne x).trans (gMul_one_right x)

theorem gMul_distrib_left (x y z : SnGauss) :
    gMul x (gAdd y z) = gAdd (gMul x y) (gMul x z) := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gMul, gAdd, bSub]
    rw [bMul_distrib_left, bMul_distrib_left, bNeg_bAdd]
    exact bBal_swap_inner (bMul x.re y.re) (bMul x.re z.re) (bNeg (bMul x.im y.im)) (bNeg (bMul x.im z.im))
  · dsimp only [gMul, gAdd]
    rw [bMul_distrib_left, bMul_distrib_left]
    exact bBal_swap_inner (bMul x.re y.im) (bMul x.re z.im) (bMul x.im y.re) (bMul x.im z.re)

theorem gMul_distrib_right (x y z : SnGauss) :
    gMul (gAdd x y) z = gAdd (gMul x z) (gMul y z) := by
  rw [gMul_comm (gAdd x y) z, gMul_distrib_left, gMul_comm z x, gMul_comm z y]

theorem gMul_assoc (x y z : SnGauss) : gMul (gMul x y) z = gMul x (gMul y z) := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gMul, bSub]
    simp only [bMul_distrib_left, bMul_distrib_right, bMul_neg_left, bMul_neg_right,
               bNeg_bAdd, bMul_assoc]
    calc
      bAdd (bAdd (bMul x.re (bMul y.re z.re)) (bNeg (bMul x.im (bMul y.im z.re))))
           (bAdd (bNeg (bMul x.re (bMul y.im z.im))) (bNeg (bMul x.im (bMul y.re z.im))))
          = bAdd (bAdd (bMul x.re (bMul y.re z.re)) (bNeg (bMul x.re (bMul y.im z.im))))
                 (bAdd (bNeg (bMul x.im (bMul y.im z.re))) (bNeg (bMul x.im (bMul y.re z.im)))) :=
              bBal_swap_inner _ _ _ _
      _   = bAdd (bAdd (bMul x.re (bMul y.re z.re)) (bNeg (bMul x.re (bMul y.im z.im))))
                 (bAdd (bNeg (bMul x.im (bMul y.re z.im))) (bNeg (bMul x.im (bMul y.im z.re)))) := by
              rw [bAdd_comm (bNeg (bMul x.im (bMul y.im z.re))) (bNeg (bMul x.im (bMul y.re z.im)))]
  · dsimp only [gMul, bSub]
    simp only [bMul_distrib_left, bMul_distrib_right, bMul_neg_left, bMul_neg_right, bMul_assoc]
    calc
      bAdd (bAdd (bMul x.re (bMul y.re z.im)) (bNeg (bMul x.im (bMul y.im z.im))))
           (bAdd (bMul x.re (bMul y.im z.re)) (bMul x.im (bMul y.re z.re)))
          = bAdd (bAdd (bMul x.re (bMul y.re z.im)) (bMul x.re (bMul y.im z.re)))
                 (bAdd (bNeg (bMul x.im (bMul y.im z.im))) (bMul x.im (bMul y.re z.re))) :=
              bBal_swap_inner _ _ _ _
      _   = bAdd (bAdd (bMul x.re (bMul y.re z.im)) (bMul x.re (bMul y.im z.re)))
                 (bAdd (bMul x.im (bMul y.re z.re)) (bNeg (bMul x.im (bMul y.im z.im)))) := by
              rw [bAdd_comm (bNeg (bMul x.im (bMul y.im z.im))) (bMul x.im (bMul y.re z.re))]

/-! ## 4.2 Embedding, Quadratic Resolution, Conjugation, Norm, Integral Domain, Boundary to `Q[i]` -/

def embedInt (a : BalInt) : SnGauss := ⟨a, bZero⟩

theorem embedInt_inj {a b : BalInt} (h : embedInt a = embedInt b) : a = b :=
  congrArg SnGauss.re h

theorem embedInt_zero : embedInt bZero = gZero := rfl
theorem embedInt_one  : embedInt bOne = gOne := rfl

theorem embedInt_add (a b : BalInt) : embedInt (bAdd a b) = gAdd (embedInt a) (embedInt b) :=
  snGauss_ext rfl (bAdd_zero_right bZero).symm

theorem embedInt_mul (a b : BalInt) : embedInt (bMul a b) = gMul (embedInt a) (embedInt b) := by
  refine snGauss_ext ?_ ?_
  · dsimp only [embedInt, gMul, bSub]
    have hz0 : bNeg bZero = bZero := rfl
    rw [bMul_zero_right, hz0, bAdd_zero_right]
  · dsimp only [embedInt, gMul]
    rw [bMul_zero_right, bMul_zero_left, bAdd_zero_right]

theorem embedInt_neg (a : BalInt) : embedInt (bNeg a) = gNeg (embedInt a) :=
  snGauss_ext rfl rfl

/-- **Resolution of the quadratic obstruction:** `i^2 + 1 = 0` inside `SnGauss`. -/
theorem gI_sq_add_one : gAdd (gMul gI gI) gOne = gZero := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gAdd, gMul, gI, gOne, gZero, bSub]
    rw [bMul_zero_left, bMul_one_right, bAdd_zero_left, bAdd_neg_left]
  · dsimp only [gAdd, gMul, gI, gOne, gZero]
    rw [bMul_zero_left, bMul_zero_right, bAdd_zero_left, bAdd_zero_right]

theorem gI_sq_eq_neg_one : gMul gI gI = gNeg gOne := by
  have h := congrArg (fun u => gAdd u (gNeg gOne)) gI_sq_add_one
  rw [gAdd_assoc, gAdd_neg_right, gAdd_zero_right, gAdd_zero_left] at h
  exact h

theorem gConj_involutive (z : SnGauss) : gConj (gConj z) = z :=
  snGauss_ext rfl (bNeg_bNeg z.im)

theorem gConj_add (z w : SnGauss) : gConj (gAdd z w) = gAdd (gConj z) (gConj w) :=
  snGauss_ext rfl (bNeg_bAdd z.im w.im)

theorem gConj_mul (z w : SnGauss) : gConj (gMul z w) = gMul (gConj z) (gConj w) := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gConj, gMul, bSub]
    rw [bMul_neg_left, bMul_neg_right, bNeg_bNeg]
  · dsimp only [gConj, gMul]
    rw [bMul_neg_right, bMul_neg_left, bNeg_bAdd]

theorem gMul_conj_eq_norm (z : SnGauss) : gMul z (gConj z) = embedInt (gNorm z) := by
  refine snGauss_ext ?_ ?_
  · dsimp only [gMul, gConj, gNorm, embedInt, bSub]
    rw [bMul_neg_right, bNeg_bNeg]
  · dsimp only [gMul, gConj, embedInt]
    rw [bMul_neg_right, bMul_comm z.im z.re, bAdd_neg_left]

theorem gNorm_mul (z w : SnGauss) : gNorm (gMul z w) = bMul (gNorm z) (gNorm w) := by
  have h1 : embedInt (gNorm (gMul z w)) = gMul (gMul z w) (gConj (gMul z w)) :=
    (gMul_conj_eq_norm (gMul z w)).symm
  have h2 : gMul (gMul z w) (gConj (gMul z w)) = embedInt (bMul (gNorm z) (gNorm w)) := by
    calc
      gMul (gMul z w) (gConj (gMul z w))
          = gMul (gMul z w) (gMul (gConj z) (gConj w)) := by rw [gConj_mul]
      _   = gMul (gMul z (gConj z)) (gMul w (gConj w)) := by
              rw [gMul_assoc, ← gMul_assoc w (gConj z) (gConj w), gMul_comm w (gConj z),
                  gMul_assoc (gConj z) w (gConj w), ← gMul_assoc z (gConj z) _]
      _   = gMul (embedInt (gNorm z)) (embedInt (gNorm w)) := by
              rw [gMul_conj_eq_norm z, gMul_conj_eq_norm w]
      _   = embedInt (bMul (gNorm z) (gNorm w)) := (embedInt_mul (gNorm z) (gNorm w)).symm
  exact embedInt_inj (h1.trans h2)

theorem gNorm_eq_zero_iff (z : SnGauss) : gNorm z = bZero ↔ z = gZero := by
  constructor
  · intro h
    have ⟨hre, him⟩ := (balInt_sq_add_sq_eq_zero_iff z.re z.im).mp h
    exact snGauss_ext hre him
  · intro hz; rw [hz]; rfl

theorem snGauss_no_zero_divisors (z w : SnGauss) :
    gMul z w = gZero → z = gZero ∨ w = gZero := by
  intro h
  have hn : gNorm (gMul z w) = bZero := by rw [h]; rfl
  rw [gNorm_mul, balInt_mul_eq_zero_iff] at hn
  cases hn with
  | inl hz => exact Or.inl ((gNorm_eq_zero_iff z).mp hz)
  | inr hw => exact Or.inr ((gNorm_eq_zero_iff w).mp hw)

/-- **Explicit boundary separating `Z[i]` from `Q[i]` and analytic `C`:**
`2 * z = 1` has NO solution in `SnGauss`. -/
theorem snGauss_no_half : ¬ ∃ z : SnGauss, gMul (embedInt bTwo) z = gOne := by
  rintro ⟨z, hz⟩
  have hre := congrArg SnGauss.re hz
  dsimp only [embedInt, gMul, gOne, bSub] at hre
  rw [bMul_zero_left] at hre
  have hzero : bNeg bZero = bZero := rfl
  rw [hzero, bAdd_zero_right] at hre
  have hint := congrArg balIntToInt hre
  rw [balIntToInt_mul] at hint
  have htwo : balIntToInt bTwo = 2 := rfl
  have hone : balIntToInt bOne = 1 := rfl
  rw [htwo, hone] at hint
  omega

/-! ## 4.3 Universal Property and Declared Comparison Class (`B_Gauss`)

The universal map is unique among ring maps extending the supplied integer
homomorphism and sending `gI` to the specified root `j`. This does not assert
uniqueness when that root or the preserved embedding is allowed to change.
-/

structure CommRingStruct (T : Type) where
  zero     : T
  one      : T
  add      : T → T → T
  neg      : T → T
  mul      : T → T → T
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm  : ∀ x y, add x y = add y x
  add_neg  : ∀ x, add x (neg x) = zero
  neg_add  : ∀ x, add (neg x) x = zero
  one_mul  : ∀ x, mul one x = x
  mul_one  : ∀ x, mul x one = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm  : ∀ x y, mul x y = mul y x
  distrib_l : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  distrib_r : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)

private theorem ring_zero_mul {T : Type} (R : CommRingStruct T) (x : T) : R.mul R.zero x = R.zero := by
  have h1 : R.mul (R.add R.zero R.zero) x = R.add (R.mul R.zero x) (R.mul R.zero x) :=
    R.distrib_r R.zero R.zero x
  rw [R.zero_add] at h1
  have h2 := congrArg (fun u => R.add u (R.neg (R.mul R.zero x))) h1
  rw [R.add_neg, R.add_assoc, R.add_neg, R.add_zero] at h2
  exact h2.symm

private theorem ring_mul_zero {T : Type} (R : CommRingStruct T) (x : T) : R.mul x R.zero = R.zero := by
  rw [R.mul_comm]; exact ring_zero_mul R x

private theorem ring_neg_mul {T : Type} (R : CommRingStruct T) (x y : T) :
    R.mul (R.neg x) y = R.neg (R.mul x y) := by
  have h1 : R.add (R.mul x y) (R.mul (R.neg x) y) = R.zero := by
    rw [← R.distrib_r, R.add_neg, ring_zero_mul]
  have h2 := congrArg (R.add (R.neg (R.mul x y))) h1
  rw [← R.add_assoc, R.neg_add, R.zero_add, R.add_zero] at h2
  exact h2

private theorem ring_mul_neg {T : Type} (R : CommRingStruct T) (x y : T) :
    R.mul x (R.neg y) = R.neg (R.mul x y) := by
  rw [R.mul_comm, ring_neg_mul, R.mul_comm]

private theorem ring_neg_neg {T : Type} (R : CommRingStruct T) (x : T) :
    R.neg (R.neg x) = x := by
  have h1 : R.add (R.neg x) x = R.zero := R.neg_add x
  have h2 := congrArg (R.add (R.neg (R.neg x))) h1
  rw [← R.add_assoc, R.neg_add, R.zero_add, R.add_zero] at h2
  exact h2.symm

private theorem ring_swap_mid {T : Type} (R : CommRingStruct T) (a b c d : T) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  calc
    R.add (R.add a b) (R.add c d)
        = R.add a (R.add (R.add b c) d) := by rw [R.add_assoc a b (R.add c d), ← R.add_assoc b c d]
    _   = R.add a (R.add (R.add c b) d) := by rw [R.add_comm b c]
    _   = R.add (R.add a c) (R.add b d) := by rw [R.add_assoc c b d, ← R.add_assoc a c (R.add b d)]

theorem snGauss_universal_property {T : Type} (R : CommRingStruct T)
    (φ : BalInt → T)
    (h0 : φ bZero = R.zero) (h1 : φ bOne = R.one)
    (hadd : ∀ a b, φ (bAdd a b) = R.add (φ a) (φ b))
    (hmul : ∀ a b, φ (bMul a b) = R.mul (φ a) (φ b))
    (j : T) (hj : R.add (R.mul j j) R.one = R.zero) :
    ∃ Φ : SnGauss → T,
      (Φ gZero = R.zero ∧ Φ gOne = R.one) ∧
      (∀ x y, Φ (gAdd x y) = R.add (Φ x) (Φ y)) ∧
      (∀ x y, Φ (gMul x y) = R.mul (Φ x) (Φ y)) ∧
      (∀ a, Φ (embedInt a) = φ a) ∧
      (Φ gI = j) ∧
      (∀ Ψ : SnGauss → T,
        (∀ x y, Ψ (gAdd x y) = R.add (Ψ x) (Ψ y)) →
        (∀ x y, Ψ (gMul x y) = R.mul (Ψ x) (Ψ y)) →
        (∀ a, Ψ (embedInt a) = φ a) →
        Ψ gI = j →
        ∀ z, Ψ z = Φ z) := by
  let Φ : SnGauss → T := fun z => R.add (φ z.re) (R.mul (φ z.im) j)
  have hneg : ∀ a, φ (bNeg a) = R.neg (φ a) := by
    intro a
    have ha : R.add (φ a) (φ (bNeg a)) = R.zero := by rw [← hadd, bAdd_neg_right, h0]
    have hb := congrArg (R.add (R.neg (φ a))) ha
    rw [← R.add_assoc, R.neg_add, R.zero_add, R.add_zero] at hb
    exact hb
  have hjj : R.mul j j = R.neg R.one := by
    have ha := congrArg (fun u => R.add u (R.neg R.one)) hj
    rw [R.add_assoc, R.add_neg, R.add_zero, R.zero_add] at ha
    exact ha
  have hΦzero : Φ gZero = R.zero := by
    dsimp only [Φ, gZero]; rw [h0, ring_zero_mul R, R.add_zero]
  have hΦone : Φ gOne = R.one := by
    dsimp only [Φ, gOne]; rw [h1, h0, ring_zero_mul R, R.add_zero]
  have hΦadd : ∀ x y, Φ (gAdd x y) = R.add (Φ x) (Φ y) := by
    intro x y
    dsimp only [Φ, gAdd]
    rw [hadd x.re y.re, hadd x.im y.im, R.distrib_r]
    exact ring_swap_mid R (φ x.re) (φ y.re) (R.mul (φ x.im) j) (R.mul (φ y.im) j)
  have hΦmul : ∀ x y, Φ (gMul x y) = R.mul (Φ x) (Φ y) := by
    intro x y
    dsimp only [Φ, gMul, bSub]
    rw [hadd, hneg, hmul, hmul, hadd, hmul, hmul, R.distrib_r]
    have h4 : R.mul (R.mul (φ x.im) j) (R.mul (φ y.im) j) = R.neg (R.mul (φ x.im) (φ y.im)) := by
      calc
        R.mul (R.mul (φ x.im) j) (R.mul (φ y.im) j)
            = R.mul (φ x.im) (R.mul j (R.mul (φ y.im) j)) := R.mul_assoc _ _ _
        _   = R.mul (φ x.im) (R.mul (R.mul j (φ y.im)) j) := by rw [R.mul_assoc j (φ y.im) j]
        _   = R.mul (φ x.im) (R.mul (R.mul (φ y.im) j) j) := by rw [R.mul_comm j (φ y.im)]
        _   = R.mul (φ x.im) (R.mul (φ y.im) (R.mul j j)) := by rw [R.mul_assoc (φ y.im) j j]
        _   = R.mul (φ x.im) (R.mul (φ y.im) (R.neg R.one)) := by rw [hjj]
        _   = R.mul (φ x.im) (R.neg (R.mul (φ y.im) R.one)) := by rw [ring_mul_neg]
        _   = R.mul (φ x.im) (R.neg (φ y.im)) := by rw [R.mul_one]
        _   = R.neg (R.mul (φ x.im) (φ y.im)) := ring_mul_neg R _ _
    have h2 : R.mul (φ x.re) (R.mul (φ y.im) j) = R.mul (R.mul (φ x.re) (φ y.im)) j :=
      (R.mul_assoc (φ x.re) (φ y.im) j).symm
    have h3 : R.mul (R.mul (φ x.im) j) (φ y.re) = R.mul (R.mul (φ x.im) (φ y.re)) j := by
      rw [R.mul_assoc, R.mul_comm j (φ y.re), ← R.mul_assoc]
    symm
    calc
      R.mul (R.add (φ x.re) (R.mul (φ x.im) j)) (R.add (φ y.re) (R.mul (φ y.im) j))
          = R.add (R.mul (φ x.re) (R.add (φ y.re) (R.mul (φ y.im) j)))
                  (R.mul (R.mul (φ x.im) j) (R.add (φ y.re) (R.mul (φ y.im) j))) := R.distrib_r _ _ _
      _   = R.add (R.add (R.mul (φ x.re) (φ y.re)) (R.mul (φ x.re) (R.mul (φ y.im) j)))
                  (R.add (R.mul (R.mul (φ x.im) j) (φ y.re))
                         (R.mul (R.mul (φ x.im) j) (R.mul (φ y.im) j))) := by
              rw [R.distrib_l, R.distrib_l]
      _   = R.add (R.add (R.mul (φ x.re) (φ y.re)) (R.mul (R.mul (φ x.re) (φ y.im)) j))
                  (R.add (R.mul (R.mul (φ x.im) (φ y.re)) j)
                         (R.neg (R.mul (φ x.im) (φ y.im)))) := by
              rw [h2, h3, h4]
      _   = R.add (R.add (R.mul (φ x.re) (φ y.re)) (R.neg (R.mul (φ x.im) (φ y.im))))
                  (R.add (R.mul (R.mul (φ x.re) (φ y.im)) j)
                         (R.mul (R.mul (φ x.im) (φ y.re)) j)) := by
              rw [R.add_comm (R.mul (R.mul (φ x.im) (φ y.re)) j) (R.neg (R.mul (φ x.im) (φ y.im)))]
              exact ring_swap_mid R _ _ _ _
  have hΦemb : ∀ a, Φ (embedInt a) = φ a := by
    intro a; dsimp only [Φ, embedInt]; rw [h0, ring_zero_mul R, R.add_zero]
  have hΦi : Φ gI = j := by
    dsimp only [Φ, gI]; rw [h0, h1, R.zero_add, R.one_mul]
  refine ⟨Φ, ⟨hΦzero, hΦone⟩, hΦadd, hΦmul, hΦemb, hΦi, ?_⟩
  intro Ψ hΨadd hΨmul hΨemb hΨi z
  have hz : z = gAdd (embedInt z.re) (gMul (embedInt z.im) gI) := by
    refine snGauss_ext ?_ ?_
    · dsimp only [gAdd, embedInt, gMul, gI, bSub]
      rw [bMul_zero_right, bMul_zero_left]
      have hz0 : bNeg bZero = bZero := rfl
      rw [hz0, bAdd_zero_right, bAdd_zero_right]
    · dsimp only [gAdd, embedInt, gMul, gI]
      rw [bMul_one_right, bMul_zero_left, bAdd_zero_right, bAdd_zero_left]
  have hlw : Ψ z = Ψ (gAdd (embedInt z.re) (gMul (embedInt z.im) gI)) := congrArg Ψ hz
  rw [hlw, hΨadd, hΨmul, hΨemb, hΨemb, hΨi]

/-! ### Declared Demand Basis `B_Gauss = {C_hom, C_inj, C_quad, C_gen}`

The four countermodels test omission of these bundled conditions within
`IntRingExtension`; they do not establish a globally shortest axiom system.
-/

structure IntRingExtension where
  T : Type
  R : CommRingStruct T
  ι : BalInt → T
  j : T

def C_hom (E : IntRingExtension) : Prop :=
  E.ι bZero = E.R.zero ∧
  E.ι bOne = E.R.one ∧
  (∀ a b, E.ι (bAdd a b) = E.R.add (E.ι a) (E.ι b)) ∧
  (∀ a b, E.ι (bMul a b) = E.R.mul (E.ι a) (E.ι b))

def C_inj (E : IntRingExtension) : Prop :=
  ∀ a b, E.ι a = E.ι b → a = b

def C_quad (E : IntRingExtension) : Prop :=
  E.R.add (E.R.mul E.j E.j) E.R.one = E.R.zero

def C_gen (E : IntRingExtension) : Prop :=
  ∀ x : E.T, ∃ a b : BalInt, x = E.R.add (E.ι a) (E.R.mul (E.ι b) E.j)

theorem bGauss_sufficient (E : IntRingExtension)
    (hHom : C_hom E) (hInj : C_inj E) (hQuad : C_quad E) (hGen : C_gen E) :
    ∃ Φ : SnGauss → E.T,
      (∀ x y, Φ (gAdd x y) = E.R.add (Φ x) (Φ y)) ∧
      (∀ x y, Φ (gMul x y) = E.R.mul (Φ x) (Φ y)) ∧
      (∀ a, Φ (embedInt a) = E.ι a) ∧
      (Φ gI = E.j) ∧
      (∀ z w, Φ z = Φ w → z = w) ∧
      (∀ y : E.T, ∃ z : SnGauss, Φ z = y) := by
  obtain ⟨Φ, _, hΦadd, hΦmul, hΦemb, hΦi, _⟩ :=
    snGauss_universal_property E.R E.ι hHom.1 hHom.2.1 hHom.2.2.1 hHom.2.2.2 E.j hQuad
  have hΦdef : ∀ z : SnGauss, Φ z = E.R.add (E.ι z.re) (E.R.mul (E.ι z.im) E.j) := by
    intro z
    have hz : z = gAdd (embedInt z.re) (gMul (embedInt z.im) gI) := by
      refine snGauss_ext ?_ ?_
      · dsimp only [gAdd, embedInt, gMul, gI, bSub]
        rw [bMul_zero_right, bMul_zero_left]
        have hz0 : bNeg bZero = bZero := rfl
        rw [hz0, bAdd_zero_right, bAdd_zero_right]
      · dsimp only [gAdd, embedInt, gMul, gI]
        rw [bMul_one_right, bMul_zero_left, bAdd_zero_right, bAdd_zero_left]
    have hlw : Φ z = Φ (gAdd (embedInt z.re) (gMul (embedInt z.im) gI)) := congrArg Φ hz
    rw [hlw, hΦadd, hΦmul, hΦemb, hΦemb, hΦi]
  refine ⟨Φ, hΦadd, hΦmul, hΦemb, hΦi, ?_, ?_⟩
  · intro z w hzw
    let d : SnGauss := gAdd z (gNeg w)
    have hnegΦ : ∀ u, Φ (gNeg u) = E.R.neg (Φ u) := by
      intro u
      have hz0 : E.R.add (Φ u) (Φ (gNeg u)) = E.R.zero := by
        rw [← hΦadd, gAdd_neg_right]
        exact (hΦemb bZero).trans hHom.1
      have hstep := congrArg (E.R.add (E.R.neg (Φ u))) hz0
      rw [← E.R.add_assoc, E.R.neg_add, E.R.zero_add, E.R.add_zero] at hstep
      exact hstep
    have hΦsub : Φ d = E.R.zero := by
      dsimp only [d]; rw [hΦadd, hnegΦ, hzw, E.R.add_neg]
    have hnormZero : E.ι (gNorm d) = E.R.zero := by
      have hΦconj : Φ (gMul d (gConj d)) = E.R.zero := by
        rw [hΦmul, hΦsub, ring_zero_mul]
      rwa [gMul_conj_eq_norm, hΦemb] at hΦconj
    rw [← hHom.1] at hnormZero
    have hd0 : d = gZero := (gNorm_eq_zero_iff d).mp (hInj _ _ hnormZero)
    have hz : z = gAdd d w := by
      dsimp only [d]; rw [gAdd_assoc, gAdd_neg_left, gAdd_zero_right]
    rw [hz, hd0, gAdd_zero_left]
  · intro y
    obtain ⟨a, b, rfl⟩ := hGen y
    exact ⟨⟨a, b⟩, hΦdef ⟨a, b⟩⟩

/-- Countermodel G1 (drop `C_inj`): finite field `F_5` (`Fin 5`) with `j = 2` (`2^2 + 1 = 0 mod 5`). -/
def fin5Ring : CommRingStruct (Fin 5) where
  zero := ⟨0, by decide⟩
  one  := ⟨1, by decide⟩
  add  := fun x y => ⟨(x.val + y.val) % 5, Nat.mod_lt _ (by decide)⟩
  neg  := fun x => ⟨(5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩
  mul  := fun x y => ⟨(x.val * y.val) % 5, Nat.mod_lt _ (by decide)⟩
  zero_add := fun x => by cases x; apply Fin.ext; dsimp only; omega
  add_zero := fun x => by cases x; apply Fin.ext; dsimp only; omega
  add_assoc := fun x y z => by cases x; cases y; cases z; apply Fin.ext; dsimp only; omega
  add_comm := fun x y => by cases x; cases y; apply Fin.ext; dsimp only; omega
  add_neg := fun x => by cases x; apply Fin.ext; dsimp only; omega
  neg_add := fun x => by cases x; apply Fin.ext; dsimp only; omega
  one_mul := fun x => by cases x; apply Fin.ext; dsimp only; omega
  mul_one := fun x => by cases x; apply Fin.ext; dsimp only; omega
  mul_assoc := fun x y z => by
    cases x with | mk vx hx =>
    cases y with | mk vy hy =>
    cases z with | mk vz hz =>
    apply Fin.ext; dsimp only
    have hL : vx * vy % 5 * vz % 5 = vx * vy * vz % 5 := by
      rw [Nat.mul_mod (vx * vy % 5) vz 5, Nat.mod_mod]
      exact (Nat.mul_mod (vx * vy) vz 5).symm
    have hR : vx * (vy * vz % 5) % 5 = vx * (vy * vz) % 5 := by
      rw [Nat.mul_mod vx (vy * vz % 5) 5, Nat.mod_mod]
      exact (Nat.mul_mod vx (vy * vz) 5).symm
    rw [hL, hR, Nat.mul_assoc]
  mul_comm := fun x y => by cases x; cases y; apply Fin.ext; dsimp only; rw [Nat.mul_comm]
  distrib_l := fun x y z => by
    cases x with | mk vx hx =>
    cases y with | mk vy hy =>
    cases z with | mk vz hz =>
    apply Fin.ext; dsimp only
    have hL : vx * ((vy + vz) % 5) % 5 = vx * (vy + vz) % 5 := by
      rw [Nat.mul_mod vx ((vy + vz) % 5) 5, Nat.mod_mod]
      exact (Nat.mul_mod vx (vy + vz) 5).symm
    have hR : (vx * vy % 5 + vx * vz % 5) % 5 = (vx * vy + vx * vz) % 5 :=
      (Nat.add_mod (vx * vy) (vx * vz) 5).symm
    rw [hL, hR, Nat.mul_add]
  distrib_r := fun x y z => by
    cases x with | mk vx hx =>
    cases y with | mk vy hy =>
    cases z with | mk vz hz =>
    apply Fin.ext; dsimp only
    have hL : (vx + vy) % 5 * vz % 5 = (vx + vy) * vz % 5 := by
      rw [Nat.mul_mod ((vx + vy) % 5) vz 5, Nat.mod_mod]
      exact (Nat.mul_mod (vx + vy) vz 5).symm
    have hR : (vx * vz % 5 + vy * vz % 5) % 5 = (vx * vz + vy * vz) % 5 :=
      (Nat.add_mod (vx * vz) (vy * vz) 5).symm
    rw [hL, hR, Nat.add_mul]

def balIntMod5 (x : BalInt) : Fin 5 :=
  ⟨Int.toNat (balIntToInt x % 5), by
    have h0 : 0 ≤ balIntToInt x % 5 := Int.emod_nonneg _ (by decide)
    have h5 : balIntToInt x % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
    omega⟩

def cmGaussZ5 : IntRingExtension where
  T := Fin 5
  R := fin5Ring
  ι := balIntMod5
  j := ⟨2, by decide⟩

theorem cm_gauss_drop_inj_z5 :
    C_hom cmGaussZ5 ∧ ¬ C_inj cmGaussZ5 ∧ C_quad cmGaussZ5 ∧ C_gen cmGaussZ5 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply Fin.ext; rfl
  · apply Fin.ext; rfl
  · intro a b
    apply Fin.ext
    dsimp only [cmGaussZ5, balIntMod5, fin5Ring]
    rw [balIntToInt_add]
    have ha0 : 0 ≤ balIntToInt a % 5 := Int.emod_nonneg _ (by decide)
    have hb0 : 0 ≤ balIntToInt b % 5 := Int.emod_nonneg _ (by decide)
    have hmod : (balIntToInt a + balIntToInt b) % 5 = (balIntToInt a % 5 + balIntToInt b % 5) % 5 :=
      Int.add_emod (balIntToInt a) (balIntToInt b) 5
    omega
  · intro a b
    apply Fin.ext
    dsimp only [cmGaussZ5, balIntMod5, fin5Ring]
    rw [balIntToInt_mul]
    have ha0 : 0 ≤ balIntToInt a % 5 := Int.emod_nonneg _ (by decide)
    have hb0 : 0 ≤ balIntToInt b % 5 := Int.emod_nonneg _ (by decide)
    have h0 : 0 ≤ (balIntToInt a * balIntToInt b) % 5 := Int.emod_nonneg _ (by decide)
    apply Int.ofNat.inj
    change ((Int.toNat ((balIntToInt a * balIntToInt b) % 5) : Nat) : Int) =
           (((Int.toNat (balIntToInt a % 5) * Int.toNat (balIntToInt b % 5)) % 5 : Nat) : Int)
    have h5c : ((5 : Nat) : Int) = 5 := rfl
    rw [Int.toNat_of_nonneg h0, Int.natCast_emod, Int.natCast_mul,
        Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0, h5c,
        ← Int.mul_emod (balIntToInt a) (balIntToInt b) 5]
  · intro hInj
    have h5 : balIntMod5 bZero = balIntMod5 (embedTally (natToTally 5)) := by apply Fin.ext; rfl
    have heq := hInj bZero (embedTally (natToTally 5)) h5
    exact Tally.noConfusion (embedTally_inj heq).symm
  · apply Fin.ext; rfl
  · intro x
    refine ⟨embedTally (natToTally x.val), bZero, ?_⟩
    apply Fin.ext
    dsimp only [cmGaussZ5, balIntMod5, fin5Ring]
    rw [balIntToInt_embed, tallyToNat_natToTally]
    have hx : x.val < 5 := x.isLt
    have hzeroMul : ((Int.toNat (balIntToInt bZero % 5)) * 2) % 5 = 0 := by decide
    omega

/-- Countermodel G2 (drop `C_quad`): dual numbers `Z[ε]/(ε^2)` with `j^2 = 0 ≠ -1`. -/
def dualRing : CommRingStruct (BalInt × BalInt) where
  zero := (bZero, bZero)
  one  := (bOne, bZero)
  add  := fun x y => (bAdd x.1 y.1, bAdd x.2 y.2)
  neg  := fun x => (bNeg x.1, bNeg x.2)
  mul  := fun x y => (bMul x.1 y.1, bAdd (bMul x.1 y.2) (bMul x.2 y.1))
  zero_add := fun ⟨a, b⟩ => Prod.ext (bAdd_zero_left a) (bAdd_zero_left b)
  add_zero := fun ⟨a, b⟩ => Prod.ext (bAdd_zero_right a) (bAdd_zero_right b)
  add_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (bAdd_assoc a1 a2 a3) (bAdd_assoc b1 b2 b3)
  add_comm  := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext (bAdd_comm a1 a2) (bAdd_comm b1 b2)
  add_neg   := fun ⟨a, b⟩ => Prod.ext (bAdd_neg_right a) (bAdd_neg_right b)
  neg_add   := fun ⟨a, b⟩ => Prod.ext (bAdd_neg_left a) (bAdd_neg_left b)
  one_mul   := fun ⟨a, b⟩ => Prod.ext (bMul_one_left a) (by dsimp only; rw [bMul_one_left, bMul_zero_left, bAdd_zero_right])
  mul_one   := fun ⟨a, b⟩ => Prod.ext (bMul_one_right a) (by dsimp only; rw [bMul_zero_right, bMul_one_right, bAdd_zero_left])
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    refine Prod.ext (bMul_assoc a1 a2 a3) ?_
    dsimp only
    rw [bMul_distrib_right, bMul_distrib_left, bMul_assoc, bMul_assoc, bMul_assoc, bAdd_assoc]
  mul_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ =>
    Prod.ext (bMul_comm a1 a2) (by dsimp only; rw [bMul_comm a1 b2, bMul_comm b1 a2, bAdd_comm])
  distrib_l := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    refine Prod.ext (bMul_distrib_left a1 a2 a3) ?_
    dsimp only; rw [bMul_distrib_left, bMul_distrib_left]
    exact bBal_swap_inner (bMul a1 b2) (bMul a1 b3) (bMul b1 a2) (bMul b1 a3)
  distrib_r := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    refine Prod.ext (bMul_distrib_right a1 a2 a3) ?_
    dsimp only; rw [bMul_distrib_right, bMul_distrib_right]
    exact bBal_swap_inner (bMul a1 b3) (bMul a2 b3) (bMul b1 a3) (bMul b2 a3)

def cmGaussDual : IntRingExtension where
  T := BalInt × BalInt
  R := dualRing
  ι := fun a => (a, bZero)
  j := (bZero, bOne)

theorem cm_gauss_drop_quad_dual :
    C_hom cmGaussDual ∧ C_inj cmGaussDual ∧ ¬ C_quad cmGaussDual ∧ C_gen cmGaussDual := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b; exact Prod.ext rfl (bAdd_zero_right bZero).symm
  · intro a b; exact Prod.ext rfl (by dsimp only [cmGaussDual, dualRing]; rw [bMul_zero_right, bMul_zero_left, bAdd_zero_right])
  · intro a b h; exact congrArg Prod.fst h
  · intro hQuad
    have hf : bOne = bZero := by
      have := congrArg Prod.fst hQuad
      simpa [cmGaussDual, dualRing, bMul_zero_left, bAdd_zero_left] using this
    exact tally_sep .empty (embedTally_inj hf)
  · intro ⟨a, b⟩
    refine ⟨a, b, ?_⟩
    dsimp only [cmGaussDual, dualRing]
    rw [bMul_zero_right, bMul_one_right, bMul_zero_left, bAdd_zero_right, bAdd_zero_right, bAdd_zero_left]

/-- Countermodel G3 (drop `C_gen`): product ring `SnGauss × SnGauss` contains `(gOne, gZero)` outside span. -/
def snGaussRing : CommRingStruct SnGauss where
  zero := gZero
  one  := gOne
  add  := gAdd
  neg  := gNeg
  mul  := gMul
  zero_add := gAdd_zero_left
  add_zero := gAdd_zero_right
  add_assoc := gAdd_assoc
  add_comm  := gAdd_comm
  add_neg   := gAdd_neg_right
  neg_add   := gAdd_neg_left
  one_mul   := gMul_one_left
  mul_one   := gMul_one_right
  mul_assoc := gMul_assoc
  mul_comm  := gMul_comm
  distrib_l := gMul_distrib_left
  distrib_r := gMul_distrib_right

def prodGaussRing : CommRingStruct (SnGauss × SnGauss) where
  zero := (gZero, gZero)
  one  := (gOne, gOne)
  add  := fun x y => (gAdd x.1 y.1, gAdd x.2 y.2)
  neg  := fun x => (gNeg x.1, gNeg x.2)
  mul  := fun x y => (gMul x.1 y.1, gMul x.2 y.2)
  zero_add := fun ⟨a, b⟩ => Prod.ext (gAdd_zero_left a) (gAdd_zero_left b)
  add_zero := fun ⟨a, b⟩ => Prod.ext (gAdd_zero_right a) (gAdd_zero_right b)
  add_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (gAdd_assoc a1 a2 a3) (gAdd_assoc b1 b2 b3)
  add_comm  := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext (gAdd_comm a1 a2) (gAdd_comm b1 b2)
  add_neg   := fun ⟨a, b⟩ => Prod.ext (gAdd_neg_right a) (gAdd_neg_right b)
  neg_add   := fun ⟨a, b⟩ => Prod.ext (gAdd_neg_left a) (gAdd_neg_left b)
  one_mul   := fun ⟨a, b⟩ => Prod.ext (gMul_one_left a) (gMul_one_left b)
  mul_one   := fun ⟨a, b⟩ => Prod.ext (gMul_one_right a) (gMul_one_right b)
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (gMul_assoc a1 a2 a3) (gMul_assoc b1 b2 b3)
  mul_comm  := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext (gMul_comm a1 a2) (gMul_comm b1 b2)
  distrib_l := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (gMul_distrib_left a1 a2 a3) (gMul_distrib_left b1 b2 b3)
  distrib_r := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (gMul_distrib_right a1 a2 a3) (gMul_distrib_right b1 b2 b3)

def cmGaussProd : IntRingExtension where
  T := SnGauss × SnGauss
  R := prodGaussRing
  ι := fun a => (embedInt a, embedInt a)
  j := (gI, gI)

theorem cm_gauss_drop_gen_prod :
    C_hom cmGaussProd ∧ C_inj cmGaussProd ∧ C_quad cmGaussProd ∧ ¬ C_gen cmGaussProd := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b; exact Prod.ext (embedInt_add a b) (embedInt_add a b)
  · intro a b; exact Prod.ext (embedInt_mul a b) (embedInt_mul a b)
  · intro a b h; exact embedInt_inj (congrArg Prod.fst h)
  · exact Prod.ext gI_sq_add_one gI_sq_add_one
  · intro hGen
    obtain ⟨a, b, hEq⟩ := hGen (gOne, gZero)
    have h1 : gOne = gAdd (embedInt a) (gMul (embedInt b) gI) := congrArg Prod.fst hEq
    have h2 : gZero = gAdd (embedInt a) (gMul (embedInt b) gI) := congrArg Prod.snd hEq
    have h12 : gOne = gZero := h1.trans h2.symm
    exact tally_sep .empty (embedTally_inj (congrArg SnGauss.re h12))

/-- Countermodel G4 (drop `C_hom`): swap `bZero` and `bOne` inside `embedInt` while keeping `SnGauss`. -/
def swapZeroOne (a : BalInt) : BalInt :=
  if a = bZero then bOne else if a = bOne then bZero else a

theorem swapZeroOne_involutive (a : BalInt) : swapZeroOne (swapZeroOne a) = a := by
  dsimp only [swapZeroOne]
  by_cases h0 : a = bZero
  · subst h0
    have hne : bOne ≠ bZero := fun h => tally_sep .empty (embedTally_inj h)
    rw [if_pos rfl, if_neg hne, if_pos rfl]
  · rw [if_neg h0]
    by_cases h1 : a = bOne
    · subst h1; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h1, if_neg h0, if_neg h1]

def cmGaussSwappedHom : IntRingExtension where
  T := SnGauss
  R := snGaussRing
  ι := fun a => embedInt (swapZeroOne a)
  j := gI

theorem cm_gauss_drop_hom_swapped :
    ¬ C_hom cmGaussSwappedHom ∧ C_inj cmGaussSwappedHom ∧ C_quad cmGaussSwappedHom ∧ C_gen cmGaussSwappedHom := by
  refine ⟨?_, ?_, gI_sq_add_one, ?_⟩
  · intro hHom
    have hz : embedInt bOne = gZero := by
      have : swapZeroOne bZero = bOne := rfl
      simpa [cmGaussSwappedHom, this, snGaussRing] using hHom.1
    exact tally_sep .empty (embedTally_inj (congrArg SnGauss.re hz))
  · intro a b h
    have he := congrArg swapZeroOne (embedInt_inj h)
    rwa [swapZeroOne_involutive, swapZeroOne_involutive] at he
  · intro z
    refine ⟨swapZeroOne z.re, swapZeroOne z.im, ?_⟩
    dsimp only [cmGaussSwappedHom, snGaussRing]
    rw [swapZeroOne_involutive, swapZeroOne_involutive]
    refine snGauss_ext ?_ ?_
    · dsimp only [gAdd, embedInt, gMul, gI, bSub]
      rw [bMul_zero_right, bMul_zero_left]
      have hz0 : bNeg bZero = bZero := rfl
      rw [hz0, bAdd_zero_right, bAdd_zero_right]
    · dsimp only [gAdd, embedInt, gMul, gI]
      rw [bMul_one_right, bMul_zero_left, bAdd_zero_right, bAdd_zero_left]

/-! ## 4.4 Explicit Gaussian Integer Encodings

The following four-glyph and two-glyph constructions are injective. The
non-membership result for `gI` concerns the embedded integer carrier; it is
not by itself a fresh-glyph lower bound over a quantified grammar/reader class.
-/

inductive SignedGaussGlyph where
  | mark    : SignedGaussGlyph
  | delim   : SignedGaussGlyph
  | minus   : SignedGaussGlyph
  | imagSep : SignedGaussGlyph
  deriving DecidableEq, Repr

def toGaussGlyph : SignedUnaryGlyph → SignedGaussGlyph
  | .mark  => .mark
  | .delim => .delim
  | .minus => .minus

theorem map_toGaussGlyph_prefix_free (s₁ s₂ : SignedInt) (r₁ r₂ : List SignedGaussGlyph)
    (h : (encodeSignedUnaryAux s₁).map toGaussGlyph ++ r₁ =
         (encodeSignedUnaryAux s₂).map toGaussGlyph ++ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  have hpos : ∀ m n : Tally, ∀ u₁ u₂ : List SignedGaussGlyph,
      (encodePosUnary m).map toGaussGlyph ++ u₁ = (encodePosUnary n).map toGaussGlyph ++ u₂ →
      m = n ∧ u₁ = u₂ := by
    intro m
    induction m with
    | empty =>
      intro n u₁ u₂ hm
      cases n with
      | empty =>
        simp only [encodePosUnary, List.map_cons, List.map_nil, toGaussGlyph,
                   List.cons_append, List.nil_append] at hm
        exact ⟨rfl, (List.cons.inj hm).2⟩
      | extend n' =>
        simp only [encodePosUnary, List.map_cons, toGaussGlyph, List.cons_append] at hm
        cases hm
    | extend m' ih =>
      intro n u₁ u₂ hm
      cases n with
      | empty =>
        simp only [encodePosUnary, List.map_cons, toGaussGlyph, List.cons_append] at hm
        cases hm
      | extend n' =>
        simp only [encodePosUnary, List.map_cons, toGaussGlyph, List.cons_append] at hm
        have ⟨hmn, hu⟩ := ih n' u₁ u₂ (List.cons.inj hm).2
        exact ⟨congrArg Tally.extend hmn, hu⟩
  cases s₁ with
  | zero =>
    cases s₂ with
    | zero =>
      simp only [encodeSignedUnaryAux, List.map_cons, List.map_nil, toGaussGlyph,
                 List.cons_append, List.nil_append] at h
      exact ⟨rfl, (List.cons.inj h).2⟩
    | pos b => simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h; cases h
    | neg b => simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h; cases h
  | pos a =>
    cases s₂ with
    | zero => simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h; cases h
    | pos b =>
      simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h
      have ⟨hab, hr⟩ := hpos a b r₁ r₂ (List.cons.inj h).2
      exact ⟨congrArg SignedInt.pos hab, hr⟩
    | neg b => simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h; cases h
  | neg a =>
    cases s₂ with
    | zero => simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h; cases h
    | pos b => simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h; cases h
    | neg b =>
      simp only [encodeSignedUnaryAux, List.map_cons, toGaussGlyph, List.cons_append] at h
      have ⟨hab, hr⟩ := hpos a b r₁ r₂ (List.cons.inj (List.cons.inj h).2).2
      exact ⟨congrArg SignedInt.neg hab, hr⟩

def encodeSignedGauss (z : SnGauss) : List SignedGaussGlyph :=
  (encodeSignedUnary z.re).map toGaussGlyph ++ [.imagSep] ++ (encodeSignedUnary z.im).map toGaussGlyph

theorem encodeSignedGauss_inj (z w : SnGauss)
    (h : encodeSignedGauss z = encodeSignedGauss w) : z = w := by
  dsimp only [encodeSignedGauss, encodeSignedUnary] at h
  simp only [List.append_assoc] at h
  have ⟨hreS, hrest⟩ := map_toGaussGlyph_prefix_free (balIntToSigned z.re) (balIntToSigned w.re) _ _ h
  have htail := (List.cons.inj hrest).2
  have himApp : (encodeSignedUnaryAux (balIntToSigned z.im)).map toGaussGlyph ++ [] =
                (encodeSignedUnaryAux (balIntToSigned w.im)).map toGaussGlyph ++ [] := by
    simpa using htail
  have ⟨himS, _⟩ := map_toGaussGlyph_prefix_free (balIntToSigned z.im) (balIntToSigned w.im) [] [] himApp
  have hre : z.re = w.re := by
    rw [← signedToBalInt_balIntToSigned z.re, ← signedToBalInt_balIntToSigned w.re, hreS]
  have him : z.im = w.im := by
    rw [← signedToBalInt_balIntToSigned z.im, ← signedToBalInt_balIntToSigned w.im, himS]
  exact snGauss_ext hre him

/-- The imaginary unit is absent from the integer image, independently of how words are encoded. -/
theorem imaginary_unit_not_in_integer_image :
    ¬ ∃ z : BalInt, embedInt z = gI := by
  rintro ⟨z, hz⟩
  have him := congrArg SnGauss.im hz
  exact tally_sep .empty (embedTally_inj him.symm)

def encodePairGauss (z : SnGauss) : List UnaryGlyph :=
  encodePairUnary z.re ++ encodePairUnary z.im

theorem encodePairGauss_inj (z w : SnGauss)
    (h : encodePairGauss z = encodePairGauss w) : z = w := by
  dsimp only [encodePairGauss, encodePairUnary] at h
  have ⟨hreS, hrest⟩ := encodePairUnaryAux_prefix_free (balIntToSigned z.re) (balIntToSigned w.re) _ _ h
  have himApp : encodePairUnaryAux (balIntToSigned z.im) ++ [] =
                encodePairUnaryAux (balIntToSigned w.im) ++ [] := by simpa using hrest
  have ⟨himS, _⟩ := encodePairUnaryAux_prefix_free (balIntToSigned z.im) (balIntToSigned w.im) [] [] himApp
  have hre : z.re = w.re := by
    rw [← signedToBalInt_balIntToSigned z.re, ← signedToBalInt_balIntToSigned w.re, hreS]
  have him : z.im = w.im := by
    rw [← signedToBalInt_balIntToSigned z.im, ← signedToBalInt_balIntToSigned w.im, himS]
  exact snGauss_ext hre him

end SnComplex

end ModGaussianIntegers

section ModGaussianRationals

/-!
# ANA-001 S(n): fraction localization and its boundaries

Adapted from the supplied SnArithmetic.lean; source provenance is in provenance.json.
The host is Lean 4.33.0 with Init. See ANA-001_Sn.md for assumptions and scope.
-/


namespace SnGaussRat

open SnNat
open SnInt
open SnComplex

/-! ## 5.1 Localization Quotient `SnGaussRat := Frac(SnGauss)` & Countermodels -/

theorem gOne_ne_gZero : gOne ≠ gZero := by
  intro h
  exact tally_sep .empty (embedTally_inj (congrArg SnGauss.re h))

theorem gTwo_ne_gZero : embedInt bTwo ≠ gZero := by
  intro h
  exact tally_sep (.extend .empty) (embedTally_inj (congrArg SnGauss.re h))

theorem gMul_cancel_right {a b c : SnGauss} (hc : c ≠ gZero)
    (h : gMul a c = gMul b c) : a = b := by
  have hsub : gMul (gAdd a (gNeg b)) c = gZero := by
    rw [gMul_distrib_right, gMul_comm (gNeg b) c]
    have hneg : gMul c (gNeg b) = gNeg (gMul c b) := by
      have hz : gAdd (gMul c b) (gMul c (gNeg b)) = gZero := by
        rw [← gMul_distrib_left, gAdd_neg_right, gMul_zero_right]
      have hs := congrArg (fun u => gAdd (gNeg (gMul c b)) u) hz
      rw [← gAdd_assoc, gAdd_neg_left, gAdd_zero_left, gAdd_zero_right] at hs
      exact hs
    rw [hneg, gMul_comm c b, ← h, gAdd_neg_right]
  cases snGauss_no_zero_divisors (gAdd a (gNeg b)) c hsub with
  | inl hd =>
      have hs := congrArg (fun u => gAdd u b) hd
      rw [gAdd_assoc, gAdd_neg_left, gAdd_zero_right, gAdd_zero_left] at hs
      exact hs
  | inr hc0 => exact absurd hc0 hc

theorem gMul_ne_zero {a b : SnGauss} (ha : a ≠ gZero) (hb : b ≠ gZero) :
    gMul a b ≠ gZero := by
  intro hab
  cases snGauss_no_zero_divisors a b hab with
  | inl h => exact ha h
  | inr h => exact hb h

theorem gConj_eq_zero_iff (z : SnGauss) : gConj z = gZero ↔ z = gZero := by
  constructor
  · intro h
    have h2 := congrArg gConj h
    rw [gConj_involutive] at h2
    exact h2.trans (snGauss_ext rfl rfl)
  · intro h; rw [h]; exact snGauss_ext rfl rfl

structure GaussFracRaw where
  num    : SnGauss
  den    : SnGauss
  den_ne : den ≠ gZero

def qEquiv (p q : GaussFracRaw) : Prop :=
  gMul p.num q.den = gMul q.num p.den

theorem qEquiv_refl (p : GaussFracRaw) : qEquiv p p := rfl

theorem qEquiv_symm {p q : GaussFracRaw} (h : qEquiv p q) : qEquiv q p := h.symm

theorem qEquiv_trans {p q r : GaussFracRaw} (hpq : qEquiv p q) (hqr : qEquiv q r) :
    qEquiv p r := by
  dsimp only [qEquiv] at hpq hqr ⊢
  have hmul : gMul (gMul p.num r.den) q.den = gMul (gMul r.num p.den) q.den := by
    calc
      gMul (gMul p.num r.den) q.den
          = gMul (gMul p.num q.den) r.den := by rw [gMul_assoc, gMul_comm r.den q.den, ← gMul_assoc]
      _   = gMul (gMul q.num p.den) r.den := by rw [hpq]
      _   = gMul (gMul q.num r.den) p.den := by rw [gMul_assoc, gMul_comm p.den r.den, ← gMul_assoc]
      _   = gMul (gMul r.num q.den) p.den := by rw [hqr]
      _   = gMul (gMul r.num p.den) q.den := by rw [gMul_assoc, gMul_comm q.den p.den, ← gMul_assoc]
  exact gMul_cancel_right q.den_ne hmul

/-- Zero-divisor countermodel over `Fin 6`: cross-product relation fails transitivity
when zero divisors exist, showing `snGauss_no_zero_divisors` is load-bearing. -/
def fin6Equiv (p q : Fin 6 × Fin 6) : Prop :=
  (p.1.val * q.2.val) % 6 = (q.1.val * p.2.val) % 6

theorem cm_zero_divisor_localization_trans_fails :
    let p : Fin 6 × Fin 6 := (⟨0, by decide⟩, ⟨1, by decide⟩)
    let q : Fin 6 × Fin 6 := (⟨0, by decide⟩, ⟨2, by decide⟩)
    let r : Fin 6 × Fin 6 := (⟨3, by decide⟩, ⟨2, by decide⟩)
    p.2.val ≠ 0 ∧ q.2.val ≠ 0 ∧ r.2.val ≠ 0 ∧
    fin6Equiv p q ∧ fin6Equiv q r ∧ ¬ fin6Equiv p r := by
  dsimp only [fin6Equiv]
  decide

def qSetoid : Setoid GaussFracRaw where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

abbrev SnGaussRat : Type := Quotient qSetoid

def qMk (n d : SnGauss) (hd : d ≠ gZero) : SnGaussRat :=
  Quotient.mk qSetoid ⟨n, d, hd⟩

theorem qMk_sound {n₁ d₁ n₂ d₂ : SnGauss} {hd₁ : d₁ ≠ gZero} {hd₂ : d₂ ≠ gZero}
    (h : gMul n₁ d₂ = gMul n₂ d₁) : qMk n₁ d₁ hd₁ = qMk n₂ d₂ hd₂ :=
  Quotient.sound h

theorem qRecord_distinct_same_ratio :
    (⟨gOne, gOne, gOne_ne_gZero⟩ : GaussFracRaw).den ≠
      (⟨embedInt bTwo, embedInt bTwo, gTwo_ne_gZero⟩ : GaussFracRaw).den ∧
    qMk gOne gOne gOne_ne_gZero = qMk (embedInt bTwo) (embedInt bTwo) gTwo_ne_gZero := by
  refine ⟨?_, qMk_sound (by rw [gMul_one_right, gMul_one_left])⟩
  intro h
  have h1 : (1 : Int) = 2 := by
    have hr := congrArg (fun z => balIntToInt z.re) h
    exact hr
  omega

def qEqBool : SnGaussRat → SnGaussRat → Bool :=
  Quotient.lift₂
    (fun p q => decide (gMul p.num q.den = gMul q.num p.den))
    (fun p₁ q₁ p₂ q₂ hp hq => by
      by_cases h1 : gMul p₁.num q₁.den = gMul q₁.num p₁.den
      · have h2 : gMul p₂.num q₂.den = gMul q₂.num p₂.den :=
          qEquiv_trans (qEquiv_symm hp) (qEquiv_trans h1 hq)
        rw [decide_eq_true h1, decide_eq_true h2]
      · have h2 : gMul p₂.num q₂.den ≠ gMul q₂.num p₂.den := fun heq =>
          h1 (qEquiv_trans hp (qEquiv_trans heq (qEquiv_symm hq)))
        rw [decide_eq_false h1, decide_eq_false h2])

theorem qEqBool_iff (x y : SnGaussRat) : qEqBool x y = true ↔ x = y := by
  induction x using Quotient.ind with
  | _ p => induction y using Quotient.ind with
    | _ q =>
      change decide (gMul p.num q.den = gMul q.num p.den) = true ↔
             Quotient.mk qSetoid p = Quotient.mk qSetoid q
      constructor
      · intro h
        have he : gMul p.num q.den = gMul q.num p.den := of_decide_eq_true h
        exact Quotient.sound he
      · intro h
        have he : gMul p.num q.den = gMul q.num p.den := Quotient.exact h
        by_cases hm : gMul p.num q.den = gMul q.num p.den
        · simp [hm]
        · exact absurd he hm

instance : DecidableEq SnGaussRat := fun x y =>
  if h : qEqBool x y = true then isTrue ((qEqBool_iff x y).mp h)
  else isFalse (fun hxy => h ((qEqBool_iff x y).mpr hxy))

theorem snGaussRat_ne_isApart : IsApart (fun x y : SnGaussRat => x ≠ y) where
  irrefl  := fun _ h => h rfl
  symm    := fun _ _ h => Ne.symm h
  cotrans := fun x y hxy z => by
    by_cases hxz : x = z
    · right; intro hzy; exact hxy (hxz.trans hzy)
    · left; exact hxz

/-! ## 5.2 Field Operations, Nonzero Division, Rationalization & Norm -/

def embedGauss (z : SnGauss) : SnGaussRat := qMk z gOne gOne_ne_gZero

def qZero : SnGaussRat := embedGauss gZero
def qOne  : SnGaussRat := embedGauss gOne
def qI    : SnGaussRat := embedGauss gI
def qTwo  : SnGaussRat := embedGauss (embedInt bTwo)
def qHalf : SnGaussRat := qMk gOne (embedInt bTwo) gTwo_ne_gZero

private theorem qAdd_respects {p₁ p₂ q₁ q₂ : GaussFracRaw}
    (hp : qEquiv p₁ p₂) (hq : qEquiv q₁ q₂) :
    gMul (gAdd (gMul p₁.num q₁.den) (gMul q₁.num p₁.den)) (gMul p₂.den q₂.den) =
    gMul (gAdd (gMul p₂.num q₂.den) (gMul q₂.num p₂.den)) (gMul p₁.den q₁.den) := by
  dsimp only [qEquiv] at hp hq
  simp only [gMul_distrib_right]
  have hL : gMul (gMul p₁.num q₁.den) (gMul p₂.den q₂.den) =
            gMul (gMul p₂.num q₂.den) (gMul p₁.den q₁.den) := by
    calc
      gMul (gMul p₁.num q₁.den) (gMul p₂.den q₂.den)
          = gMul (gMul p₁.num p₂.den) (gMul q₁.den q₂.den) := by
              rw [gMul_assoc, ← gMul_assoc q₁.den p₂.den q₂.den, gMul_comm q₁.den p₂.den,
                  gMul_assoc p₂.den q₁.den q₂.den, ← gMul_assoc]
      _   = gMul (gMul p₂.num p₁.den) (gMul q₂.den q₁.den) := by rw [hp, gMul_comm q₁.den q₂.den]
      _   = gMul (gMul p₂.num q₂.den) (gMul p₁.den q₁.den) := by
              rw [gMul_assoc, ← gMul_assoc p₁.den q₂.den q₁.den, gMul_comm p₁.den q₂.den,
                  gMul_assoc q₂.den p₁.den q₁.den, ← gMul_assoc]
  have hR : gMul (gMul q₁.num p₁.den) (gMul p₂.den q₂.den) =
            gMul (gMul q₂.num p₂.den) (gMul p₁.den q₁.den) := by
    calc
      gMul (gMul q₁.num p₁.den) (gMul p₂.den q₂.den)
          = gMul (gMul q₁.num q₂.den) (gMul p₁.den p₂.den) := by
              rw [gMul_assoc, ← gMul_assoc p₁.den p₂.den q₂.den, gMul_comm (gMul p₁.den p₂.den) q₂.den,
                  ← gMul_assoc]
      _   = gMul (gMul q₂.num q₁.den) (gMul p₂.den p₁.den) := by rw [hq, gMul_comm p₁.den p₂.den]
      _   = gMul (gMul q₂.num p₂.den) (gMul p₁.den q₁.den) := by
              rw [gMul_assoc, ← gMul_assoc q₁.den p₂.den p₁.den, gMul_comm q₁.den p₂.den,
                  gMul_assoc p₂.den q₁.den p₁.den, gMul_comm q₁.den p₁.den, ← gMul_assoc]
  rw [hL, hR]

def qAdd : SnGaussRat → SnGaussRat → SnGaussRat :=
  Quotient.lift₂
    (fun p q => qMk (gAdd (gMul p.num q.den) (gMul q.num p.den))
                    (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne))
    (fun _ _ _ _ hp hq => qMk_sound (qAdd_respects hp hq))

def qNeg : SnGaussRat → SnGaussRat :=
  Quotient.lift
    (fun p => qMk (gNeg p.num) p.den p.den_ne)
    (fun p q h => qMk_sound (by
      have hneg : ∀ u v : SnGauss, gMul (gNeg u) v = gNeg (gMul u v) := by
        intro u v
        have hz : gAdd (gMul u v) (gMul (gNeg u) v) = gZero := by
          rw [← gMul_distrib_right, gAdd_neg_right, gMul_zero_left]
        have hs := congrArg (fun w => gAdd (gNeg (gMul u v)) w) hz
        rw [← gAdd_assoc, gAdd_neg_left, gAdd_zero_left, gAdd_zero_right] at hs
        exact hs
      rw [hneg, hneg, h]))

def qSub (x y : SnGaussRat) : SnGaussRat := qAdd x (qNeg y)

private theorem gMul_swap_mid (a b c d : SnGauss) :
    gMul (gMul a b) (gMul c d) = gMul (gMul a c) (gMul b d) := by
  rw [gMul_assoc, ← gMul_assoc b c d, gMul_comm b c, gMul_assoc c b d, ← gMul_assoc]

def qMul : SnGaussRat → SnGaussRat → SnGaussRat :=
  Quotient.lift₂
    (fun p q => qMk (gMul p.num q.num) (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne))
    (fun p₁ q₁ p₂ q₂ hp hq => qMk_sound (by
      calc
        gMul (gMul p₁.num q₁.num) (gMul p₂.den q₂.den)
            = gMul (gMul p₁.num p₂.den) (gMul q₁.num q₂.den) := gMul_swap_mid _ _ _ _
        _   = gMul (gMul p₂.num p₁.den) (gMul q₂.num q₁.den) := by rw [hp, hq]
        _   = gMul (gMul p₂.num q₂.num) (gMul p₁.den q₁.den) := gMul_swap_mid _ _ _ _))

def qInv : SnGaussRat → SnGaussRat :=
  Quotient.lift
    (fun p => if h : p.num = gZero then qZero else qMk p.den p.num h)
    (fun p q hpq => by
      by_cases hp : p.num = gZero
      · have hq0 : gMul q.num p.den = gZero := by rw [← hpq, hp, gMul_zero_left]
        have hq : q.num = gZero := by
          cases snGauss_no_zero_divisors q.num p.den hq0 with
          | inl h => exact h
          | inr hd => exact absurd hd p.den_ne
        rw [dif_pos hp, dif_pos hq]
      · have hq : q.num ≠ gZero := by
          intro hq0
          have hp0 : gMul p.num q.den = gZero := by rw [hpq, hq0, gMul_zero_left]
          cases snGauss_no_zero_divisors p.num q.den hp0 with
          | inl h => exact hp h
          | inr hd => exact q.den_ne hd
        rw [dif_neg hp, dif_neg hq]
        exact qMk_sound (by rw [gMul_comm p.den q.num, gMul_comm q.den p.num]; exact hpq.symm))

def qDiv (x y : SnGaussRat) : SnGaussRat := qMul x (qInv y)

def qConj : SnGaussRat → SnGaussRat :=
  Quotient.lift
    (fun p => qMk (gConj p.num) (gConj p.den) (fun h => p.den_ne ((gConj_eq_zero_iff _).mp h)))
    (fun p q h => qMk_sound (by
      rw [← gConj_mul, ← gConj_mul]; exact congrArg gConj h))

def qNorm (z : SnGaussRat) : SnGaussRat := qMul z (qConj z)

private theorem gNeg_mul_left (a b : SnGauss) : gMul (gNeg a) b = gNeg (gMul a b) := by
  have hz : gAdd (gMul a b) (gMul (gNeg a) b) = gZero := by
    rw [← gMul_distrib_right, gAdd_neg_right, gMul_zero_left]
  have hs := congrArg (fun u => gAdd (gNeg (gMul a b)) u) hz
  rw [← gAdd_assoc, gAdd_neg_left, gAdd_zero_left, gAdd_zero_right] at hs
  exact hs

private theorem gNeg_mul_right (a b : SnGauss) : gMul a (gNeg b) = gNeg (gMul a b) := by
  rw [gMul_comm, gNeg_mul_left, gMul_comm]

theorem qAdd_comm (x y : SnGaussRat) : qAdd x y = qAdd y x := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  exact qMk_sound (by rw [gAdd_comm (gMul p.num q.den) (gMul q.num p.den), gMul_comm q.den p.den])

theorem qAdd_zero_right (x : SnGaussRat) : qAdd x qZero = x := by
  induction x using Quotient.ind with | _ p =>
  exact qMk_sound (by
    change gMul (gAdd (gMul p.num gOne) (gMul gZero p.den)) p.den = gMul p.num (gMul p.den gOne)
    rw [gMul_one_right, gMul_zero_left, gAdd_zero_right, gMul_one_right])

theorem qAdd_zero_left (x : SnGaussRat) : qAdd qZero x = x :=
  (qAdd_comm qZero x).trans (qAdd_zero_right x)

theorem qAdd_assoc (x y z : SnGaussRat) : qAdd (qAdd x y) z = qAdd x (qAdd y z) := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  induction z using Quotient.ind with | _ r =>
  apply qMk_sound
  have hnum :
      gAdd (gMul (gAdd (gMul p.num q.den) (gMul q.num p.den)) r.den) (gMul r.num (gMul p.den q.den)) =
      gAdd (gMul p.num (gMul q.den r.den)) (gMul (gAdd (gMul q.num r.den) (gMul r.num q.den)) p.den) := by
    rw [gMul_distrib_right, gMul_distrib_right, gAdd_assoc, gMul_assoc p.num q.den r.den]
    congr 1
    rw [gMul_assoc q.num p.den r.den, gMul_comm p.den r.den, ← gMul_assoc q.num r.den p.den,
        gMul_comm p.den q.den, ← gMul_assoc r.num q.den p.den]
  calc
    gMul (gAdd (gMul (gAdd (gMul p.num q.den) (gMul q.num p.den)) r.den) (gMul r.num (gMul p.den q.den)))
         (gMul p.den (gMul q.den r.den))
        = gMul (gAdd (gMul p.num (gMul q.den r.den)) (gMul (gAdd (gMul q.num r.den) (gMul r.num q.den)) p.den))
               (gMul p.den (gMul q.den r.den)) := congrArg (fun u => gMul u _) hnum
    _   = gMul (gAdd (gMul p.num (gMul q.den r.den)) (gMul (gAdd (gMul q.num r.den) (gMul r.num q.den)) p.den))
               (gMul (gMul p.den q.den) r.den) := by rw [gMul_assoc p.den q.den r.den]

theorem qAdd_neg_right (x : SnGaussRat) : qAdd x (qNeg x) = qZero := by
  induction x using Quotient.ind with | _ p =>
  apply qMk_sound
  rw [gMul_one_right, gMul_zero_left, gNeg_mul_left, gAdd_neg_right]

theorem qAdd_neg_left (x : SnGaussRat) : qAdd (qNeg x) x = qZero :=
  (qAdd_comm (qNeg x) x).trans (qAdd_neg_right x)

theorem qMul_comm (x y : SnGaussRat) : qMul x y = qMul y x := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  exact qMk_sound (by rw [gMul_comm p.num q.num, gMul_comm q.den p.den])

theorem qMul_assoc (x y z : SnGaussRat) : qMul (qMul x y) z = qMul x (qMul y z) := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  induction z using Quotient.ind with | _ r =>
  exact qMk_sound (by rw [gMul_assoc p.num q.num r.num, gMul_assoc p.den q.den r.den])

theorem qMul_one_right (x : SnGaussRat) : qMul x qOne = x := by
  induction x using Quotient.ind with | _ p =>
  exact qMk_sound (by rw [gMul_one_right, gMul_one_right])

theorem qMul_one_left (x : SnGaussRat) : qMul qOne x = x :=
  (qMul_comm qOne x).trans (qMul_one_right x)

theorem qMul_zero_right (x : SnGaussRat) : qMul x qZero = qZero := by
  induction x using Quotient.ind with | _ p =>
  exact qMk_sound (by rw [gMul_zero_right, gMul_one_right, gMul_zero_left])

theorem qMul_zero_left (x : SnGaussRat) : qMul qZero x = qZero :=
  (qMul_comm qZero x).trans (qMul_zero_right x)

theorem qMul_distrib_left (x y z : SnGaussRat) :
    qMul x (qAdd y z) = qAdd (qMul x y) (qMul x z) := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  induction z using Quotient.ind with | _ r =>
  apply qMk_sound
  dsimp only
  have hterm1 : gMul r.den (gMul (gMul p.den q.den) (gMul p.den r.den)) =
                gMul (gMul p.den r.den) (gMul p.den (gMul q.den r.den)) := by
    rw [gMul_comm (gMul p.den q.den) (gMul p.den r.den),
        gMul_comm r.den (gMul (gMul p.den r.den) (gMul p.den q.den)),
        gMul_assoc (gMul p.den r.den) (gMul p.den q.den) r.den,
        gMul_assoc p.den q.den r.den]
  have hterm2 : gMul q.den (gMul (gMul p.den q.den) (gMul p.den r.den)) =
                gMul (gMul p.den q.den) (gMul p.den (gMul q.den r.den)) := by
    rw [gMul_comm q.den (gMul (gMul p.den q.den) (gMul p.den r.den)),
        gMul_assoc (gMul p.den q.den) (gMul p.den r.den) q.den,
        gMul_assoc p.den r.den q.den,
        gMul_comm r.den q.den]
  rw [gMul_distrib_left, gMul_distrib_right, gMul_distrib_right]
  congr 1
  · rw [← gMul_assoc p.num q.num r.den, gMul_assoc (gMul p.num q.num) r.den _,
        hterm1, ← gMul_assoc (gMul p.num q.num) (gMul p.den r.den) _]
  · rw [← gMul_assoc p.num r.num q.den, gMul_assoc (gMul p.num r.num) q.den _,
        hterm2, ← gMul_assoc (gMul p.num r.num) (gMul p.den q.den) _]

theorem qMul_distrib_right (x y z : SnGaussRat) :
    qMul (qAdd x y) z = qAdd (qMul x z) (qMul y z) := by
  rw [qMul_comm (qAdd x y) z, qMul_distrib_left, qMul_comm z x, qMul_comm z y]

theorem qOne_ne_qZero : qOne ≠ qZero := by
  intro h
  have he := Quotient.exact h
  change gMul gOne gOne = gMul gZero gOne at he
  rw [gMul_one_right, gMul_zero_left] at he
  exact gOne_ne_gZero he

theorem qMul_inv_right (x : SnGaussRat) (hx : x ≠ qZero) : qMul x (qInv x) = qOne := by
  induction x using Quotient.ind with | _ p =>
  have hp : p.num ≠ gZero := by
    intro hp0
    apply hx
    exact qMk_sound (by rw [hp0, gMul_one_right, gMul_zero_left])
  change qMul (qMk p.num p.den p.den_ne) (if h : p.num = gZero then qZero else qMk p.den p.num h) = qOne
  rw [dif_neg hp]
  exact qMk_sound (by rw [gMul_one_right, gMul_one_left, gMul_comm p.num p.den])

theorem qMul_inv_left (x : SnGaussRat) (hx : x ≠ qZero) : qMul (qInv x) x = qOne :=
  (qMul_comm (qInv x) x).trans (qMul_inv_right x hx)

theorem snGaussRat_no_zero_divisors (x y : SnGaussRat) :
    qMul x y = qZero → x = qZero ∨ y = qZero := by
  intro h
  by_cases hx : x = qZero
  · exact Or.inl hx
  · right
    calc
      y = qMul qOne y := (qMul_one_left y).symm
      _ = qMul (qMul (qInv x) x) y := by rw [qMul_inv_left x hx]
      _ = qMul (qInv x) (qMul x y) := qMul_assoc (qInv x) x y
      _ = qMul (qInv x) qZero := by rw [h]
      _ = qZero := qMul_zero_right (qInv x)

theorem embedGauss_inj {z w : SnGauss} (h : embedGauss z = embedGauss w) : z = w := by
  have he := Quotient.exact h
  change gMul z gOne = gMul w gOne at he
  rwa [gMul_one_right, gMul_one_right] at he

theorem embedGauss_zero : embedGauss gZero = qZero := rfl
theorem embedGauss_one  : embedGauss gOne = qOne := rfl

theorem embedGauss_add (z w : SnGauss) :
    embedGauss (gAdd z w) = qAdd (embedGauss z) (embedGauss w) :=
  qMk_sound (by
    change gMul (gAdd z w) (gMul gOne gOne) = gMul (gAdd (gMul z gOne) (gMul w gOne)) gOne
    simp only [gMul_one_right])

theorem embedGauss_neg (z : SnGauss) : embedGauss (gNeg z) = qNeg (embedGauss z) := rfl

theorem embedGauss_mul (z w : SnGauss) :
    embedGauss (gMul z w) = qMul (embedGauss z) (embedGauss w) :=
  qMk_sound (by rw [gMul_one_right, gMul_one_right])

theorem qI_sq_add_one : qAdd (qMul qI qI) qOne = qZero := by
  dsimp only [qI, qOne, qZero]
  rw [← embedGauss_mul, ← embedGauss_add, gI_sq_add_one]

/-- **Resolution of the `2z = 1` boundary in `Z[i] → Q[i]`:** `2 * (1/2) = 1` inside `SnGaussRat`. -/
theorem snGaussRat_resolves_half :
    qMul qTwo qHalf = qOne :=
  qMk_sound (by
    dsimp only [qTwo, qHalf, qOne]
    rw [gMul_one_right, gMul_one_right, gMul_one_left, gMul_one_left])

theorem snGaussRat_solves_all_nonzero_div (a b : SnGaussRat) (ha : a ≠ qZero) :
    ∃ z : SnGaussRat, qMul a z = b ∧ ∀ w, qMul a w = b → w = z := by
  refine ⟨qDiv b a, ?_, ?_⟩
  · dsimp only [qDiv]
    rw [qMul_comm b (qInv a), ← qMul_assoc, qMul_inv_right a ha, qMul_one_left]
  · intro w hw
    calc
      w = qMul qOne w := (qMul_one_left w).symm
      _ = qMul (qMul (qInv a) a) w := by rw [qMul_inv_left a ha]
      _ = qMul (qInv a) (qMul a w) := qMul_assoc (qInv a) a w
      _ = qMul (qInv a) b := by rw [hw]
      _ = qDiv b a := qMul_comm (qInv a) b

/-- **Denominator rationalization (`Frac(Z[i]) ≅ Q[i]`):**
every element equals `num / embedInt d` with nonzero integer denominator `d : BalInt`. -/
theorem qRat_real_den_rep (x : SnGaussRat) :
    ∃ (num : SnGauss) (d : BalInt) (hd : embedInt d ≠ gZero),
      d ≠ bZero ∧ x = qMk num (embedInt d) hd := by
  induction x using Quotient.ind with | _ p =>
  have hd0 : gNorm p.den ≠ bZero := fun h => p.den_ne ((gNorm_eq_zero_iff p.den).mp h)
  have hde : embedInt (gNorm p.den) ≠ gZero := fun h => hd0 (embedInt_inj h)
  refine ⟨gMul p.num (gConj p.den), gNorm p.den, hde, hd0, qMk_sound ?_⟩
  rw [← gMul_conj_eq_norm p.den, gMul_comm p.den (gConj p.den), gMul_assoc]

theorem qConj_involutive (z : SnGaussRat) : qConj (qConj z) = z := by
  induction z using Quotient.ind with | _ p =>
  exact qMk_sound (by rw [gConj_involutive, gConj_involutive])

theorem qConj_add (z w : SnGaussRat) : qConj (qAdd z w) = qAdd (qConj z) (qConj w) := by
  induction z using Quotient.ind with | _ p =>
  induction w using Quotient.ind with | _ q =>
  exact qMk_sound (by rw [gConj_add, gConj_mul, gConj_mul, gConj_mul])

theorem qConj_mul (z w : SnGaussRat) : qConj (qMul z w) = qMul (qConj z) (qConj w) := by
  induction z using Quotient.ind with | _ p =>
  induction w using Quotient.ind with | _ q =>
  exact qMk_sound (by rw [gConj_mul, gConj_mul])

theorem qMul_conj_eq_norm (z : SnGaussRat) : qMul z (qConj z) = qNorm z := rfl

theorem qNorm_mul (z w : SnGaussRat) : qNorm (qMul z w) = qMul (qNorm z) (qNorm w) := by
  dsimp only [qNorm]
  rw [qConj_mul, qMul_assoc, ← qMul_assoc w (qConj z) (qConj w), qMul_comm w (qConj z),
      qMul_assoc (qConj z) w (qConj w), ← qMul_assoc z (qConj z) _]

theorem qNorm_eq_zero_iff (z : SnGaussRat) : qNorm z = qZero ↔ z = qZero := by
  constructor
  · intro h
    cases snGaussRat_no_zero_divisors z (qConj z) h with
    | inl hz => exact hz
    | inr hc =>
        have hcc := congrArg qConj hc
        rw [qConj_involutive] at hcc
        exact hcc.trans (congrArg embedGauss (snGauss_ext rfl rfl))
  · intro h; rw [h, qNorm, qMul_zero_left]

/-! ## 5.3 Universal Property of Localization and Declared Comparison Class

The universal property uses a supplied Gaussian ring homomorphism and inverse
witnesses for the images of nonzero denominators. Its uniqueness statement
fixes that homomorphism. It does not assert uniqueness among arbitrary maps
with a different preserved Gaussian embedding.
-/

def snGaussRatRing : CommRingStruct SnGaussRat where
  zero      := qZero
  one       := qOne
  add       := qAdd
  neg       := qNeg
  mul       := qMul
  zero_add  := qAdd_zero_left
  add_zero  := qAdd_zero_right
  add_assoc := qAdd_assoc
  add_comm  := qAdd_comm
  add_neg   := qAdd_neg_right
  neg_add   := qAdd_neg_left
  one_mul   := qMul_one_left
  mul_one   := qMul_one_right
  mul_assoc := qMul_assoc
  mul_comm  := qMul_comm
  distrib_l := qMul_distrib_left
  distrib_r := qMul_distrib_right

/-- Constructive universal property of the localization `SnGauss → SnGaussRat` (zero `Classical.choice`). -/
theorem snGaussRat_universal_property {T : Type} (R : CommRingStruct T)
    (φ : SnGauss → T)
    (h0 : φ gZero = R.zero) (h1 : φ gOne = R.one)
    (hadd : ∀ a b, φ (gAdd a b) = R.add (φ a) (φ b))
    (hmul : ∀ a b, φ (gMul a b) = R.mul (φ a) (φ b))
    (inv : (d : SnGauss) → d ≠ gZero → T)
    (hinv : ∀ d hd, R.mul (φ d) (inv d hd) = R.one) :
    ∃ Φ : SnGaussRat → T,
      (Φ qZero = R.zero ∧ Φ qOne = R.one) ∧
      (∀ x y, Φ (qAdd x y) = R.add (Φ x) (Φ y)) ∧
      (∀ x y, Φ (qMul x y) = R.mul (Φ x) (Φ y)) ∧
      (∀ a, Φ (embedGauss a) = φ a) ∧
      (∀ Ψ : SnGaussRat → T,
        (∀ x y, Ψ (qAdd x y) = R.add (Ψ x) (Ψ y)) →
        (∀ x y, Ψ (qMul x y) = R.mul (Ψ x) (Ψ y)) →
        (∀ a, Ψ (embedGauss a) = φ a) →
        ∀ z, Ψ z = Φ z) := by
  have hinv_comm : ∀ d hd, R.mul (inv d hd) (φ d) = R.one := fun d hd =>
    (R.mul_comm _ _).trans (hinv d hd)
  let Φ : SnGaussRat → T :=
    Quotient.lift
      (fun p => R.mul (φ p.num) (inv p.den p.den_ne))
      (fun p q h => by
        have hm := congrArg φ h
        rw [hmul, hmul] at hm
        calc
          R.mul (φ p.num) (inv p.den p.den_ne)
              = R.mul (R.mul (φ p.num) (inv p.den p.den_ne)) R.one := (R.mul_one _).symm
          _   = R.mul (R.mul (φ p.num) (inv p.den p.den_ne)) (R.mul (φ q.den) (inv q.den q.den_ne)) := by
                  rw [hinv q.den q.den_ne]
          _   = R.mul (R.mul (φ p.num) (φ q.den)) (R.mul (inv p.den p.den_ne) (inv q.den q.den_ne)) := by
                  rw [R.mul_assoc, ← R.mul_assoc (inv p.den p.den_ne) (φ q.den) _,
                      R.mul_comm (inv p.den p.den_ne) (φ q.den),
                      R.mul_assoc (φ q.den) (inv p.den p.den_ne) _, ← R.mul_assoc]
          _   = R.mul (R.mul (φ q.num) (φ p.den)) (R.mul (inv p.den p.den_ne) (inv q.den q.den_ne)) := by
                  rw [hm]
          _   = R.mul (φ q.num) (R.mul (R.mul (φ p.den) (inv p.den p.den_ne)) (inv q.den q.den_ne)) := by
                  rw [R.mul_assoc (φ q.num) (φ p.den) _, ← R.mul_assoc (φ p.den) (inv p.den p.den_ne) _]
          _   = R.mul (φ q.num) (inv q.den q.den_ne) := by rw [hinv p.den p.den_ne, R.one_mul])
  have hΦemb : ∀ a, Φ (embedGauss a) = φ a := by
    intro a
    change R.mul (φ a) (inv gOne gOne_ne_gZero) = φ a
    have hone_inv : inv gOne gOne_ne_gZero = R.one := by
      have hi := hinv gOne gOne_ne_gZero
      rwa [h1, R.one_mul] at hi
    rw [hone_inv, R.mul_one]
  have hΦzero : Φ qZero = R.zero := (hΦemb gZero).trans h0
  have hΦone : Φ qOne = R.one := (hΦemb gOne).trans h1
  have hΦmul : ∀ x y, Φ (qMul x y) = R.mul (Φ x) (Φ y) := by
    intro x y
    induction x using Quotient.ind with | _ p =>
    induction y using Quotient.ind with | _ q =>
    change R.mul (φ (gMul p.num q.num)) (inv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne)) =
           R.mul (R.mul (φ p.num) (inv p.den p.den_ne)) (R.mul (φ q.num) (inv q.den q.den_ne))
    have hinv_mul : inv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne) =
                    R.mul (inv p.den p.den_ne) (inv q.den q.den_ne) := by
      let iPQ := inv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne)
      let iP := inv p.den p.den_ne
      let iQ := inv q.den q.den_ne
      have hm : R.mul (R.mul (φ p.den) (φ q.den)) iPQ = R.one := by
        rw [← hmul]; exact hinv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne)
      calc
        iPQ = R.mul R.one iPQ := (R.one_mul iPQ).symm
        _   = R.mul (R.mul iP (φ p.den)) iPQ := by rw [hinv_comm p.den p.den_ne]
        _   = R.mul iP (R.mul (φ p.den) iPQ) := R.mul_assoc _ _ _
        _   = R.mul iP (R.mul (R.mul R.one (φ p.den)) iPQ) := by rw [R.one_mul]
        _   = R.mul iP (R.mul (R.mul (R.mul iQ (φ q.den)) (φ p.den)) iPQ) := by rw [hinv_comm q.den q.den_ne]
        _   = R.mul iP (R.mul (R.mul iQ (R.mul (φ q.den) (φ p.den))) iPQ) := by
                rw [R.mul_assoc iQ (φ q.den) (φ p.den)]
        _   = R.mul iP (R.mul iQ (R.mul (R.mul (φ p.den) (φ q.den)) iPQ)) := by
                rw [R.mul_comm (φ q.den) (φ p.den), R.mul_assoc iQ (R.mul (φ p.den) (φ q.den)) iPQ]
        _   = R.mul (R.mul iP iQ) (R.mul (R.mul (φ p.den) (φ q.den)) iPQ) := (R.mul_assoc _ _ _).symm
        _   = R.mul iP iQ := by rw [hm, R.mul_one]
    rw [hmul, hinv_mul, R.mul_assoc, ← R.mul_assoc (φ q.num) (inv p.den p.den_ne) _,
        R.mul_comm (φ q.num) (inv p.den p.den_ne),
        R.mul_assoc (inv p.den p.den_ne) (φ q.num) _, ← R.mul_assoc]
  have hΦadd : ∀ x y, Φ (qAdd x y) = R.add (Φ x) (Φ y) := by
    intro x y
    induction x using Quotient.ind with | _ p =>
    induction y using Quotient.ind with | _ q =>
    change R.mul (φ (gAdd (gMul p.num q.den) (gMul q.num p.den)))
                 (inv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne)) =
           R.add (R.mul (φ p.num) (inv p.den p.den_ne)) (R.mul (φ q.num) (inv q.den q.den_ne))
    have h1x : R.mul (φ (gMul p.num q.den)) (inv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne)) =
               R.mul (φ p.num) (inv p.den p.den_ne) := by
      have hq : qMk (gMul p.num q.den) (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne) =
                qMk p.num p.den p.den_ne :=
        qMk_sound (by rw [gMul_assoc, gMul_comm q.den p.den])
      have hc := congrArg Φ hq
      exact hc
    have h2x : R.mul (φ (gMul q.num p.den)) (inv (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne)) =
               R.mul (φ q.num) (inv q.den q.den_ne) := by
      have hq : qMk (gMul q.num p.den) (gMul p.den q.den) (gMul_ne_zero p.den_ne q.den_ne) =
                qMk q.num q.den q.den_ne :=
        qMk_sound (by rw [gMul_assoc, gMul_comm p.den q.den])
      have hc := congrArg Φ hq
      exact hc
    rw [hadd, R.distrib_r, h1x, h2x]
  refine ⟨Φ, ⟨hΦzero, hΦone⟩, hΦadd, hΦmul, hΦemb, ?_⟩
  intro Ψ hΨadd hΨmul hΨemb z
  induction z using Quotient.ind with | _ p =>
  have hp_eq : qMk p.num p.den p.den_ne =
               qMul (embedGauss p.num) (qMk gOne p.den p.den_ne) :=
    qMk_sound (by rw [gMul_one_right, gMul_one_left])
  have hp_inv : qMul (embedGauss p.den) (qMk gOne p.den p.den_ne) = qOne :=
    qMk_sound (by
      change gMul (gMul p.den gOne) gOne = gMul gOne (gMul gOne p.den)
      rw [gMul_one_right, gMul_one_right, gMul_one_left, gMul_one_left])
  have hΨ_one : Ψ qOne = R.one := (hΨemb gOne).trans h1
  have hΨ_inv : Ψ (qMk gOne p.den p.den_ne) = inv p.den p.den_ne := by
    have hm := congrArg Ψ hp_inv
    rw [hΨmul, hΨemb, hΨ_one] at hm
    calc
      Ψ (qMk gOne p.den p.den_ne)
          = R.mul R.one (Ψ (qMk gOne p.den p.den_ne)) := (R.one_mul _).symm
      _   = R.mul (R.mul (inv p.den p.den_ne) (φ p.den)) (Ψ (qMk gOne p.den p.den_ne)) := by
              rw [hinv_comm p.den p.den_ne]
      _   = R.mul (inv p.den p.den_ne) (R.mul (φ p.den) (Ψ (qMk gOne p.den p.den_ne))) :=
              R.mul_assoc _ _ _
      _   = inv p.den p.den_ne := by rw [hm, R.mul_one]
  calc
    Ψ (Quotient.mk qSetoid p)
        = Ψ (qMul (embedGauss p.num) (qMk gOne p.den p.den_ne)) := congrArg Ψ hp_eq
    _   = R.mul (Ψ (embedGauss p.num)) (Ψ (qMk gOne p.den p.den_ne)) := hΨmul _ _
    _   = R.mul (φ p.num) (inv p.den p.den_ne) := by rw [hΨemb, hΨ_inv]

/-! ### Declared Demand Basis `B_GaussRat = {Q_hom, Q_inj, Q_inv, Q_gen}`

`GaussLocExtension` includes an inverse function as data. The four countermodels
test omission of these bundled conditions within that comparison class;
they do not establish a globally shortest axiom system.
-/

structure GaussLocExtension where
  T   : Type
  R   : CommRingStruct T
  ι   : SnGauss → T
  inv : SnGauss → T

def Q_hom (E : GaussLocExtension) : Prop :=
  E.ι gZero = E.R.zero ∧
  E.ι gOne = E.R.one ∧
  (∀ a b, E.ι (gAdd a b) = E.R.add (E.ι a) (E.ι b)) ∧
  (∀ a b, E.ι (gMul a b) = E.R.mul (E.ι a) (E.ι b))

def Q_inj (E : GaussLocExtension) : Prop :=
  ∀ a b, E.ι a = E.ι b → a = b

def Q_inv (E : GaussLocExtension) : Prop :=
  ∀ d, d ≠ gZero → E.R.mul (E.ι d) (E.inv d) = E.R.one

def Q_gen (E : GaussLocExtension) : Prop :=
  ∀ x : E.T, ∃ n d : SnGauss, d ≠ gZero ∧ E.R.mul x (E.ι d) = E.ι n

theorem bGaussRat_sufficient (E : GaussLocExtension)
    (hHom : Q_hom E) (hInj : Q_inj E) (hInv : Q_inv E) (hGen : Q_gen E) :
    ∃ Φ : SnGaussRat → E.T,
      (∀ x y, Φ (qAdd x y) = E.R.add (Φ x) (Φ y)) ∧
      (∀ x y, Φ (qMul x y) = E.R.mul (Φ x) (Φ y)) ∧
      (∀ a, Φ (embedGauss a) = E.ι a) ∧
      (∀ z w, Φ z = Φ w → z = w) ∧
      (∀ y : E.T, ∃ z : SnGaussRat, Φ z = y) := by
  obtain ⟨Φ, ⟨hΦ0, _⟩, hΦadd, hΦmul, hΦemb, _⟩ :=
    snGaussRat_universal_property E.R E.ι hHom.1 hHom.2.1 hHom.2.2.1 hHom.2.2.2
      (fun d _ => E.inv d) (fun d hd => hInv d hd)
  have hnegΦ : ∀ u, Φ (qNeg u) = E.R.neg (Φ u) := by
    intro u
    have hz : E.R.add (Φ u) (Φ (qNeg u)) = E.R.zero := by
      rw [← hΦadd, qAdd_neg_right, hΦ0]
    have hs := congrArg (E.R.add (E.R.neg (Φ u))) hz
    rw [← E.R.add_assoc, E.R.neg_add, E.R.zero_add, E.R.add_zero] at hs
    exact hs
  have hΦsub : ∀ u v, Φ (qSub u v) = E.R.add (Φ u) (E.R.neg (Φ v)) := fun u v => by
    dsimp only [qSub]; rw [hΦadd, hnegΦ]
  refine ⟨Φ, hΦadd, hΦmul, hΦemb, ?_, ?_⟩
  · intro z w hzw
    have hdiff0 : Φ (qSub z w) = E.R.zero := by
      rw [hΦsub, hzw, E.R.add_neg]
    generalize hq : qSub z w = dq at hdiff0
    have hp0_iff : ∀ u : SnGaussRat, Φ u = E.R.zero → u = qZero := by
      intro u hu
      induction u using Quotient.ind with | _ p =>
      have hnum0 : Φ (embedGauss p.num) = E.R.zero := by
        have hd : qMul (qMk p.num p.den p.den_ne) (embedGauss p.den) = embedGauss p.num :=
          qMk_sound (by
            change gMul (gMul p.num p.den) gOne = gMul p.num (gMul p.den gOne)
            rw [gMul_one_right, gMul_one_right])
        have hc := congrArg Φ hd
        rw [hΦmul] at hc
        change E.R.mul (Φ (Quotient.mk qSetoid p)) (Φ (embedGauss p.den)) = Φ (embedGauss p.num) at hc
        rw [hu] at hc
        have hzm : E.R.mul E.R.zero (Φ (embedGauss p.den)) = E.R.zero := by
          have h1 : E.R.mul (E.R.add E.R.zero E.R.zero) (Φ (embedGauss p.den)) =
                    E.R.add (E.R.mul E.R.zero (Φ (embedGauss p.den)))
                            (E.R.mul E.R.zero (Φ (embedGauss p.den))) := E.R.distrib_r _ _ _
          rw [E.R.zero_add] at h1
          have h2 := congrArg (fun v => E.R.add v (E.R.neg (E.R.mul E.R.zero (Φ (embedGauss p.den))))) h1
          rw [E.R.add_neg, E.R.add_assoc, E.R.add_neg, E.R.add_zero] at h2
          exact h2.symm
        rw [hzm] at hc
        exact hc.symm
      rw [hΦemb, ← hHom.1] at hnum0
      have hp0 : p.num = gZero := hInj _ _ hnum0
      exact qMk_sound (by rw [hp0, gMul_zero_left, gMul_zero_left])
    have hdz : qSub z w = qZero := by rw [hq]; exact hp0_iff dq hdiff0
    have hs := congrArg (fun u => qAdd u w) hdz
    dsimp only [qSub] at hs
    rw [qAdd_assoc, qAdd_neg_left, qAdd_zero_right, qAdd_zero_left] at hs
    exact hs
  · intro y
    obtain ⟨n, d, hd, hyd⟩ := hGen y
    refine ⟨qMk n d hd, ?_⟩
    have hm : E.R.mul (Φ (qMk n d hd)) (E.ι d) = E.ι n := by
      rw [← hΦemb d, ← hΦmul]
      have hq : qMul (qMk n d hd) (embedGauss d) = embedGauss n :=
        qMk_sound (by rw [gMul_one_right, gMul_one_right, gMul_comm n d])
      rw [hq, hΦemb]
    have hmul_inv : E.R.mul (Φ (qMk n d hd)) (E.R.mul (E.ι d) (E.inv d)) =
                    E.R.mul y (E.R.mul (E.ι d) (E.inv d)) := by
      rw [← E.R.mul_assoc, hm, ← E.R.mul_assoc, hyd]
    rwa [hInv d hd, E.R.mul_one, E.R.mul_one] at hmul_inv

/-- Countermodel Q1 (drop `Q_inv`): `SnGauss` itself (`2` has no inverse by `snGauss_no_half`). -/
def cmQRatGauss : GaussLocExtension where
  T   := SnGauss
  R   := snGaussRing
  ι   := id
  inv := fun _ => gOne

theorem cm_qrat_drop_inv_gauss :
    Q_hom cmQRatGauss ∧ Q_inj cmQRatGauss ∧ ¬ Q_inv cmQRatGauss ∧ Q_gen cmQRatGauss := by
  refine ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ h => h, ?_, ?_⟩
  · intro hInv
    have h2 := hInv (embedInt bTwo) gTwo_ne_gZero
    exact snGauss_no_half ⟨cmQRatGauss.inv (embedInt bTwo), h2⟩
  · intro x
    refine ⟨x, gOne, gOne_ne_gZero, gMul_one_right x⟩

/-- Countermodel Q2 (drop `Q_inj`): zero ring `Unit` (forced under `Q_hom ∧ Q_inv` if `ι` collapses a nonzero element). -/
def unitRing : CommRingStruct Unit where
  zero := (); one := ()
  add := fun _ _ => (); neg := fun _ => (); mul := fun _ _ => ()
  zero_add := fun () => rfl; add_zero := fun () => rfl
  add_assoc := fun _ _ _ => rfl; add_comm := fun _ _ => rfl
  add_neg := fun _ => rfl; neg_add := fun _ => rfl
  one_mul := fun () => rfl; mul_one := fun () => rfl
  mul_assoc := fun _ _ _ => rfl; mul_comm := fun _ _ => rfl
  distrib_l := fun _ _ _ => rfl; distrib_r := fun _ _ _ => rfl

def cmQRatUnit : GaussLocExtension where
  T   := Unit
  R   := unitRing
  ι   := fun _ => ()
  inv := fun _ => ()

theorem cm_qrat_drop_inj_zero_ring :
    Q_hom cmQRatUnit ∧ ¬ Q_inj cmQRatUnit ∧ Q_inv cmQRatUnit ∧ Q_gen cmQRatUnit := by
  refine ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_, fun _ _ => rfl, ?_⟩
  · intro hInj
    exact gOne_ne_gZero (hInj gOne gZero rfl)
  · intro x; cases x; exact ⟨gZero, gOne, gOne_ne_gZero, rfl⟩

/-- Countermodel Q3 (drop `Q_gen`): product ring `SnGaussRat × SnGaussRat` misses `(qOne, qZero)`. -/
def prodGaussRatRing : CommRingStruct (SnGaussRat × SnGaussRat) where
  zero      := (qZero, qZero)
  one       := (qOne, qOne)
  add       := fun x y => (qAdd x.1 y.1, qAdd x.2 y.2)
  neg       := fun x => (qNeg x.1, qNeg x.2)
  mul       := fun x y => (qMul x.1 y.1, qMul x.2 y.2)
  zero_add  := fun ⟨a, b⟩ => Prod.ext (qAdd_zero_left a) (qAdd_zero_left b)
  add_zero  := fun ⟨a, b⟩ => Prod.ext (qAdd_zero_right a) (qAdd_zero_right b)
  add_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (qAdd_assoc a1 a2 a3) (qAdd_assoc b1 b2 b3)
  add_comm  := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext (qAdd_comm a1 a2) (qAdd_comm b1 b2)
  add_neg   := fun ⟨a, b⟩ => Prod.ext (qAdd_neg_right a) (qAdd_neg_right b)
  neg_add   := fun ⟨a, b⟩ => Prod.ext (qAdd_neg_left a) (qAdd_neg_left b)
  one_mul   := fun ⟨a, b⟩ => Prod.ext (qMul_one_left a) (qMul_one_left b)
  mul_one   := fun ⟨a, b⟩ => Prod.ext (qMul_one_right a) (qMul_one_right b)
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (qMul_assoc a1 a2 a3) (qMul_assoc b1 b2 b3)
  mul_comm  := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext (qMul_comm a1 a2) (qMul_comm b1 b2)
  distrib_l := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (qMul_distrib_left a1 a2 a3) (qMul_distrib_left b1 b2 b3)
  distrib_r := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => Prod.ext (qMul_distrib_right a1 a2 a3) (qMul_distrib_right b1 b2 b3)

def cmQRatProd : GaussLocExtension where
  T   := SnGaussRat × SnGaussRat
  R   := prodGaussRatRing
  ι   := fun z => (embedGauss z, embedGauss z)
  inv := fun d => (qInv (embedGauss d), qInv (embedGauss d))

theorem cm_qrat_drop_gen_prod :
    Q_hom cmQRatProd ∧ Q_inj cmQRatProd ∧ Q_inv cmQRatProd ∧ ¬ Q_gen cmQRatProd := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b; exact Prod.ext (embedGauss_add a b) (embedGauss_add a b)
  · intro a b; exact Prod.ext (embedGauss_mul a b) (embedGauss_mul a b)
  · intro a b h; exact embedGauss_inj (congrArg Prod.fst h)
  · intro d hd
    have hne : embedGauss d ≠ qZero := fun h => hd (embedGauss_inj h)
    exact Prod.ext (qMul_inv_right _ hne) (qMul_inv_right _ hne)
  · intro hGen
    obtain ⟨n, d, hd, hEq⟩ := hGen (qOne, qZero)
    have h1 : embedGauss d = embedGauss n := by
      have hf := congrArg Prod.fst hEq
      simpa [cmQRatProd, prodGaussRatRing, qMul_one_left] using hf
    have h2 : qZero = embedGauss n := by
      have hs := congrArg Prod.snd hEq
      simpa [cmQRatProd, prodGaussRatRing, qMul_zero_left] using hs
    have hd0 : embedGauss d = qZero := h1.trans h2.symm
    exact hd (embedGauss_inj hd0)

/-- Countermodel Q4 (drop `Q_hom`): swap `gOne` and `gNeg gOne` (keeping `gZero` fixed so `Q_inv` still holds). -/
def swapGaussOneNegOne (z : SnGauss) : SnGauss :=
  if z = gOne then gNeg gOne else if z = gNeg gOne then gOne else z

theorem swapGaussOneNegOne_involutive (z : SnGauss) :
    swapGaussOneNegOne (swapGaussOneNegOne z) = z := by
  dsimp only [swapGaussOneNegOne]
  have hne : gNeg gOne ≠ gOne := by
    intro h
    have hr := congrArg (fun u => balIntToInt u.re) h
    have h1 : balIntToInt (gNeg gOne).re = -1 := rfl
    have h2 : balIntToInt gOne.re = 1 := rfl
    rw [h1, h2] at hr
    omega
  by_cases h1 : z = gOne
  · subst h1; rw [if_pos rfl, if_neg hne, if_pos rfl]
  · rw [if_neg h1]
    by_cases h2 : z = gNeg gOne
    · subst h2; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h2, if_neg h1, if_neg h2]

theorem swapGaussOneNegOne_ne_zero {z : SnGauss} (hz : z ≠ gZero) :
    swapGaussOneNegOne z ≠ gZero := by
  dsimp only [swapGaussOneNegOne]
  split
  · intro h
    have hr := congrArg (fun u => balIntToInt u.re) h
    have h1 : balIntToInt (gNeg gOne).re = -1 := rfl
    have h0 : balIntToInt gZero.re = 0 := rfl
    rw [h1, h0] at hr; omega
  · split
    · exact gOne_ne_gZero
    · exact hz

def cmQRatSwappedHom : GaussLocExtension where
  T   := SnGaussRat
  R   := snGaussRatRing
  ι   := fun z => embedGauss (swapGaussOneNegOne z)
  inv := fun d => qInv (embedGauss (swapGaussOneNegOne d))

theorem cm_qrat_drop_hom_swapped :
    ¬ Q_hom cmQRatSwappedHom ∧ Q_inj cmQRatSwappedHom ∧
    Q_inv cmQRatSwappedHom ∧ Q_gen cmQRatSwappedHom := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hHom
    have hsw : swapGaussOneNegOne gOne = gNeg gOne := if_pos rfl
    have h1 : embedGauss (gNeg gOne) = qOne := by
      simpa [cmQRatSwappedHom, hsw, snGaussRatRing] using hHom.2.1
    have hre := congrArg (fun u => balIntToInt u.re) (embedGauss_inj h1)
    have ha : balIntToInt (gNeg gOne).re = -1 := rfl
    have hb : balIntToInt gOne.re = 1 := rfl
    rw [ha, hb] at hre; omega
  · intro a b h
    have he := congrArg swapGaussOneNegOne (embedGauss_inj h)
    rwa [swapGaussOneNegOne_involutive, swapGaussOneNegOne_involutive] at he
  · intro d hd
    have hne : embedGauss (swapGaussOneNegOne d) ≠ qZero := fun h =>
      swapGaussOneNegOne_ne_zero hd (embedGauss_inj h)
    exact qMul_inv_right _ hne
  · intro x
    induction x using Quotient.ind with | _ p =>
    refine ⟨swapGaussOneNegOne p.num, swapGaussOneNegOne p.den, swapGaussOneNegOne_ne_zero p.den_ne, ?_⟩
    dsimp only [cmQRatSwappedHom, snGaussRatRing]
    rw [swapGaussOneNegOne_involutive, swapGaussOneNegOne_involutive]
    exact qMk_sound (by rw [gMul_one_right, gMul_one_right, gMul_comm p.num p.den])

/-! ## 5.4 Canonical Reduced Representation and Explicit Encodings (`Q1`, `Q2`)

The five-glyph and two-glyph encoders below are injective constructions.
Absence of one half from the Gaussian integer image does not by itself prove
a positive fresh-glyph minimum; such a minimum needs a declared rival class
of grammars and readers with the relevant semantic restrictions.
-/

theorem gNorm_toInt_pos {d : SnGauss} (hd : d ≠ gZero) :
    0 < balIntToInt (gNorm d) := by
  obtain ⟨m1, hm1⟩ := bMul_self_eq_embedTally d.re
  obtain ⟨m2, hm2⟩ := bMul_self_eq_embedTally d.im
  have hnorm : gNorm d = embedTally (tAdd m1 m2) := by
    dsimp only [gNorm]
    rw [hm1, hm2, embedTally_add]
  have hne : gNorm d ≠ bZero := fun h => hd ((gNorm_eq_zero_iff d).mp h)
  have hnt : balIntToInt (gNorm d) ≠ 0 := by
    intro hz
    exact hne (by rw [← intToBalInt_balIntToInt (gNorm d), hz]; rfl)
  rw [hnorm, balIntToInt_embed]
  have h0 : 0 ≤ (tallyToNat (tAdd m1 m2) : Int) := Int.natCast_nonneg _
  rw [hnorm, balIntToInt_embed] at hnt
  omega

private theorem int_dvd_of_nat_dvd_natAbs {g : Nat} {a : Int} (h : g ∣ a.natAbs) :
    (g : Int) ∣ a := by
  cases a with
  | ofNat n =>
      rcases h with ⟨k, hk⟩
      have hna : (Int.ofNat n).natAbs = n := rfl
      rw [hna] at hk
      exact ⟨(k : Int), by change (n : Int) = (g : Int) * (k : Int); rw [hk, Int.natCast_mul]⟩
  | negSucc n =>
      rcases h with ⟨k, hk⟩
      refine ⟨-(k : Int), ?_⟩
      change -((n + 1 : Nat) : Int) = (g : Int) * -(k : Int)
      have hna : (Int.negSucc n).natAbs = n + 1 := rfl
      rw [hna] at hk
      rw [Int.mul_neg, ← Int.natCast_mul, ← hk]

private theorem int_natAbs_ediv_of_dvd {a : Int} {g : Nat} (hg : 0 < g) (h : g ∣ a.natAbs) :
    (a / (g : Int)).natAbs = a.natAbs / g := by
  have hdvd : (g : Int) ∣ a := int_dvd_of_nat_dvd_natAbs h
  have hmul : (a / (g : Int)) * (g : Int) = a := Int.ediv_mul_cancel hdvd
  have hna := congrArg Int.natAbs hmul
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hna
  exact Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hg) hna

private theorem int_mul_cancel_right {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp hsub with
  | inl hab => omega
  | inr hc0 => exact absurd hc0 hc

private theorem nat_gcd_double_mul_right (a b c k : Nat) :
    Nat.gcd (Nat.gcd (a * k) (b * k)) (c * k) = Nat.gcd (Nat.gcd a b) c * k := by
  rw [Nat.gcd_mul_right a k b, Nat.gcd_mul_right (Nat.gcd a b) k c]

private theorem nat_gcd_reduce_one {a b c : Nat} (hc : 0 < c) :
    let g := Nat.gcd (Nat.gcd a b) c
    Nat.gcd (Nat.gcd (a / g) (b / g)) (c / g) = 1 := by
  intro g
  have hg_pos : 0 < g := by
    by_cases h0 : g = 0
    · have hc0 := (Nat.gcd_eq_zero_iff.mp h0).2
      omega
    · exact Nat.pos_of_ne_zero h0
  have hdvd_ab : g ∣ Nat.gcd a b := Nat.gcd_dvd_left _ c
  have hdvd_a : g ∣ a := Nat.dvd_trans hdvd_ab (Nat.gcd_dvd_left a b)
  have hdvd_b : g ∣ b := Nat.dvd_trans hdvd_ab (Nat.gcd_dvd_right a b)
  have hdvd_c : g ∣ c := Nat.gcd_dvd_right _ c
  have hmul : Nat.gcd (Nat.gcd (a / g) (b / g)) (c / g) * g = 1 * g := by
    rw [← nat_gcd_double_mul_right (a / g) (b / g) (c / g) g]
    rw [Nat.div_mul_cancel hdvd_a, Nat.div_mul_cancel hdvd_b, Nat.div_mul_cancel hdvd_c]
    exact (Nat.one_mul g).symm
  exact Nat.eq_of_mul_eq_mul_right hg_pos hmul

def gaussRatCanonTuple (p : GaussFracRaw) : Int × Int × Nat :=
  let z' := gMul p.num (gConj p.den)
  let r  := balIntToInt z'.re
  let j  := balIntToInt z'.im
  let d  := Int.natAbs (balIntToInt (gNorm p.den))
  let g  := Nat.gcd (Nat.gcd r.natAbs j.natAbs) d
  (r / (g : Int), j / (g : Int), d / g)

theorem gaussRatCanonTuple_respects {p q : GaussFracRaw} (hpq : qEquiv p q) :
    gaussRatCanonTuple p = gaussRatCanonTuple q := by
  dsimp only [gaussRatCanonTuple]
  -- Cross-multiply equivalence by conjugates to relate rationalized forms.
  have hcross : gMul (gMul p.num (gConj p.den)) (embedInt (gNorm q.den)) =
                gMul (gMul q.num (gConj q.den)) (embedInt (gNorm p.den)) := by
    calc
      gMul (gMul p.num (gConj p.den)) (embedInt (gNorm q.den))
          = gMul (gMul p.num (gConj p.den)) (gMul q.den (gConj q.den)) := by rw [gMul_conj_eq_norm q.den]
      _   = gMul (gMul p.num q.den) (gMul (gConj p.den) (gConj q.den)) := gMul_swap_mid _ _ _ _
      _   = gMul (gMul q.num p.den) (gMul (gConj q.den) (gConj p.den)) := by
              rw [hpq, gMul_comm (gConj p.den) (gConj q.den)]
      _   = gMul (gMul q.num (gConj q.den)) (gMul p.den (gConj p.den)) := gMul_swap_mid _ _ _ _
      _   = gMul (gMul q.num (gConj q.den)) (embedInt (gNorm p.den)) := by rw [gMul_conj_eq_norm p.den]
  let zp := gMul p.num (gConj p.den)
  let zq := gMul q.num (gConj q.den)
  let dpPos := gNorm_toInt_pos p.den_ne
  let dqPos := gNorm_toInt_pos q.den_ne
  let dp : Nat := Int.natAbs (balIntToInt (gNorm p.den))
  let dq : Nat := Int.natAbs (balIntToInt (gNorm q.den))
  have hdp_cast : (dp : Int) = balIntToInt (gNorm p.den) := Int.natAbs_of_nonneg (Int.le_of_lt dpPos)
  have hdq_cast : (dq : Int) = balIntToInt (gNorm q.den) := Int.natAbs_of_nonneg (Int.le_of_lt dqPos)
  have hdp_pos : 0 < dp := by omega
  have hdq_pos : 0 < dq := by omega
  have hre : balIntToInt zp.re * (dq : Int) = balIntToInt zq.re * (dp : Int) := by
    have hc := congrArg (fun z => balIntToInt z.re) hcross
    change balIntToInt (bSub (bMul zp.re (gNorm q.den)) (bMul zp.im bZero)) =
           balIntToInt (bSub (bMul zq.re (gNorm p.den)) (bMul zq.im bZero)) at hc
    have h0 : bNeg (bMul zp.im bZero) = bZero := by rw [bMul_zero_right]; rfl
    have h1 : bNeg (bMul zq.im bZero) = bZero := by rw [bMul_zero_right]; rfl
    dsimp only [bSub] at hc
    rw [h0, h1, bAdd_zero_right, bAdd_zero_right, balIntToInt_mul, balIntToInt_mul] at hc
    rwa [← hdq_cast, ← hdp_cast] at hc
  have him : balIntToInt zp.im * (dq : Int) = balIntToInt zq.im * (dp : Int) := by
    have hc := congrArg (fun z => balIntToInt z.im) hcross
    change balIntToInt (bAdd (bMul zp.re bZero) (bMul zp.im (gNorm q.den))) =
           balIntToInt (bAdd (bMul zq.re bZero) (bMul zq.im (gNorm p.den))) at hc
    rw [bMul_zero_right, bMul_zero_right, bAdd_zero_left, bAdd_zero_left,
        balIntToInt_mul, balIntToInt_mul] at hc
    rwa [← hdq_cast, ← hdp_cast] at hc
  let gp := Nat.gcd (Nat.gcd (balIntToInt zp.re).natAbs (balIntToInt zp.im).natAbs) dp
  let gq := Nat.gcd (Nat.gcd (balIntToInt zq.re).natAbs (balIntToInt zq.im).natAbs) dq
  have hgp_pos : 0 < gp := by
    by_cases h0 : gp = 0
    · have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
    · exact Nat.pos_of_ne_zero h0
  have hgq_pos : 0 < gq := by
    by_cases h0 : gq = 0
    · have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
    · exact Nat.pos_of_ne_zero h0
  have hdvd_p_re : (gp : Int) ∣ balIntToInt zp.re :=
    int_dvd_of_nat_dvd_natAbs (Nat.dvd_trans (Nat.gcd_dvd_left _ dp) (Nat.gcd_dvd_left _ _))
  have hdvd_p_im : (gp : Int) ∣ balIntToInt zp.im :=
    int_dvd_of_nat_dvd_natAbs (Nat.dvd_trans (Nat.gcd_dvd_left _ dp) (Nat.gcd_dvd_right _ _))
  have hdvd_p_d  : gp ∣ dp := Nat.gcd_dvd_right _ dp
  have hdvd_q_re : (gq : Int) ∣ balIntToInt zq.re :=
    int_dvd_of_nat_dvd_natAbs (Nat.dvd_trans (Nat.gcd_dvd_left _ dq) (Nat.gcd_dvd_left _ _))
  have hdvd_q_im : (gq : Int) ∣ balIntToInt zq.im :=
    int_dvd_of_nat_dvd_natAbs (Nat.dvd_trans (Nat.gcd_dvd_left _ dq) (Nat.gcd_dvd_right _ _))
  have hdvd_q_d  : gq ∣ dq := Nat.gcd_dvd_right _ dq
  let rp' := balIntToInt zp.re / (gp : Int)
  let jp' := balIntToInt zp.im / (gp : Int)
  let dp' := dp / gp
  let rq' := balIntToInt zq.re / (gq : Int)
  let jq' := balIntToInt zq.im / (gq : Int)
  let dq' := dq / gq
  have hre' : rp' * (dq' : Int) = rq' * (dp' : Int) := by
    have hmul : (rp' * (dq' : Int)) * ((gp : Int) * (gq : Int)) =
                (rq' * (dp' : Int)) * ((gp : Int) * (gq : Int)) := by
      calc
        (rp' * (dq' : Int)) * ((gp : Int) * (gq : Int))
            = (rp' * (gp : Int)) * ((dq' : Int) * (gq : Int)) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (dq' : Int) (gp : Int) (gq : Int),
                    Int.mul_comm (dq' : Int) (gp : Int), Int.mul_assoc (gp : Int) (dq' : Int) _,
                    ← Int.mul_assoc]
        _   = balIntToInt zp.re * (dq : Int) := by
                rw [Int.ediv_mul_cancel hdvd_p_re, ← Int.natCast_mul, Nat.div_mul_cancel hdvd_q_d]
        _   = balIntToInt zq.re * (dp : Int) := hre
        _   = (rq' * (gq : Int)) * ((dp' : Int) * (gp : Int)) := by
                rw [Int.ediv_mul_cancel hdvd_q_re, ← Int.natCast_mul, Nat.div_mul_cancel hdvd_p_d]
        _   = (rq' * (dp' : Int)) * ((gp : Int) * (gq : Int)) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (gq : Int) (dp' : Int) (gp : Int),
                    Int.mul_comm (gq : Int) (dp' : Int), Int.mul_assoc (dp' : Int) (gq : Int) (gp : Int),
                    Int.mul_comm (gq : Int) (gp : Int), ← Int.mul_assoc]
    have hgne : (gp : Int) * (gq : Int) ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
    exact int_mul_cancel_right hgne hmul
  have him' : jp' * (dq' : Int) = jq' * (dp' : Int) := by
    have hmul : (jp' * (dq' : Int)) * ((gp : Int) * (gq : Int)) =
                (jq' * (dp' : Int)) * ((gp : Int) * (gq : Int)) := by
      calc
        (jp' * (dq' : Int)) * ((gp : Int) * (gq : Int))
            = (jp' * (gp : Int)) * ((dq' : Int) * (gq : Int)) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (dq' : Int) (gp : Int) (gq : Int),
                    Int.mul_comm (dq' : Int) (gp : Int), Int.mul_assoc (gp : Int) (dq' : Int) _,
                    ← Int.mul_assoc]
        _   = balIntToInt zp.im * (dq : Int) := by
                rw [Int.ediv_mul_cancel hdvd_p_im, ← Int.natCast_mul, Nat.div_mul_cancel hdvd_q_d]
        _   = balIntToInt zq.im * (dp : Int) := him
        _   = (jq' * (gq : Int)) * ((dp' : Int) * (gp : Int)) := by
                rw [Int.ediv_mul_cancel hdvd_q_im, ← Int.natCast_mul, Nat.div_mul_cancel hdvd_p_d]
        _   = (jq' * (dp' : Int)) * ((gp : Int) * (gq : Int)) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (gq : Int) (dp' : Int) (gp : Int),
                    Int.mul_comm (gq : Int) (dp' : Int), Int.mul_assoc (dp' : Int) (gq : Int) (gp : Int),
                    Int.mul_comm (gq : Int) (gp : Int), ← Int.mul_assoc]
    have hgne : (gp : Int) * (gq : Int) ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
    exact int_mul_cancel_right hgne hmul
  have hgcd_p : Nat.gcd (Nat.gcd rp'.natAbs jp'.natAbs) dp' = 1 := by
    have hrn := int_natAbs_ediv_of_dvd hgp_pos (Nat.dvd_trans (Nat.gcd_dvd_left _ dp) (Nat.gcd_dvd_left _ _))
    have hjn := int_natAbs_ediv_of_dvd hgp_pos (Nat.dvd_trans (Nat.gcd_dvd_left _ dp) (Nat.gcd_dvd_right _ _))
    change Nat.gcd (Nat.gcd (balIntToInt zp.re / ↑gp).natAbs (balIntToInt zp.im / ↑gp).natAbs) (dp / gp) = 1
    rw [hrn, hjn]
    exact nat_gcd_reduce_one hdp_pos
  have hgcd_q : Nat.gcd (Nat.gcd rq'.natAbs jq'.natAbs) dq' = 1 := by
    have hrn := int_natAbs_ediv_of_dvd hgq_pos (Nat.dvd_trans (Nat.gcd_dvd_left _ dq) (Nat.gcd_dvd_left _ _))
    have hjn := int_natAbs_ediv_of_dvd hgq_pos (Nat.dvd_trans (Nat.gcd_dvd_left _ dq) (Nat.gcd_dvd_right _ _))
    change Nat.gcd (Nat.gcd (balIntToInt zq.re / ↑gq).natAbs (balIntToInt zq.im / ↑gq).natAbs) (dq / gq) = 1
    rw [hrn, hjn]
    exact nat_gcd_reduce_one hdq_pos
  have hr_abs : rp'.natAbs * dq' = rq'.natAbs * dp' := by
    have ha := congrArg Int.natAbs hre'
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using ha
  have hj_abs : jp'.natAbs * dq' = jq'.natAbs * dp' := by
    have ha := congrArg Int.natAbs him'
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using ha
  have hd_eq : dp' = dq' := by
    calc
      dp' = 1 * dp' := (Nat.one_mul dp').symm
      _   = Nat.gcd (Nat.gcd rq'.natAbs jq'.natAbs) dq' * dp' := by rw [hgcd_q]
      _   = Nat.gcd (Nat.gcd (rq'.natAbs * dp') (jq'.natAbs * dp')) (dq' * dp') :=
              (nat_gcd_double_mul_right rq'.natAbs jq'.natAbs dq' dp').symm
      _   = Nat.gcd (Nat.gcd (rp'.natAbs * dq') (jp'.natAbs * dq')) (dp' * dq') := by
              rw [hr_abs, hj_abs, Nat.mul_comm dq' dp']
      _   = Nat.gcd (Nat.gcd rp'.natAbs jp'.natAbs) dp' * dq' :=
              nat_gcd_double_mul_right rp'.natAbs jp'.natAbs dp' dq'
      _   = 1 * dq' := by rw [hgcd_p]
      _   = dq' := Nat.one_mul dq'
  have hdp'_pos : 0 < dp' := Nat.div_pos (Nat.le_of_dvd hdp_pos hdvd_p_d) hgp_pos
  have hd_ne : (dp' : Int) ≠ 0 := by omega
  have hr_eq : rp' = rq' := by
    rw [← hd_eq] at hre'
    exact int_mul_cancel_right hd_ne hre'
  have hj_eq : jp' = jq' := by
    rw [← hd_eq] at him'
    exact int_mul_cancel_right hd_ne him'
  exact Prod.ext hr_eq (Prod.ext hj_eq hd_eq)

def gaussRatToCanon : SnGaussRat → BalInt × BalInt × Tally :=
  Quotient.lift
    (fun p =>
      let t := gaussRatCanonTuple p
      (intToBalInt t.1, intToBalInt t.2.1, natToTally (t.2.2 - 1)))
    (fun p q h => by
      have ht := gaussRatCanonTuple_respects h
      dsimp only
      rw [ht])

def canonToGaussRat (c : BalInt × BalInt × Tally) : SnGaussRat :=
  let denPos : BalInt := embedTally (.extend c.2.2)
  have hd : embedInt denPos ≠ gZero := by
    intro h
    exact tally_sep c.2.2 (embedTally_inj (embedInt_inj h))
  qMk ⟨c.1, c.2.1⟩ (embedInt denPos) hd

theorem canonToGaussRat_gaussRatToCanon (x : SnGaussRat) :
    canonToGaussRat (gaussRatToCanon x) = x := by
  induction x using Quotient.ind with | _ p =>
  dsimp only [canonToGaussRat, gaussRatToCanon, gaussRatCanonTuple]
  apply qMk_sound
  let zp := gMul p.num (gConj p.den)
  let dpPos := gNorm_toInt_pos p.den_ne
  let dp : Nat := Int.natAbs (balIntToInt (gNorm p.den))
  let g := Nat.gcd (Nat.gcd (balIntToInt zp.re).natAbs (balIntToInt zp.im).natAbs) dp
  have hdp_cast : (dp : Int) = balIntToInt (gNorm p.den) := Int.natAbs_of_nonneg (Int.le_of_lt dpPos)
  have hdp_pos : 0 < dp := by omega
  have hg_pos : 0 < g := by
    by_cases h0 : g = 0
    · have := (Nat.gcd_eq_zero_iff.mp h0).2; omega
    · exact Nat.pos_of_ne_zero h0
  have hdvd_d : g ∣ dp := Nat.gcd_dvd_right _ dp
  have hd_pos : 0 < dp / g := Nat.div_pos (Nat.le_of_dvd hdp_pos hdvd_d) hg_pos
  have hd_succ : dp / g - 1 + 1 = dp / g := Nat.sub_add_cancel hd_pos
  have hdvd_re : (g : Int) ∣ balIntToInt zp.re :=
    int_dvd_of_nat_dvd_natAbs (Nat.dvd_trans (Nat.gcd_dvd_left _ dp) (Nat.gcd_dvd_left _ _))
  have hdvd_im : (g : Int) ∣ balIntToInt zp.im :=
    int_dvd_of_nat_dvd_natAbs (Nat.dvd_trans (Nat.gcd_dvd_left _ dp) (Nat.gcd_dvd_right _ _))
  have hden_val : balIntToInt (embedTally (.extend (natToTally (dp / g - 1)))) = ((dp / g : Nat) : Int) := by
    rw [balIntToInt_embed]
    show ((tallyToNat (natToTally (dp / g - 1)) + 1 : Nat) : Int) = ((dp / g : Nat) : Int)
    rw [tallyToNat_natToTally, hd_succ]
  have hnum_eq : gMul ⟨intToBalInt (balIntToInt zp.re / ↑g), intToBalInt (balIntToInt zp.im / ↑g)⟩ p.den =
                 gMul p.num (embedInt (embedTally (.extend (natToTally (dp / g - 1))))) := by
    have hleft_mul : gMul (gMul ⟨intToBalInt (balIntToInt zp.re / ↑g), intToBalInt (balIntToInt zp.im / ↑g)⟩ p.den)
                          (gConj p.den) =
                     gMul (gMul p.num (embedInt (embedTally (.extend (natToTally (dp / g - 1))))))
                          (gConj p.den) := by
      rw [gMul_assoc _ p.den (gConj p.den), gMul_conj_eq_norm p.den]
      rw [gMul_assoc p.num _ (gConj p.den),
          gMul_comm (embedInt (embedTally (.extend (natToTally (dp / g - 1))))) (gConj p.den),
          ← gMul_assoc p.num (gConj p.den) _]
      refine snGauss_ext ?_ ?_
      · change bAdd (bMul (intToBalInt (balIntToInt zp.re / ↑g)) (gNorm p.den))
                    (bNeg (bMul (intToBalInt (balIntToInt zp.im / ↑g)) bZero)) =
               bAdd (bMul zp.re (embedTally (natToTally (dp / g - 1)).extend))
                    (bNeg (bMul zp.im bZero))
        have hre0 : bNeg (bMul (intToBalInt (balIntToInt zp.im / ↑g)) bZero) = bZero := by
          rw [bMul_zero_right]; rfl
        have hre1 : bNeg (bMul zp.im bZero) = bZero := by rw [bMul_zero_right]; rfl
        rw [hre0, hre1, bAdd_zero_right, bAdd_zero_right]
        rw [← intToBalInt_balIntToInt (bMul _ (gNorm p.den)), ← intToBalInt_balIntToInt (bMul zp.re _)]
        congr 1
        rw [balIntToInt_mul, balIntToInt_mul, balIntToInt_intToBalInt, ← hdp_cast, hden_val]
        change (balIntToInt zp.re / (g : Int)) * (dp : Int) = balIntToInt zp.re * ((dp / g : Nat) : Int)
        calc
          (balIntToInt zp.re / (g : Int)) * (dp : Int)
              = (balIntToInt zp.re / (g : Int)) * (((dp / g : Nat) : Int) * (g : Int)) := by
                  rw [← Int.natCast_mul, Nat.div_mul_cancel hdvd_d]
          _   = (balIntToInt zp.re / (g : Int) * (g : Int)) * ((dp / g : Nat) : Int) := by
                  rw [Int.mul_comm ((dp / g : Nat) : Int) (g : Int), ← Int.mul_assoc]
          _   = balIntToInt zp.re * ((dp / g : Nat) : Int) := by rw [Int.ediv_mul_cancel hdvd_re]
      · change bAdd (bMul (intToBalInt (balIntToInt zp.re / ↑g)) bZero)
                    (bMul (intToBalInt (balIntToInt zp.im / ↑g)) (gNorm p.den)) =
               bAdd (bMul zp.re bZero)
                    (bMul zp.im (embedTally (natToTally (dp / g - 1)).extend))
        rw [bMul_zero_right, bMul_zero_right, bAdd_zero_left, bAdd_zero_left]
        rw [← intToBalInt_balIntToInt (bMul _ (gNorm p.den)), ← intToBalInt_balIntToInt (bMul zp.im _)]
        congr 1
        rw [balIntToInt_mul, balIntToInt_mul, balIntToInt_intToBalInt, ← hdp_cast, hden_val]
        change (balIntToInt zp.im / (g : Int)) * (dp : Int) = balIntToInt zp.im * ((dp / g : Nat) : Int)
        calc
          (balIntToInt zp.im / (g : Int)) * (dp : Int)
              = (balIntToInt zp.im / (g : Int)) * (((dp / g : Nat) : Int) * (g : Int)) := by
                  rw [← Int.natCast_mul, Nat.div_mul_cancel hdvd_d]
          _   = (balIntToInt zp.im / (g : Int) * (g : Int)) * ((dp / g : Nat) : Int) := by
                  rw [Int.mul_comm ((dp / g : Nat) : Int) (g : Int), ← Int.mul_assoc]
          _   = balIntToInt zp.im * ((dp / g : Nat) : Int) := by rw [Int.ediv_mul_cancel hdvd_im]
    exact gMul_cancel_right (fun h => p.den_ne ((gConj_eq_zero_iff _).mp h)) hleft_mul
  exact hnum_eq

theorem gaussRatToCanon_inj {x y : SnGaussRat}
    (h : gaussRatToCanon x = gaussRatToCanon y) : x = y := by
  have hc := congrArg canonToGaussRat h
  rwa [canonToGaussRat_gaussRatToCanon, canonToGaussRat_gaussRatToCanon] at hc

inductive SignedGaussRatGlyph where
  | mark    : SignedGaussRatGlyph
  | delim   : SignedGaussRatGlyph
  | minus   : SignedGaussRatGlyph
  | imagSep : SignedGaussRatGlyph
  | fracSep : SignedGaussRatGlyph
  deriving DecidableEq, Repr

def toGaussRatGlyph : SignedUnaryGlyph → SignedGaussRatGlyph
  | .mark  => .mark
  | .delim => .delim
  | .minus => .minus

theorem map_toGaussRatGlyph_prefix_free (s₁ s₂ : SignedInt) (r₁ r₂ : List SignedGaussRatGlyph)
    (h : (encodeSignedUnaryAux s₁).map toGaussRatGlyph ++ r₁ =
         (encodeSignedUnaryAux s₂).map toGaussRatGlyph ++ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  have hpos : ∀ m n : Tally, ∀ u₁ u₂ : List SignedGaussRatGlyph,
      (encodePosUnary m).map toGaussRatGlyph ++ u₁ = (encodePosUnary n).map toGaussRatGlyph ++ u₂ →
      m = n ∧ u₁ = u₂ := by
    intro m
    induction m with
    | empty =>
      intro n u₁ u₂ hm
      cases n with
      | empty =>
        simp only [encodePosUnary, List.map_cons, List.map_nil, toGaussRatGlyph,
                   List.cons_append, List.nil_append] at hm
        exact ⟨rfl, (List.cons.inj hm).2⟩
      | extend _ =>
        simp only [encodePosUnary, List.map_cons, toGaussRatGlyph, List.cons_append] at hm; cases hm
    | extend m' ih =>
      intro n u₁ u₂ hm
      cases n with
      | empty =>
        simp only [encodePosUnary, List.map_cons, toGaussRatGlyph, List.cons_append] at hm; cases hm
      | extend n' =>
        simp only [encodePosUnary, List.map_cons, toGaussRatGlyph, List.cons_append] at hm
        have ⟨hmn, hu⟩ := ih n' u₁ u₂ (List.cons.inj hm).2
        exact ⟨congrArg Tally.extend hmn, hu⟩
  cases s₁ with
  | zero =>
    cases s₂ with
    | zero =>
      simp only [encodeSignedUnaryAux, List.map_cons, List.map_nil, toGaussRatGlyph,
                 List.cons_append, List.nil_append] at h
      exact ⟨rfl, (List.cons.inj h).2⟩
    | pos _ => simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h; cases h
    | neg _ => simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h; cases h
  | pos a =>
    cases s₂ with
    | zero => simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h; cases h
    | pos b =>
      simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h
      have ⟨hab, hr⟩ := hpos a b r₁ r₂ (List.cons.inj h).2
      exact ⟨congrArg SignedInt.pos hab, hr⟩
    | neg _ => simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h; cases h
  | neg a =>
    cases s₂ with
    | zero => simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h; cases h
    | pos _ => simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h; cases h
    | neg b =>
      simp only [encodeSignedUnaryAux, List.map_cons, toGaussRatGlyph, List.cons_append] at h
      have ⟨hab, hr⟩ := hpos a b r₁ r₂ (List.cons.inj (List.cons.inj h).2).2
      exact ⟨congrArg SignedInt.neg hab, hr⟩

def encodeSignedGaussRat (x : SnGaussRat) : List SignedGaussRatGlyph :=
  let c := gaussRatToCanon x
  (encodeSignedUnary c.1).map toGaussRatGlyph ++ [.imagSep] ++
  (encodeSignedUnary c.2.1).map toGaussRatGlyph ++ [.fracSep] ++
  (encodePosUnary c.2.2).map toGaussRatGlyph

theorem encodeSignedGaussRat_inj (x y : SnGaussRat)
    (h : encodeSignedGaussRat x = encodeSignedGaussRat y) : x = y := by
  dsimp only [encodeSignedGaussRat, encodeSignedUnary] at h
  simp only [List.append_assoc] at h
  have ⟨hreS, h1⟩ := map_toGaussRatGlyph_prefix_free _ _ _ _ h
  have ⟨himS, h2⟩ := map_toGaussRatGlyph_prefix_free _ _ _ _ (List.cons.inj h1).2
  have hden := (List.cons.inj h2).2
  have hpos_inj : ∀ m n : Tally, (encodePosUnary m).map toGaussRatGlyph = (encodePosUnary n).map toGaussRatGlyph → m = n := by
    intro m
    induction m with
    | empty => intro n hm; cases n with | empty => rfl | extend _ => simp only [encodePosUnary, List.map_cons] at hm; cases hm
    | extend m' ih =>
      intro n hm
      cases n with
      | empty => simp only [encodePosUnary, List.map_cons] at hm; cases hm
      | extend n' => simp only [encodePosUnary, List.map_cons] at hm; exact congrArg Tally.extend (ih n' (List.cons.inj hm).2)
  have hden_eq := hpos_inj _ _ hden
  have hre_eq : (gaussRatToCanon x).1 = (gaussRatToCanon y).1 := by
    rw [← signedToBalInt_balIntToSigned (gaussRatToCanon x).1,
        ← signedToBalInt_balIntToSigned (gaussRatToCanon y).1, hreS]
  have him_eq : (gaussRatToCanon x).2.1 = (gaussRatToCanon y).2.1 := by
    rw [← signedToBalInt_balIntToSigned (gaussRatToCanon x).2.1,
        ← signedToBalInt_balIntToSigned (gaussRatToCanon y).2.1, himS]
  exact gaussRatToCanon_inj (Prod.ext hre_eq (Prod.ext him_eq hden_eq))

/-- One half is absent from the Gaussian integer image; a new glyph does not follow without grammar restrictions. -/
theorem half_not_in_gaussian_integer_image :
    ¬ ∃ z : SnGauss, embedGauss z = qHalf := by
  rintro ⟨z, hz⟩
  exact snGauss_no_half ⟨z, by
    have hm := congrArg (qMul qTwo) hz
    dsimp only [qTwo] at hm
    rw [← embedGauss_mul] at hm
    have hq : qMul qTwo qHalf = qOne := snGaussRat_resolves_half
    change qMul (embedGauss (embedInt bTwo)) qHalf = qOne at hq
    rw [hq] at hm
    exact embedGauss_inj hm⟩

def encodePairGaussRat (x : SnGaussRat) : List UnaryGlyph :=
  let c := gaussRatToCanon x
  encodePairUnary c.1 ++ encodePairUnary c.2.1 ++ encodeUnary c.2.2

theorem encodePairGaussRat_inj (x y : SnGaussRat)
    (h : encodePairGaussRat x = encodePairGaussRat y) : x = y := by
  dsimp only [encodePairGaussRat, encodePairUnary] at h
  simp only [List.append_assoc] at h
  have ⟨hreS, h1⟩ := encodePairUnaryAux_prefix_free _ _ _ _ h
  have ⟨himS, h2⟩ := encodePairUnaryAux_prefix_free _ _ _ _ h1
  have h2app : encodeUnary (gaussRatToCanon x).2.2 ++ [] =
               encodeUnary (gaussRatToCanon y).2.2 ++ [] := by simpa using h2
  have ⟨hden_eq, _⟩ := encodeUnary_prefix_free _ _ [] [] h2app
  have hre_eq : (gaussRatToCanon x).1 = (gaussRatToCanon y).1 := by
    rw [← signedToBalInt_balIntToSigned (gaussRatToCanon x).1,
        ← signedToBalInt_balIntToSigned (gaussRatToCanon y).1, hreS]
  have him_eq : (gaussRatToCanon x).2.1 = (gaussRatToCanon y).2.1 := by
    rw [← signedToBalInt_balIntToSigned (gaussRatToCanon x).2.1,
        ← signedToBalInt_balIntToSigned (gaussRatToCanon y).2.1, himS]
  exact gaussRatToCanon_inj (Prod.ext hre_eq (Prod.ext him_eq hden_eq))

/-! ## 5.5 Explicit Pre-Continuum Boundary (`Q[i]` vs. Algebraic Closure & Cauchy `C`) -/

private theorem nat_odd_sq_ne_two_mul (u v : Nat) :
    (2 * u + 1) * (2 * u + 1) ≠ 2 * v := by
  intro h
  have hexp : (2 * u + 1) * (2 * u + 1) = 2 * (u * (2 * u) + u + u) + 1 := by
    calc
      (2 * u + 1) * (2 * u + 1)
          = (2 * u + 1) * (2 * u) + (2 * u + 1) * 1 := Nat.mul_add _ _ 1
      _   = 2 * u * (2 * u) + 1 * (2 * u) + (2 * u + 1) := by rw [Nat.add_mul, Nat.mul_one]
      _   = 2 * (u * (2 * u)) + 2 * u + (2 * u + 1) := by rw [Nat.mul_assoc 2 u (2 * u), Nat.one_mul]
      _   = 2 * (u * (2 * u) + u + u) + 1 := by rw [Nat.mul_add, Nat.mul_add]; omega
  rw [hexp] at h
  omega

/-- Constructive strong-induction proof that `m^2 ≠ 2 * n^2` for `n > 0` in `Nat` (zero `Classical.choice`). -/
theorem nat_no_sqrt_two : ∀ n m : Nat, 0 < n → m * m ≠ 2 * (n * n) := by
  intro n
  refine Nat.strongRecOn n (fun k ih m hk hsq => ?_)
  have hm_even : m % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · exact he
    · exfalso
      have h1 : m = 2 * (m / 2) + 1 := by omega
      rw [h1] at hsq
      exact nat_odd_sq_ne_two_mul (m / 2) (k * k) hsq
  let m' := m / 2
  have hm_eq : m = 2 * m' := by omega
  rw [hm_eq] at hsq
  have hk_sq : k * k = 2 * (m' * m') := by
    have h2 : 2 * (k * k) = 2 * (2 * (m' * m')) := by
      have hexp : (2 * m') * (2 * m') = 2 * (2 * (m' * m')) := by
        rw [Nat.mul_assoc 2 m' (2 * m'), ← Nat.mul_assoc m' 2 m',
            Nat.mul_comm m' 2, Nat.mul_assoc 2 m' m']
      rw [← hexp]; exact hsq.symm
    exact Nat.mul_left_cancel (by decide : 0 < 2) h2
  have hk_even : k % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one k with he | ho
    · exact he
    · exfalso
      have h1 : k = 2 * (k / 2) + 1 := by omega
      rw [h1] at hk_sq
      exact nat_odd_sq_ne_two_mul (k / 2) (m' * m') hk_sq
  let k' := k / 2
  have hk_eq : k = 2 * k' := by omega
  have hk'_lt : k' < k := by omega
  have hk'_pos : 0 < k' := by omega
  have hsq' : m' * m' = 2 * (k' * k') := by
    have h2 : 2 * (m' * m') = 2 * (2 * (k' * k')) := by
      have hexp : (2 * k') * (2 * k') = 2 * (2 * (k' * k')) := by
        rw [Nat.mul_assoc 2 k' (2 * k'), ← Nat.mul_assoc k' 2 k',
            Nat.mul_comm k' 2, Nat.mul_assoc 2 k' k']
      rw [← hk_sq, hk_eq, hexp]
    exact Nat.mul_left_cancel (by decide : 0 < 2) h2
  exact ih k' hk'_lt m' hk'_pos hsq'

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
      have heq : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := by
        change -((n + 1 : Nat) : Int) * -((n + 1 : Nat) : Int) = (((n + 1) * (n + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, ← Int.natCast_mul]
      rw [heq]; exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem int_mul_self_eq_natAbs (a : Int) :
    a * a = ((a.natAbs * a.natAbs : Nat) : Int) := by
  have h := congrArg (fun k : Nat => (k : Int)) (Int.natAbs_mul a a)
  rw [Int.natCast_mul] at h
  exact (Int.natAbs_of_nonneg (int_sq_nonneg a)).symm.trans h

/-- **Explicit boundary separating `Q[i]` from algebraic closure and Cauchy `C`:**
`z^2 = 2` has NO solution in `SnGaussRat`. -/
theorem snGaussRat_no_sqrt_two : ¬ ∃ z : SnGaussRat, qMul z z = qTwo := by
  rintro ⟨z, hz⟩
  obtain ⟨num, d, hd, hd0, rfl⟩ := qRat_real_den_rep z
  have hmul : gMul num num = gMul (embedInt bTwo) (embedInt (bMul d d)) := by
    have hq : qMk (gMul num num) (gMul (embedInt d) (embedInt d)) (gMul_ne_zero hd hd) =
              qTwo := hz
    have he := Quotient.exact hq
    change gMul (gMul num num) gOne = gMul (embedInt bTwo) (gMul (embedInt d) (embedInt d)) at he
    rw [gMul_one_right, ← embedInt_mul d d] at he
    exact he
  have him : bAdd (bMul num.re num.im) (bMul num.im num.re) = bZero := by
    have hi := congrArg SnGauss.im hmul
    change bAdd (bMul num.re num.im) (bMul num.im num.re) =
           bAdd (bMul bTwo bZero) (bMul bZero (bMul d d)) at hi
    rwa [bMul_zero_right, bMul_zero_left, bAdd_zero_right] at hi
  have h2ab : balIntToInt num.re * balIntToInt num.im = 0 := by
    have hi := congrArg balIntToInt him
    rw [balIntToInt_add, balIntToInt_mul, balIntToInt_mul] at hi
    have hz0 : balIntToInt bZero = 0 := rfl
    rw [hz0, Int.mul_comm (balIntToInt num.im) (balIntToInt num.re)] at hi
    omega
  have hre : balIntToInt num.re * balIntToInt num.re - balIntToInt num.im * balIntToInt num.im =
             2 * (balIntToInt d * balIntToInt d) := by
    have hr := congrArg (fun u => balIntToInt u.re) hmul
    change balIntToInt (bSub (bMul num.re num.re) (bMul num.im num.im)) =
           balIntToInt (bSub (bMul bTwo (bMul d d)) (bMul bZero bZero)) at hr
    dsimp only [bSub] at hr
    have hzz : bNeg (bMul bZero bZero) = bZero := by rw [bMul_zero_left]; rfl
    rw [hzz, bAdd_zero_right, balIntToInt_add, balIntToInt_neg,
        balIntToInt_mul, balIntToInt_mul, balIntToInt_mul, balIntToInt_mul] at hr
    have htwo : balIntToInt bTwo = 2 := rfl
    rw [htwo] at hr
    omega
  have hd_nat_pos : 0 < (balIntToInt d).natAbs := by
    by_cases hdz : (balIntToInt d).natAbs = 0
    · have hdz_i : balIntToInt d = 0 := Int.natAbs_eq_zero.mp hdz
      exact absurd (by rw [← intToBalInt_balIntToInt d, hdz_i]; rfl) hd0
    · exact Nat.pos_of_ne_zero hdz
  have hd_sq_nat := int_mul_self_eq_natAbs (balIntToInt d)
  rcases Int.mul_eq_zero.mp h2ab with ha0 | hb0
  · rw [ha0] at hre
    have hb_nn := int_sq_nonneg (balIntToInt num.im)
    have hd_pos_sq : 0 < balIntToInt d * balIntToInt d := by
      rw [hd_sq_nat]
      have hp := Nat.mul_pos hd_nat_pos hd_nat_pos
      omega
    omega
  · rw [hb0] at hre
    have ha_sq_nat := int_mul_self_eq_natAbs (balIntToInt num.re)
    rw [ha_sq_nat, hd_sq_nat] at hre
    have hnat : (balIntToInt num.re).natAbs * (balIntToInt num.re).natAbs =
                2 * ((balIntToInt d).natAbs * (balIntToInt d).natAbs) := by
      omega
    exact nat_no_sqrt_two (balIntToInt d).natAbs (balIntToInt num.re).natAbs hd_nat_pos hnat

private theorem qMul_swap_mid (a b c d : SnGaussRat) :
    qMul (qMul a b) (qMul c d) = qMul (qMul a c) (qMul b d) := by
  rw [qMul_assoc, ← qMul_assoc b c d, qMul_comm b c, qMul_assoc c b d, ← qMul_assoc]

def heronStep (x : SnGaussRat) : SnGaussRat :=
  qMul qHalf (qAdd x (qDiv qTwo x))

/-- Exact algebraic residual identity for one Heron step
`x ↦ (1/2)(x + 2/x)` inside the constructed `Q[i]`, for nonzero `x`.
This identity alone shows neither per-step contraction nor convergence of an
iteration. Such claims require a specified initial value, norm/order, and
separate estimates. The absence of a square root of two is established above. -/
theorem heron_step_residual (x : SnGaussRat) (hx : x ≠ qZero) :
    qSub (qMul (heronStep x) (heronStep x)) qTwo =
    qDiv (qMul (qSub (qMul x x) qTwo) (qSub (qMul x x) qTwo))
         (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x)) := by
  dsimp only [heronStep, qDiv, qSub]
  have hx2ne : qMul x x ≠ qZero := fun h => by
    cases snGaussRat_no_zero_divisors x x h with
    | inl h0 => exact hx h0
    | inr h0 => exact hx h0
  have h4ne : embedGauss (embedInt (bAdd bTwo bTwo)) ≠ qZero := by
    intro h
    have h4 : balIntToInt (bAdd bTwo bTwo) = balIntToInt bZero :=
      congrArg (fun u => balIntToInt u.re) (embedGauss_inj h)
    have h4v : balIntToInt (bAdd bTwo bTwo) = 4 := rfl
    have h0v : balIntToInt bZero = 0 := rfl
    rw [h4v, h0v] at h4
    omega
  have hden_ne : qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x) ≠ qZero := by
    intro h
    cases snGaussRat_no_zero_divisors _ _ h with
    | inl h0 => exact h4ne h0
    | inr h0 => exact hx2ne h0
  have h2half : qMul qTwo qHalf = qOne := snGaussRat_resolves_half
  have h4_eq : embedGauss (embedInt (bAdd bTwo bTwo)) = qMul qTwo qTwo := by
    dsimp only [qTwo]
    rw [← embedGauss_mul, ← embedInt_mul]
    exact congrArg embedGauss (congrArg embedInt (bMk_sound rfl))
  have h4half : qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul qHalf qHalf) = qOne := by
    rw [h4_eq, qMul_swap_mid qTwo qTwo qHalf qHalf, h2half, qMul_one_right]
  have hqNeg_mul_left : ∀ a b : SnGaussRat, qMul (qNeg a) b = qNeg (qMul a b) := by
    intro a b
    have hz : qAdd (qMul a b) (qMul (qNeg a) b) = qZero := by
      rw [← qMul_distrib_right, qAdd_neg_right, qMul_zero_left]
    have hs := congrArg (fun u => qAdd (qNeg (qMul a b)) u) hz
    rw [← qAdd_assoc, qAdd_neg_left, qAdd_zero_left, qAdd_zero_right] at hs
    exact hs
  have hqNeg_mul_right : ∀ a b : SnGaussRat, qMul a (qNeg b) = qNeg (qMul a b) := fun a b => by
    rw [qMul_comm, hqNeg_mul_left, qMul_comm]
  have hclear :
      qMul (qAdd (qMul (qMul qHalf (qAdd x (qMul qTwo (qInv x))))
                       (qMul qHalf (qAdd x (qMul qTwo (qInv x))))) (qNeg qTwo))
           (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x)) =
      qMul (qAdd (qMul x x) (qNeg qTwo)) (qAdd (qMul x x) (qNeg qTwo)) := by
    let D : SnGaussRat := embedGauss (embedInt (bAdd bTwo bTwo))
    let S : SnGaussRat := qAdd x (qMul qTwo (qInv x))
    have hS : qMul S x = qAdd (qMul x x) qTwo := by
      dsimp only [S]
      rw [qMul_distrib_right, qMul_assoc, qMul_inv_left x hx, qMul_one_right]
    have hLHS :
        qMul (qMul (qMul qHalf S) (qMul qHalf S)) (qMul D (qMul x x)) =
        qMul (qAdd (qMul x x) qTwo) (qAdd (qMul x x) qTwo) := by
      calc
        qMul (qMul (qMul qHalf S) (qMul qHalf S)) (qMul D (qMul x x))
            = qMul (qMul (qMul qHalf qHalf) (qMul S S)) (qMul D (qMul x x)) := by
                rw [qMul_swap_mid qHalf S qHalf S]
        _   = qMul (qMul (qMul qHalf qHalf) D) (qMul (qMul S S) (qMul x x)) :=
                qMul_swap_mid _ _ _ _
        _   = qMul (qMul D (qMul qHalf qHalf)) (qMul (qMul S x) (qMul S x)) := by
                rw [qMul_comm (qMul qHalf qHalf) D, qMul_swap_mid S S x x]
        _   = qMul (qAdd (qMul x x) qTwo) (qAdd (qMul x x) qTwo) := by
                rw [h4half, qMul_one_left, hS]
    have hsub_sq : ∀ A B : SnGaussRat,
        qAdd (qMul (qAdd A B) (qAdd A B)) (qNeg (qMul D (qMul A B))) =
        qMul (qAdd A (qNeg B)) (qAdd A (qNeg B)) := by
      intro A B
      have h2_11 : qTwo = qAdd qOne qOne := by
        dsimp only [qTwo, qOne]
        rw [← embedGauss_add]
        exact congrArg embedGauss (snGauss_ext (bMk_sound rfl) (bAdd_zero_right bZero).symm)
      have hAB_2AB : qAdd (qMul A B) (qMul A B) = qMul qTwo (qMul A B) := by
        rw [h2_11, qMul_distrib_right, qMul_one_left]
      have hD_22 : qMul D (qMul A B) = qAdd (qMul qTwo (qMul A B)) (qMul qTwo (qMul A B)) := by
        have hDsum : D = qAdd qTwo qTwo := by
          change embedGauss (embedInt (bAdd bTwo bTwo)) =
                 qAdd (embedGauss (embedInt bTwo)) (embedGauss (embedInt bTwo))
          rw [embedInt_add, embedGauss_add]
        rw [hDsum, qMul_distrib_right]
      have hAB_add : qMul (qAdd A B) (qAdd A B) =
                     qAdd (qAdd (qMul A A) (qMul B B)) (qMul qTwo (qMul A B)) := by
        rw [qMul_distrib_left, qMul_distrib_right, qMul_distrib_right, qMul_comm B A]
        calc
          qAdd (qAdd (qMul A A) (qMul A B)) (qAdd (qMul A B) (qMul B B))
              = qAdd (qMul A A) (qAdd (qMul A B) (qAdd (qMul A B) (qMul B B))) := qAdd_assoc _ _ _
          _   = qAdd (qMul A A) (qAdd (qMul B B) (qAdd (qMul A B) (qMul A B))) := by
                  rw [← qAdd_assoc (qMul A B) (qMul A B) (qMul B B),
                      qAdd_comm (qAdd (qMul A B) (qMul A B)) (qMul B B)]
          _   = qAdd (qAdd (qMul A A) (qMul B B)) (qAdd (qMul A B) (qMul A B)) := (qAdd_assoc _ _ _).symm
          _   = qAdd (qAdd (qMul A A) (qMul B B)) (qMul qTwo (qMul A B)) := by rw [hAB_2AB]
      have hneg_add : ∀ u v : SnGaussRat, qNeg (qAdd u v) = qAdd (qNeg u) (qNeg v) := by
        intro u v
        have hz : qAdd (qAdd u v) (qAdd (qNeg u) (qNeg v)) = qZero := by
          rw [qAdd_assoc, ← qAdd_assoc v (qNeg u) (qNeg v), qAdd_comm v (qNeg u),
              qAdd_assoc (qNeg u) v (qNeg v), qAdd_neg_right, qAdd_zero_right, qAdd_neg_right]
        have hs := congrArg (fun w => qAdd (qNeg (qAdd u v)) w) hz
        rw [← qAdd_assoc, qAdd_neg_left, qAdd_zero_left, qAdd_zero_right] at hs
        exact hs.symm
      have hneg_neg : ∀ u : SnGaussRat, qNeg (qNeg u) = u := by
        intro u
        have hz : qAdd (qNeg u) u = qZero := qAdd_neg_left u
        have hs := congrArg (fun w => qAdd (qNeg (qNeg u)) w) hz
        rw [← qAdd_assoc, qAdd_neg_left, qAdd_zero_left, qAdd_zero_right] at hs
        exact hs.symm
      have hAB_sub : qMul (qAdd A (qNeg B)) (qAdd A (qNeg B)) =
                     qAdd (qAdd (qMul A A) (qMul B B)) (qNeg (qMul qTwo (qMul A B))) := by
        rw [qMul_distrib_left, qMul_distrib_right, qMul_distrib_right,
            hqNeg_mul_right A B, hqNeg_mul_left B A, hqNeg_mul_left B (qNeg B),
            hqNeg_mul_right B B, hneg_neg, qMul_comm B A]
        calc
          qAdd (qAdd (qMul A A) (qNeg (qMul A B))) (qAdd (qNeg (qMul A B)) (qMul B B))
              = qAdd (qMul A A) (qAdd (qNeg (qMul A B)) (qAdd (qNeg (qMul A B)) (qMul B B))) := qAdd_assoc _ _ _
          _   = qAdd (qMul A A) (qAdd (qMul B B) (qAdd (qNeg (qMul A B)) (qNeg (qMul A B)))) := by
                  rw [← qAdd_assoc (qNeg (qMul A B)) (qNeg (qMul A B)) (qMul B B),
                      qAdd_comm (qAdd (qNeg (qMul A B)) (qNeg (qMul A B))) (qMul B B)]
          _   = qAdd (qAdd (qMul A A) (qMul B B)) (qAdd (qNeg (qMul A B)) (qNeg (qMul A B))) :=
                  (qAdd_assoc _ _ _).symm
          _   = qAdd (qAdd (qMul A A) (qMul B B)) (qNeg (qMul qTwo (qMul A B))) := by
                  rw [← hneg_add (qMul A B) (qMul A B), hAB_2AB]
      rw [hAB_add, hD_22, hneg_add, qAdd_assoc, qAdd_assoc,
          ← qAdd_assoc (qMul qTwo (qMul A B)) (qNeg (qMul qTwo (qMul A B))) _,
          qAdd_neg_right, qAdd_zero_left, ← qAdd_assoc, hAB_sub]
    have hmid : qMul qTwo (qMul D (qMul x x)) = qMul D (qMul (qMul x x) qTwo) := by
      rw [qMul_comm qTwo (qMul D (qMul x x)), qMul_assoc D (qMul x x) qTwo]
    rw [qMul_distrib_right, hqNeg_mul_left, hLHS, hmid]
    exact hsub_sq (qMul x x) qTwo
  have hinv_den : qMul (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x))
                       (qInv (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x))) = qOne :=
    qMul_inv_right _ hden_ne
  calc
    qAdd (qMul (qMul qHalf (qAdd x (qMul qTwo (qInv x)))) (qMul qHalf (qAdd x (qMul qTwo (qInv x))))) (qNeg qTwo)
        = qMul (qAdd (qMul (qMul qHalf (qAdd x (qMul qTwo (qInv x)))) (qMul qHalf (qAdd x (qMul qTwo (qInv x))))) (qNeg qTwo)) qOne :=
            (qMul_one_right _).symm
    _   = qMul (qAdd (qMul (qMul qHalf (qAdd x (qMul qTwo (qInv x)))) (qMul qHalf (qAdd x (qMul qTwo (qInv x))))) (qNeg qTwo))
               (qMul (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x))
                     (qInv (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x)))) := by
            rw [hinv_den]
    _   = qMul (qMul (qAdd (qMul x x) (qNeg qTwo)) (qAdd (qMul x x) (qNeg qTwo)))
               (qInv (qMul (embedGauss (embedInt (bAdd bTwo bTwo))) (qMul x x))) := by
            rw [← qMul_assoc, hclear]

end SnGaussRat

end ModGaussianRationals

section ModTowerPolicies

/-!
# ANA-001 S(n): conditional naming schedules and controls

Adapted from the supplied SnArithmetic.lean; source provenance is in provenance.json.
The host is Lean 4.33.0 with Init. See ANA-001_Sn.md for assumptions and scope.
-/


namespace SnTowerData

open FirstAdmission

/-! ## 5.1 Hardened `LawfulLift`, Capacity, & Anti-Cheat Contracts -/

theorem lawfulLift_sectionLaw {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (e : S.Expr) : l.retract (l.embed e) = some e :=
  (l.retract_iff (l.embed e) e).mpr rfl

theorem lawfulLift_embed_inj {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') : Function.Injective l.embed := by
  intro e₁ e₂ hEq
  have h1 : l.retract (l.embed e₁) = some e₁ := lawfulLift_sectionLaw l e₁
  have h2 : l.retract (l.embed e₂) = some e₂ := lawfulLift_sectionLaw l e₂
  rw [hEq] at h1
  rw [h1] at h2
  injection h2

theorem lawfulLift_retract_off_image_none {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (e' : S'.Expr) (hOut : ∀ e, l.embed e ≠ e') :
    l.retract e' = none := by
  cases h : l.retract e' with
  | none => rfl
  | some e => exact absurd ((l.retract_iff e' e).mp h) (hOut e)

theorem lawfulLift_preservesPrior {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (x y : X) (hSep : S.rep x ≠ S.rep y) :
    S'.rep x ≠ S'.rep y := by
  intro hEq
  apply hSep
  rw [← l.forget_rep x, ← l.forget_rep y, hEq]

theorem capacity_lower_bound_of_resolves {m : Nat} {cap : Nat → Nat}
    {S' : Stage.{0, v} (Fin m)} (hCap : HasCapacity cap S')
    (hRes : ∀ x y : Fin m, S'.rep x = S'.rep y → x = y) :
    m ≤ cap S'.glyphCount := by
  if hLe : m ≤ cap S'.glyphCount then
    exact hLe
  else
    rcases hCap with ⟨code, hInj⟩
    let c := cap S'.glyphCount
    have hcLt : c < m := Nat.lt_of_not_le hLe
    let f : Fin (c + 1) → Fin c := fun i =>
      code (S'.rep ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcLt⟩)
    rcases fin_pigeonhole f with ⟨i, j, hNe, hEq⟩
    have hRep : S'.rep ⟨i.val, Nat.lt_of_lt_of_le i.isLt hcLt⟩ = S'.rep ⟨j.val, Nat.lt_of_lt_of_le j.isLt hcLt⟩ :=
      hInj hEq
    have hFin : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hcLt⟩ : Fin m) = ⟨j.val, Nat.lt_of_lt_of_le j.isLt hcLt⟩ :=
      hRes _ _ hRep
    have hVal : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hcLt⟩ : Fin m).val =
                (⟨j.val, Nat.lt_of_lt_of_le j.isLt hcLt⟩ : Fin m).val := congrArg Fin.val hFin
    exact absurd (Fin.ext hVal : i = j) hNe

private theorem subsingleton_of_eq_unit {U : Type} (hU : U = Unit) : ∀ a b : U, a = b := by
  subst hU; intro a b; cases a; cases b; rfl

private theorem cast_true_ne_false {B : Type} (hB : B = Bool) :
    cast hB.symm true ≠ cast hB.symm false := by
  subst hB; exact Bool.noConfusion

theorem no_zeroCost_lift_unit_to_bool {X : Type} (S S' : Stage.{0, 0} X)
    (hS : S.Expr = Unit) (hS' : S'.Expr = Bool) :
    ¬ ∃ l : LawfulLift S S', l.addedGlyphs = 0 := by
  rintro ⟨l, hZero⟩
  have hSurj := l.zeroCost_surj hZero
  rcases hSurj (cast hS'.symm true) with ⟨e₁, he₁⟩
  rcases hSurj (cast hS'.symm false) with ⟨e₂, he₂⟩
  have hEqExpr : e₁ = e₂ := subsingleton_of_eq_unit hS e₁ e₂
  rw [hEqExpr, he₂] at he₁
  exact cast_true_ne_false hS' he₁.symm

theorem oracle_sum_cheat_blocked_by_zeroCost_surj {E : Type u} {Y : Type w}
    (e₀ : E) (y₀ : Y) :
    ¬ Function.Surjective (Sum.inl : E → E ⊕ (E × Y)) := by
  intro hSurj
  rcases hSurj (Sum.inr (e₀, y₀)) with ⟨e, hEq⟩
  cases hEq

theorem rule1_elimination_nonvacuous :
    let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
    let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
    ∃ l : LawfulLift S S', l.addedGlyphs = 0 ∧ (∀ x y : Bool, S'.rep x = S'.rep y → x = y) := by
  let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
  let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
  refine ⟨{
    addedGlyphs := 0
    countLaw := rfl
    glyphEmbed := id
    glyphEmbed_inj := fun _ _ h => h
    embed := id
    retract := some
    retract_iff := fun e' e => ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := fun _ => false
    forget_rep := fun _ => rfl
  }, rfl, fun _ _ h => h⟩

theorem repCompat_blocks_obstruction_resolution {X : Type u} {Y : Type w}
    {S S' : Stage.{u, v} X} {need : X → Y}
    (l : LawfulLift S S')
    (hCompat : ∀ x, S'.rep x = l.embed (S.rep x))
    (obs : Obstruction (ReportTask.mk S.rep need)) :
    ¬ Resolves need S' := by
  intro hRes
  apply obs.diffNeed
  apply hRes obs.x obs.y
  rw [hCompat obs.x, hCompat obs.y]
  exact congrArg l.embed obs.sameRep

theorem eliminate_not_minimalLift {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    (S₁ : Stage.{u, v} X) (l₁ : LawfulLift S S₁)
    (hz : l₁.addedGlyphs = 0) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (k : Nat) (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) : False := by
  have hkLe : k ≤ l₁.addedGlyphs := min S₁ l₁ ha₁ hr₁
  rw [hz] at hkLe
  exact absurd (Nat.lt_of_lt_of_le hk hkLe) (Nat.lt_irrefl 0)

theorem minimalLift_rules_out_zero_cost {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    {k : Nat} (hk : 0 < k)
    (min : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k ≤ l₀.addedGlyphs) :
    ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → l₀.addedGlyphs ≠ 0 := by
  intro S₀ l₀ ha hr hZero
  have hkLe : k ≤ l₀.addedGlyphs := min S₀ l₀ ha hr
  rw [hZero] at hkLe
  exact absurd (Nat.lt_of_lt_of_le hk hkLe) (Nat.lt_irrefl 0)

theorem minimalLift_cost_unique {X : Type u} {Y : Type w}
    {S : Stage.{u, v} X} {need : X → Y} {C : ExtensionClass X Y S need}
    {k₁ k₂ : Nat}
    {S₁ S₂ : Stage.{u, v} X} {l₁ : LawfulLift S S₁} {l₂ : LawfulLift S S₂}
    (hc₁ : l₁.addedGlyphs = k₁) (ha₁ : C.Admissible S₁ l₁) (hr₁ : Resolves need S₁)
    (min₁ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₁ ≤ l₀.addedGlyphs)
    (hc₂ : l₂.addedGlyphs = k₂) (ha₂ : C.Admissible S₂ l₂) (hr₂ : Resolves need S₂)
    (min₂ : ∀ (S₀ : Stage.{u, v} X) (l₀ : LawfulLift S S₀),
      C.Admissible S₀ l₀ → Resolves need S₀ → k₂ ≤ l₀.addedGlyphs) :
    k₁ = k₂ := by
  have h12 : k₁ ≤ k₂ := hc₂ ▸ min₁ S₂ l₂ ha₂ hr₂
  have h21 : k₂ ≤ k₁ := hc₁ ▸ min₂ S₁ l₁ ha₁ hr₁
  exact Nat.le_antisymm h12 h21

/-- O023 witness: uncertified `LawfulLift` at `addedGlyphs = 1` jumping `Unit → Fin 4` violates `HasCapacity id`. -/
theorem uncertified_unit_to_fin4_lawfulLift :
    let S : Stage.{0, 0} (Fin 4) := { glyphCount := 1, Expr := Unit, rep := fun _ => () }
    let S' : Stage.{0, 0} (Fin 4) := { glyphCount := 2, Expr := Fin 4, rep := id }
    ∃ l : LawfulLift S S', l.addedGlyphs = 1 ∧ Resolves id S' ∧ ¬ HasCapacity id S' := by
  let S : Stage.{0, 0} (Fin 4) := { glyphCount := 1, Expr := Unit, rep := fun _ => () }
  let S' : Stage.{0, 0} (Fin 4) := { glyphCount := 2, Expr := Fin 4, rep := id }
  refine ⟨{
    addedGlyphs := 1
    countLaw := rfl
    glyphEmbed := Fin.castSucc
    glyphEmbed_inj := fun x y h => Fin.ext (by have hv : (Fin.castSucc x).val = (Fin.castSucc y).val := congrArg Fin.val h; exact hv)
    embed := fun _ => ⟨0, by decide⟩
    retract := fun e' => if e'.val = 0 then some () else none
    retract_iff := fun e' e => by
      cases e
      rcases e' with ⟨k, hk⟩
      cases k with
      | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | succ k' =>
        constructor
        · intro h; simp at h
        · intro h; have hv := congrArg Fin.val h; exact absurd hv (Nat.zero_ne_add_one k')
    zeroCost_surj := fun h => absurd h (by decide)
    forget := fun _ => ()
    forget_rep := fun _ => rfl
  }, rfl, fun _ _ h => h, ?_⟩
  intro hCap
  have hLe := capacity_lower_bound_of_resolves hCap (fun _ _ h => h)
  exact absurd hLe (by decide)

structure CertifiedStage (cap : Nat → Nat) (X : Type u) : Type (max u (v + 1)) where
  stage    : Stage.{u, v} X
  code     : stage.Expr → Fin (cap stage.glyphCount)
  code_inj : Function.Injective code

theorem certifiedStage_hasCapacity {cap : Nat → Nat} {X : Type u}
    (cs : CertifiedStage.{u, v} cap X) : HasCapacity cap cs.stage :=
  ⟨cs.code, cs.code_inj⟩

theorem certified_unit_to_fin4_rejected_under_id_cap
    (cs : CertifiedStage.{0, 0} id (Fin 4)) (hg : cs.stage.glyphCount = 2) :
    ¬ Resolves (id : Fin 4 → Fin 4) cs.stage := by
  intro hRes
  have hLe := capacity_lower_bound_of_resolves (certifiedStage_hasCapacity cs) hRes
  change 4 ≤ cs.stage.glyphCount at hLe
  rw [hg] at hLe
  exact absurd hLe (by decide)

theorem certified_fin4_resolves_at_cap4 :
    ∃ cs : CertifiedStage.{0, 0} id (Fin 4),
      cs.stage.glyphCount = 4 ∧ Resolves (id : Fin 4 → Fin 4) cs.stage :=
  ⟨{ stage := { glyphCount := 4, Expr := Fin 4, rep := id }
     code := id
     code_inj := fun _ _ h => h }, rfl, fun _ _ h => h⟩

/-- O055 witness: `retract` and `forget` may disagree on `embed false` inside an unconstrained `LawfulLift`. -/
theorem retract_forget_divergence_witness :
    let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
    let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := Bool.not }
    ∃ l : LawfulLift S S',
      l.addedGlyphs = 0 ∧
      l.retract (l.embed false) = some false ∧
      l.forget (l.embed false) = true := by
  let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
  let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := Bool.not }
  refine ⟨{
    addedGlyphs := 0
    countLaw := rfl
    glyphEmbed := id
    glyphEmbed_inj := fun _ _ h => h
    embed := id
    retract := some
    retract_iff := fun e' e => ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := Bool.not
    forget_rep := fun b => by cases b <;> rfl
  }, rfl, rfl, rfl⟩

def ForgetEmbedCompat {X : Type u} {S S' : Stage.{u, v} X} (l : LawfulLift S S') : Prop :=
  ∀ e : S.Expr, l.forget (l.embed e) = e

theorem forget_embed_and_zeroCost_forces_repCompat {X : Type u} {S S' : Stage.{u, v} X}
    (l : LawfulLift S S') (hZero : l.addedGlyphs = 0) (hCompat : ForgetEmbedCompat l) :
    ∀ x : X, S'.rep x = l.embed (S.rep x) := by
  intro x
  rcases l.zeroCost_surj hZero (S'.rep x) with ⟨e, he⟩
  have hf : l.forget (l.embed e) = l.forget (S'.rep x) := congrArg l.forget he
  rw [hCompat e, l.forget_rep x] at hf
  rw [← hf, he]

theorem forget_embed_and_zeroCost_blocks_obstruction_resolution {X : Type u} {Y : Type w}
    {S S' : Stage.{u, v} X} {need : X → Y}
    (l : LawfulLift S S') (hZero : l.addedGlyphs = 0) (hCompat : ForgetEmbedCompat l)
    (obs : Obstruction (ReportTask.mk S.rep need)) :
    ¬ Resolves need S' :=
  repCompat_blocks_obstruction_resolution l
    (forget_embed_and_zeroCost_forces_repCompat l hZero hCompat) obs

theorem image_restricted_forget_embed_allows_rule1_split :
    let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
    let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
    ∃ l : LawfulLift S S',
      l.addedGlyphs = 0 ∧
      (∀ x : Bool, l.forget (l.embed (S.rep x)) = S.rep x) ∧
      Resolves id S' := by
  let S : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
  let S' : Stage.{0, 0} Bool := { glyphCount := 2, Expr := Bool, rep := id }
  refine ⟨{
    addedGlyphs := 0
    countLaw := rfl
    glyphEmbed := id
    glyphEmbed_inj := fun _ _ h => h
    embed := id
    retract := some
    retract_iff := fun e' e => ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := fun _ => false
    forget_rep := fun _ => rfl
  }, rfl, fun _ => rfl, fun _ _ h => h⟩

/-- O030 counterexample: `Resolves` holds vacuously on `Empty → Unit` while no total decoder exists. -/
theorem resolves_not_implies_eliminable_empty :
    let S : Stage.{0, 0} Empty := { glyphCount := 0, Expr := Unit, rep := Empty.elim }
    Resolves (Empty.elim : Empty → Empty) S ∧
      ¬ Eliminable (ReportTask.mk S.rep (Empty.elim : Empty → Empty)) := by
  refine ⟨fun x => Empty.elim x, ?_⟩
  rintro ⟨decode, _⟩
  exact Empty.elim (decode ())

/-- A report bundled with its original source witness. This retains more than the report alone. -/
abbrev SigmaRepImage {X : Type u} {P : Type v} (rep : X → P) :=
  Sigma fun p : P => { x : X // rep x = p }

/-- Trivial witness-carrying decoder; no fiber constancy is needed because the input contains `x`.
For genuine quotient descent, see `ReportBoundary.lean`. -/
theorem witness_carrying_image_has_decoder {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) :
    ∃ decode : SigmaRepImage rep → Y,
      ∀ x : X, decode ⟨rep x, ⟨x, rfl⟩⟩ = need x :=
  ⟨fun img => need img.2.val, fun _ => rfl⟩

theorem len_replicate {α : Type} (n : Nat) (a : α) : (List.replicate n a).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate, ih]

/-- Review 03 (`03_review_glyph_growth.md`) control: unary words `[], [()], [(), ()]`
over a single glyph type `Unit` injectively distinguish 3 demands when word length is read. -/
theorem zero_fresh_glyph_unary_word_control :
    let rep : Fin 3 → List Unit := fun i => List.replicate i.val ()
    ∀ i j : Fin 3, rep i = rep j → i = j := by
  intro rep i j h
  have hLen := congrArg List.length h
  dsimp only [rep] at hLen
  rw [len_replicate, len_replicate] at hLen
  exact Fin.ext hLen

/-- Review 04 (`04_review_read_and_update.md`) control: agreeing on the embedded image `false`
does not determine transition behavior on an off-image state `true`. -/
theorem off_image_withdrawal_underdetermined :
    let u : Unit → Bool := fun _ => false
    let t1 : Bool → Bool := id
    let t2 : Bool → Bool := fun _ => false
    (∀ a : Unit, t1 (u a) = t2 (u a)) ∧ t1 true ≠ t2 true :=
  ⟨fun () => rfl, Bool.noConfusion⟩

/-! ## 5.2 Subset-Naming Schedule Model (`GLM v2`, Scoped per Ballot `D1/D4/D5/D11/D13/D14/D16`) -/

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

@[simp] theorem pow2_zero : pow2 0 = 1 := rfl
@[simp] theorem pow2_succ (n : Nat) : pow2 (n + 1) = 2 * pow2 n := rfl
@[simp] theorem pow2_one : pow2 1 = 2 := rfl
@[simp] theorem pow2_two : pow2 2 = 4 := rfl

theorem pow2_ge_succ (n : Nat) : n + 1 ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le.refl
  | succ k ih => simp only [pow2]; omega

theorem pow2_pos (n : Nat) : 1 ≤ pow2 n :=
  Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) (pow2_ge_succ n)

theorem pow2_mono (a : Nat) : ∀ (b : Nat), a ≤ b → pow2 a ≤ pow2 b := by
  intro b
  induction b with
  | zero =>
      intro h
      cases a with
      | zero => exact Nat.le_refl _
      | succ m => exact absurd h (Nat.not_succ_le_zero m)
  | succ k ih =>
      intro h
      cases Nat.lt_or_eq_of_le h with
      | inl hlt =>
          have h1 := ih (Nat.le_of_lt_succ hlt)
          have h2 : pow2 (k + 1) = 2 * pow2 k := pow2_succ k
          omega
      | inr heq =>
          subst heq
          exact Nat.le_refl _

theorem pow2_ge_double (n : Nat) : 2 * n ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le_succ 0
  | succ k ih => have h1 := pow2_ge_succ k; simp only [pow2]; omega

theorem tower_strict (n : Nat) : n < pow2 n := pow2_ge_succ n

theorem pow2_gap' (a d : Nat) (_h : 1 ≤ a) : d ≤ pow2 (a + d) - pow2 a := by
  induction d with
  | zero => omega
  | succ j ih =>
      have h1 : pow2 (a + (j + 1)) = 2 * pow2 (a + j) := pow2_succ (a + j)
      have h2 := pow2_pos (a + j)
      have h3 := pow2_mono a (a + j) (Nat.le_add_right a j)
      omega

theorem pow2_gap (a : Nat) : ∀ (b : Nat), 1 ≤ a → a ≤ b → b - a ≤ pow2 b - pow2 a := by
  intro b h1 h2
  have hd := pow2_gap' a (b - a) h1
  have hsym : pow2 b = pow2 (a + (b - a)) := by rw [Nat.add_sub_of_le h2]
  rw [hsym]
  exact hd

def UofS (S : Nat) : Nat := pow2 S - S

inductive GlmMove where
  | rename : GlmMove
  | eliminate : GlmMove
  | lift (k : Nat) : GlmMove
  deriving DecidableEq

def glmCost : GlmMove → Nat
  | .rename => 0
  | .eliminate => 0
  | .lift k => k

theorem eliminate_floor (S : Nat) : 1 ≤ UofS S := by
  have h := tower_strict S
  show 1 ≤ pow2 S - S
  exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact h)

theorem eliminate_loses_patterns (S : Nat) (h : 1 ≤ S) : pow2 (S - 1) < pow2 S := by
  cases S with
  | zero => exact absurd h (Nat.not_succ_le_zero 0)
  | succ k =>
    have h2 := pow2_pos k
    change pow2 k < 2 * pow2 k
    omega

theorem eliminate_shrinks_backlog (S : Nat) (h : 1 ≤ S) : UofS (S - 1) ≤ UofS S := by
  cases S with
  | zero => exact absurd h (Nat.not_succ_le_zero 0)
  | succ k =>
    have h2 := pow2_pos k
    show pow2 k - k ≤ 2 * pow2 k - (k + 1)
    omega

theorem U_step_up (S : Nat) (_h : 1 ≤ S) : UofS S < UofS (S + 1) := by
  have h2 := pow2_ge_succ S
  show pow2 S - S < 2 * pow2 S - (S + 1)
  omega

theorem lift_grows_debt (S : Nat) (h1 : 1 ≤ S) : ∀ k, 1 ≤ k → UofS S < UofS (S + k) := by
  intro k
  induction k with
  | zero => intro h2; exact absurd h2 (Nat.not_succ_le_zero 0)
  | succ j ih =>
      intro _
      cases j with
      | zero => exact U_step_up S h1
      | succ j' =>
        have hprev := ih (Nat.succ_le_succ (Nat.zero_le j'))
        have hstep := U_step_up (S + (j' + 1)) (Nat.le_trans h1 (Nat.le_add_right S (j' + 1)))
        exact Nat.lt_trans hprev hstep

theorem cost0_cannot_win (S : Nat) : 1 ≤ UofS S := eliminate_floor S

/-- Scoped subset-naming schedule (`GLM.Universe`, renamed `SubsetSchedule` per Ballot `D1/D13`):
models ONLY the subset-naming family where `S (n + 1) ≤ pow2 (S n)`. -/
structure SubsetSchedule where
  S        : Nat → Nat
  ground   : S 0 = 0
  lift_min : ∀ n, S n + 1 ≤ S (n + 1)
  lift_cap : ∀ n, S (n + 1) ≤ pow2 (S n)

/-- Ballot D13 witness: `{a}` (1 glyph) facing 3-way separation leaves this family (`3 > pow2 1 = 2`). -/
theorem subset_cap_counterexample_three_way : pow2 1 < 3 := by decide

def frugal : SubsetSchedule where
  S := fun n => n
  ground := rfl
  lift_min := fun _ => Nat.le_refl _
  lift_cap := pow2_ge_succ

def U (u : SubsetSchedule) (n : Nat) : Nat := UofS (u.S n)

theorem U_ground_one (u : SubsetSchedule) : U u 0 = 1 := by
  show pow2 (u.S 0) - u.S 0 = 1
  rw [u.ground, pow2_zero]

theorem S_one_forced (u : SubsetSchedule) : u.S 1 = 1 := by
  have h1 := u.lift_min 0
  have h2 := u.lift_cap 0
  rw [u.ground] at h1 h2
  rw [pow2_zero] at h2
  exact Nat.le_antisymm h2 h1

theorem S_two_forced (u : SubsetSchedule) : u.S 2 = 2 := by
  have hs1 := S_one_forced u
  have h1 := u.lift_min 1
  have h2 := u.lift_cap 1
  rw [hs1] at h1 h2
  rw [pow2_one] at h2
  exact Nat.le_antisymm h2 h1

theorem S_three_range (u : SubsetSchedule) : u.S 3 = 3 ∨ u.S 3 = 4 := by
  have hs2 := S_two_forced u
  have h1 := u.lift_min 2
  have h2 := u.lift_cap 2
  rw [hs2] at h1 h2
  rw [pow2_two] at h2
  cases Nat.lt_or_eq_of_le h2 with
  | inl hlt => exact Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ hlt) h1)
  | inr heq => exact Or.inr heq

theorem S_ge_one (u : SubsetSchedule) : ∀ n, 1 ≤ n → 1 ≤ u.S n
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ => Nat.le_of_eq (S_one_forced u).symm
  | k + 2, _ => Nat.le_trans (S_ge_one u (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
      (Nat.le_trans (Nat.le_succ _) (u.lift_min (k + 1)))

theorem S_ge_id (u : SubsetSchedule) : ∀ n, n ≤ u.S n
  | 0 => Nat.zero_le _
  | k + 1 => Nat.le_trans (Nat.succ_le_succ (S_ge_id u k)) (u.lift_min k)

/-- Ballot D16: frugality (`S(n) = n`) pointwise minimizes backlog within `SubsetSchedule`. -/
theorem U_min_frugal (u : SubsetSchedule) : ∀ n, U frugal n ≤ U u n
  | 0 => by rw [U_ground_one frugal, U_ground_one u]; exact Nat.le_refl 1
  | k + 1 => by
    have h1 : k + 1 ≤ u.S (k + 1) := S_ge_id u (k + 1)
    have hpos : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hgap := pow2_gap (k + 1) (u.S (k + 1)) hpos h1
    have hmon := pow2_mono (k + 1) (u.S (k + 1)) h1
    show pow2 (k + 1) - (k + 1) ≤ pow2 (u.S (k + 1)) - u.S (k + 1)
    omega

theorem U_grows (u : SubsetSchedule) (n : Nat) (hn : 1 ≤ n) : U u n < U u (n + 1) := by
  have hmin := u.lift_min n
  have hcap := u.lift_cap n
  have hmon := pow2_mono (u.S n + 1) (u.S (n + 1)) hmin
  have h2 := pow2_succ (u.S n)
  have hpos := S_ge_one u n hn
  have hgs := pow2_ge_succ (u.S n)
  show pow2 (u.S n) - u.S n < pow2 (u.S (n + 1)) - u.S (n + 1)
  omega

theorem frugal_delta (n : Nat) : U frugal (n + 1) - U frugal n = pow2 n - 1 := by
  show (pow2 (n + 1) - (n + 1)) - (pow2 n - n) = pow2 n - 1
  have h := pow2_ge_succ n
  rw [pow2_succ]
  omega

def greedyS : Nat → Nat
  | 0 => 0
  | n + 1 => pow2 (greedyS n)

def greedy : SubsetSchedule where
  S := greedyS
  ground := rfl
  lift_min := fun n => pow2_ge_succ (greedyS n)
  lift_cap := fun _ => Nat.le_refl _

theorem greedy_delta (n : Nat) :
    U greedy (n + 1) - U greedy n =
      pow2 (pow2 (greedyS n)) - 2 * pow2 (greedyS n) + greedyS n := by
  show (pow2 (pow2 (greedyS n)) - pow2 (greedyS n)) - (pow2 (greedyS n) - greedyS n) =
       pow2 (pow2 (greedyS n)) - 2 * pow2 (greedyS n) + greedyS n
  have h5 : 2 * pow2 (greedyS n) ≤ pow2 (pow2 (greedyS n)) := pow2_ge_double (pow2 (greedyS n))
  have h6 : greedyS n ≤ pow2 (greedyS n) :=
    Nat.le_trans (Nat.le_succ _) (pow2_ge_succ (greedyS n))
  omega

def maxLen {α : Type} (f : Nat → List α) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxLen f n) (f n).length

theorem maxLen_ge {α : Type} (f : Nat → List α) :
    ∀ (n i : Nat), i < n → (f i).length ≤ maxLen f n
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
    cases Nat.lt_succ_iff_lt_or_eq.mp hi with
    | inl hlt => exact Nat.le_trans (maxLen_ge f k i hlt) (Nat.le_max_left _ _)
    | inr heq => subst heq; exact Nat.le_max_right _ _

def extendFinList {s : Nat} (f : Fin (pow2 s) → List (Fin s)) : Nat → List (Fin s) :=
  fun i => if h : i < pow2 s then f ⟨i, h⟩ else []

/-- Ballot D14 (`glm_diagonal`): misses a longer saying over existing glyphs (does not derive `+1` glyph cost). -/
theorem glm_diagonal (s : Nat) (hs : 0 < s) (f : Fin (pow2 s) → List (Fin s)) :
    ∃ w : List (Fin s), ∀ p : Fin (pow2 s), f p ≠ w := by
  refine ⟨List.replicate (maxLen (extendFinList f) (pow2 s) + 1) ⟨0, hs⟩, ?_⟩
  intro p heq
  have h0 : extendFinList f p.val = f p := by
    unfold extendFinList
    rw [dif_pos p.isLt]
  have h1 : (extendFinList f p.val).length = maxLen (extendFinList f) (pow2 s) + 1 := by
    rw [h0, heq, len_replicate]
  have h2 := maxLen_ge (extendFinList f) (pow2 s) p.val p.isLt
  rw [h1] at h2
  exact Nat.not_succ_le_self _ h2

/-- Combined Bridge fence: an unbounded-length list report `Fin m → List (Fin 1)` at `glyphs = 1`
violates `HasCapacity id` whenever `2 ≤ m`. -/
theorem unbounded_list_violates_hasCapacity_id (m : Nat) (hm : 2 ≤ m) :
    let S : Stage.{0, 0} (Fin m) :=
      { glyphCount := 1, Expr := List (Fin 1), rep := fun i => List.replicate i.val ⟨0, by decide⟩ }
    ¬ HasCapacity id S := by
  intro S hCap
  have hRes : ∀ x y : Fin m, S.rep x = S.rep y → x = y := by
    intro x y hEq
    have hL := congrArg List.length hEq
    dsimp only [S] at hL
    rw [len_replicate, len_replicate] at hL
    exact Fin.ext hL
  have hBound : m ≤ 1 := capacity_lower_bound_of_resolves hCap hRes
  exact absurd (Nat.le_trans hm hBound) (by decide)

/-! ## 5.3 Tower Tally, Lookahead Tie-Break, Stabilization vs. Cantor Driver, `G39`, & Layer-3 Controls -/

def glyphTally {X : Type u} (T : WitnessTower.{u, v} X) (n : Nat) : Nat :=
  (T.stage n).glyphCount

def sumAddedGlyphs {X : Type u} (T : WitnessTower.{u, v} X) : Nat → Nat
  | 0 => 0
  | n + 1 => sumAddedGlyphs T n + (T.liftAt n).addedGlyphs

theorem glyphTally_eq_init_plus_sum {X : Type u} (T : WitnessTower.{u, v} X) :
    ∀ n : Nat, glyphTally T n = glyphTally T 0 + sumAddedGlyphs T n
  | 0 => rfl
  | n + 1 => by
    have ih := glyphTally_eq_init_plus_sum T n
    have hLaw := (T.liftAt n).countLaw
    unfold glyphTally sumAddedGlyphs
    rw [hLaw]
    unfold glyphTally at ih
    rw [ih, Nat.add_assoc]

def greedyTieRepA (i : Fin 4) : Bool := (i.val == 1) || (i.val == 3)
def greedyTieRepB (i : Fin 4) : Bool := (i.val == 1) || (i.val == 2)

/-- Prompt 6 witness: lookahead (`greedyTieRepB`) anticipates Stage-1 `{0≠2}` with 2 classes while
greedy Stage-0 split (`greedyTieRepA`) is forced to `≥ 3` glyphs under `HasCapacity id`. -/
theorem lookahead_beats_greedy_tie :
    (greedyTieRepA 0 ≠ greedyTieRepA 1 ∧ greedyTieRepA 2 ≠ greedyTieRepA 3) ∧
    (greedyTieRepB 0 ≠ greedyTieRepB 1 ∧ greedyTieRepB 2 ≠ greedyTieRepB 3) ∧
    (greedyTieRepA 0 = greedyTieRepA 2) ∧
    (greedyTieRepB 0 ≠ greedyTieRepB 2) ∧
    (∀ S' : Stage.{0, 0} (Fin 4), HasCapacity id S' →
      (∀ x y, S'.rep x = S'.rep y → greedyTieRepA x = greedyTieRepA y) →
      S'.rep 0 ≠ S'.rep 2 →
      3 ≤ S'.glyphCount) := by
  refine ⟨by decide, by decide, rfl, by decide, ?_⟩
  intro S' hCap hRef h02
  let idx3 : Fin 3 → Fin 4 := fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  let S3 : Stage.{0, 0} (Fin 3) :=
    { glyphCount := S'.glyphCount, Expr := S'.Expr, rep := fun i => S'.rep (idx3 i) }
  have hRes3 : ∀ a b : Fin 3, S3.rep a = S3.rep b → a = b := by
    intro a b hRep
    rcases a with ⟨ka, ha⟩
    rcases b with ⟨kb, hb⟩
    cases ka with
    | zero =>
      cases kb with
      | zero => rfl
      | succ kb' =>
        cases kb' with
        | zero => exact absurd (hRef 0 1 hRep) (by decide)
        | succ kb'' =>
          cases kb'' with
          | zero => exact absurd hRep h02
          | succ m => exact absurd hb (by omega)
    | succ ka' =>
      cases ka' with
      | zero =>
        cases kb with
        | zero => exact absurd (hRef 1 0 hRep) (by decide)
        | succ kb' =>
          cases kb' with
          | zero => rfl
          | succ kb'' =>
            cases kb'' with
            | zero => exact absurd (hRef 1 2 hRep) (by decide)
            | succ m => exact absurd hb (by omega)
      | succ ka'' =>
        cases ka'' with
        | zero =>
          cases kb with
          | zero => exact absurd hRep.symm h02
          | succ kb' =>
            cases kb' with
            | zero => exact absurd (hRef 2 1 hRep) (by decide)
            | succ kb'' =>
              cases kb'' with
              | zero => rfl
              | succ m => exact absurd hb (by omega)
        | succ m => exact absurd ha (by omega)
  exact capacity_lower_bound_of_resolves (m := 3) (cap := id) (S' := S3) hCap hRes3

theorem fin3_maximal_injective_stabilizes {P : Type u} {Y : Type w}
    (rep : Fin 3 → P) (hInj : Function.Injective rep) (need : Fin 3 → Y) :
    ¬ Nonempty (Obstruction (ReportTask.mk rep need)) := by
  rintro ⟨obs⟩
  exact obs.diffNeed (congrArg need (hInj obs.sameRep))

theorem cantor_no_surjection {P : Type u} (f : P → (P → Bool)) :
    ∃ g : P → Bool, ∀ p : P, f p ≠ g := by
  refine ⟨fun p => !(f p p), ?_⟩
  intro p hEq
  have hAt := congrFun hEq p
  cases hp : f p p <;> simp [hp] at hAt

theorem cantor_demand_driver_step {X : Type u} (S : Stage.{u, v} X)
    (f : S.Expr → (S.Expr → Bool)) :
    ∃ g : S.Expr → Bool, ∀ e : S.Expr, f e ≠ g :=
  cantor_no_surjection f

/-- Cosmos G39 (`KEEP_AS_KILL`): neither tuple `(2, 4, 6, 1, 0)` nor `(2, 3, 4, 5, 6)` is adopted as `S(n)`. -/
theorem cosmos_g39_tuples_disagree : (2, 4, 6, 1, 0) ≠ (2, 3, 4, 5, 6) := by decide

/-- Layer-3 Riemann quarantine (`mssn_reading.md`): `F(s) = (4s - 1)(4s - 3)` is symmetric around `1/2`,
vanishes at `1/4` and `3/4` (`4s ∈ {1, 3}`), and evaluates to `-1 ≠ 0` at `s = 1/2` (`4s = 2`). -/
theorem mssn_reading_symmetry_off_line_zeros :
    ((1 - 1 : Int) * (1 - 3) = 0) ∧
    ((3 - 1 : Int) * (3 - 3) = 0) ∧
    ((2 - 1 : Int) * (2 - 3) = -1) ∧
    ((2 - 1 : Int) * (2 - 3) ≠ 0) := by
  decide

/-- Layer-3 Riemann quarantine (`mssn_reading.md`): irreducibility in `2ℕ + 3ℕ` does not give unique
factorization (`6 = 2 + 2 + 2 = 3 + 3`). -/
theorem mssn_reading_nonunique_factorization_2_3 :
    2 * 3 + 3 * 0 = 6 ∧ 2 * 0 + 3 * 2 = 6 ∧ (3, 0) ≠ (0, 2) := by
  decide

end SnTowerData

end ModTowerPolicies

section ModCarrierBoundary

/-!
# ANA-001 carrier and symmetry boundary

These are conditional facts about supplied relation carriers and a fixed Boolean
model. They do not construct an S(n) stage sequence or derive a carrier from `<>`.
The directed edge and the symmetric link retain different symmetry. Invariance
of a classifier is stated explicitly and is distinct from general equivariance.

Adapted from the supplied SnTower.lean. The duplicate SnTower_legacy.lean adds
no mathematics and is omitted. Proof bodies are retained.
-/

namespace CarrierBoundary

/-- A supplied irreflexive relation witness separates its endpoints. -/
theorem irrefl_witness_ne {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    {a b : α} (hab : r a b) : a ≠ b := by
  intro h
  subst h
  exact hirr a hab

/-- A supplied subsingleton carrier admits no irreflexive relation witness. -/
theorem no_witness_on_subsingleton {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    (hsub : ∀ x y : α, x = y) (a b : α) : ¬ r a b := by
  intro hab
  have h : a = b := hsub a b
  subst h
  exact hirr a hab

/-- The directed cut `D₂` on `Bool`: the single oriented, irreflexive arc `false → true`. -/
def D2 (x y : Bool) : Prop := x = false ∧ y = true

/-- Every endomap of `Bool` preserving and reflecting
`D₂` is the identity: the directed irreflexive cut breaks all permutation symmetry. -/
theorem oriented_rigid (g : Bool → Bool)
    (h : ∀ x y, D2 x y ↔ D2 (g x) (g y)) : ∀ x, g x = x := by
  have hft : D2 (g false) (g true) := (h false true).mp ⟨rfl, rfl⟩
  intro x
  cases x with
  | false => exact hft.1
  | true => exact hft.2

/-- The symmetric link `S₂` on `Bool`: the transposition-invariant distinction `x ≠ y`. -/
def S2 (x y : Bool) : Prop := x ≠ y

/-- Boolean negation is an automorphism of the symmetric link `S₂`. -/
theorem swap_is_S2_automorphism : ∀ x y, S2 x y ↔ S2 (!x) (!y) := by
  intro x y
  cases x <;> cases y <;> simp [S2]

/-- A swap-invariant classifier has equal values on the two endpoints.
This does not exclude nonconstant equivariant maps into a target that also swaps. -/
theorem swapInvariant_classifier_cannot_separate (f : Bool → Bool)
    (hinv : ∀ x, f (!x) = f x) : f false = f true := by
  simpa using (hinv false).symm

end CarrierBoundary

end ModCarrierBoundary

section ModReportBoundary

/-!
# ANA-001 report factorization and added-information boundary

Direct proofs of the six ideas exposed by the supplied ShadowFactorization.lean
facade. No Legacy or Imported module is needed. The source, report, and target
types are supplied; the results are not restricted to finite carriers.

The quotient below identifies exactly equal report values. Its factorization
criterion does not authorize quotienting an arbitrary nontransitive comparison,
or define a decoder at report values outside the realized image. A successful
extra coordinate must supply a distinction that the old report did not retain.
-/

namespace ReportBoundary

universe u v w z

def FiberConstant {Source : Type u} {Report : Type v} {Value : Type w}
    (report : Source → Report) (value : Source → Value) : Prop :=
  ∀ a b : Source, report a = report b → value a = value b

def reportSetoid {Source : Type u} {Report : Type v}
    (report : Source → Report) : Setoid Source where
  r a b := report a = report b
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h₁ h₂ => h₁.trans h₂ }

abbrev ReportQuotient {Source : Type u} {Report : Type v}
    (report : Source → Report) := Quotient (reportSetoid report)

def reportClass {Source : Type u} {Report : Type v}
    (report : Source → Report) (source : Source) : ReportQuotient report :=
  Quotient.mk (reportSetoid report) source

/-- One lost required distinction blocks every total report-only decoder. -/
theorem shadow_collision_blocks_total_decoder
    {Source : Type u} {Shadow : Type v} {Value : Type w}
    (shadow : Source → Shadow) (value : Source → Value) (a b : Source)
    (hShadow : shadow a = shadow b) (hValue : value a ≠ value b) :
    ¬ ∃ decode : Shadow → Value,
      ∀ source : Source, decode (shadow source) = value source := by
  rintro ⟨decode, hDecode⟩
  apply hValue
  rw [← hDecode a, ← hDecode b, hShadow]

/-- A supplied decoder forces its target to be constant on report fibers. -/
theorem shadow_factorization_implies_fiber_invariance
    {Source : Type u} {Shadow : Type v} {Value : Type w}
    (shadow : Source → Shadow) (value : Source → Value)
    (hFactor : ∃ decode : Shadow → Value,
      ∀ source : Source, decode (shadow source) = value source) :
    FiberConstant shadow value := by
  obtain ⟨decode, hDecode⟩ := hFactor
  intro a b hShadow
  rw [← hDecode a, ← hDecode b, hShadow]

/-- Constructive descent to the report-equality quotient, without choosing representatives. -/
theorem shadow_quotient_descent_iff_fiber_invariance
    {Source : Type u} {Shadow : Type v} {Value : Type w}
    (shadow : Source → Shadow) (value : Source → Value) :
    (∃ decode : ReportQuotient shadow → Value,
      ∀ source : Source, decode (reportClass shadow source) = value source)
      ↔ FiberConstant shadow value := by
  constructor
  · rintro ⟨decode, hDecode⟩ a b hShadow
    have hClass : reportClass shadow a = reportClass shadow b :=
      Quotient.sound hShadow
    exact (hDecode a).symm.trans ((congrArg decode hClass).trans (hDecode b))
  · intro hConstant
    exact ⟨Quotient.lift value hConstant, fun _ => rfl⟩

/-- Postcomposition cannot recover a distinction already lost by the fine report. -/
theorem shadow_coarsening_cannot_repair_collision
    {Source : Type u} {FineShadow : Type v} {CoarseShadow : Type z} {Value : Type w}
    (fineShadow : Source → FineShadow) (coarsen : FineShadow → CoarseShadow)
    (value : Source → Value) (a b : Source)
    (hFineCollision : fineShadow a = fineShadow b) (hValue : value a ≠ value b) :
    ¬ ∃ decode : CoarseShadow → Value,
      ∀ source : Source, decode (coarsen (fineShadow source)) = value source :=
  shadow_collision_blocks_total_decoder
    (fun source => coarsen (fineShadow source)) value a b
    (congrArg coarsen hFineCollision) hValue

/-- Any successful extra coordinate must separate this same-report/different-target pair. -/
theorem shadow_augmentation_must_separate_collision
    {Source : Type u} {Shadow : Type v} {Extra : Type z} {Value : Type w}
    (shadow : Source → Shadow) (extra : Source → Extra) (value : Source → Value)
    (a b : Source) (hShadow : shadow a = shadow b) (hValue : value a ≠ value b)
    (decode : Shadow × Extra → Value)
    (hDecode : ∀ source : Source,
      decode (shadow source, extra source) = value source) : extra a ≠ extra b := by
  intro hExtra
  apply hValue
  rw [← hDecode a, ← hDecode b, hShadow, hExtra]

/-- An extra coordinate computed solely from the old report cannot repair its collision. -/
theorem shadow_derived_augmentation_cannot_repair_collision
    {Source : Type u} {Shadow : Type v} {Extra : Type z} {Value : Type w}
    (shadow : Source → Shadow) (deriveExtra : Shadow → Extra) (value : Source → Value)
    (a b : Source) (hShadow : shadow a = shadow b) (hValue : value a ≠ value b) :
    ¬ ∃ decode : Shadow × Extra → Value,
      ∀ source : Source,
        decode (shadow source, deriveExtra (shadow source)) = value source := by
  rintro ⟨decode, hDecode⟩
  exact (shadow_augmentation_must_separate_collision shadow
    (fun source => deriveExtra (shadow source)) value a b hShadow hValue
    decode hDecode) (congrArg deriveExtra hShadow)

end ReportBoundary

end ModReportBoundary

section ModPacketContracts

/-!
# ANA-001 optional packet and counter contracts

`LicensedLift` assumes its level increment, budget decrease, and increased sum
of declared counters. Its theorems expose those supplied conditions; the record
has no expression/report preservation law or proof that a task forces a lift.
Its strictly decreasing natural-number budget bounds any chain of such lifts.

`Fidelity` compares six strings. Successful packetization is constrained by the
supplied soundness field; the contract neither requires an output nor establishes
that natural-language meaning was faithfully encoded. Authority is an enum here.

Adapted from the supplied SLevel.lean; declaration bodies are retained.
-/

namespace SnPacketGame

inductive AuthorityEffect where
  | none
  | claimed
  deriving DecidableEq, Repr

structure SLevel where
  n : Nat
  symbols : Nat
  operators : Nat
  packetFamilies : Nat
  witnesses : Nat
  liftBudget : Nat
  deriving Repr

def SLevel.declaredMass (S : SLevel) : Nat :=
  S.symbols + S.operators + S.packetFamilies + S.witnesses

structure LicensedLift (source target : SLevel) where
  level_step : target.n = source.n + 1
  budget_drops : target.liftBudget < source.liftBudget
  declares_new_structure : source.declaredMass < target.declaredMass

theorem licensed_lift_forces_next_level
    (source target : SLevel) (lift : LicensedLift source target) :
    target.n = source.n + 1 :=
  lift.level_step

theorem licensed_lift_consumes_budget
    (source target : SLevel) (lift : LicensedLift source target) :
    target.liftBudget < source.liftBudget :=
  lift.budget_drops

theorem licensed_lift_not_silent_on_declared_structure
    (source target : SLevel) (lift : LicensedLift source target) :
    source.declaredMass ≠ target.declaredMass := by
  intro hsame
  have hdecl := lift.declares_new_structure
  rw [hsame] at hdecl
  exact Nat.lt_irrefl target.declaredMass hdecl

structure RawSeed where
  taskIdentity : String
  protectedBoundary : String
  terminalTarget : String
  evidenceCeiling : String
  oraclePolicy : String
  allowedTransforms : String
  deriving Repr

structure TypedPacket where
  taskIdentity : String
  protectedBoundary : String
  terminalTarget : String
  evidenceCeiling : String
  oraclePolicy : String
  allowedTransforms : String
  authorityEffect : AuthorityEffect
  deriving Repr

def Fidelity (seed : RawSeed) (packet : TypedPacket) : Prop :=
  packet.taskIdentity = seed.taskIdentity ∧
    packet.protectedBoundary = seed.protectedBoundary ∧
    packet.terminalTarget = seed.terminalTarget ∧
    packet.evidenceCeiling = seed.evidenceCeiling ∧
    packet.oraclePolicy = seed.oraclePolicy ∧
    packet.allowedTransforms = seed.allowedTransforms

structure PacketizationContract where
  compile : RawSeed → Option TypedPacket
  sound :
    ∀ seed packet,
      compile seed = some packet →
        Fidelity seed packet ∧ packet.authorityEffect = AuthorityEffect.none

theorem packetization_contract_preserves_fidelity
    (C : PacketizationContract) (seed : RawSeed) (packet : TypedPacket)
    (hCompile : C.compile seed = some packet) :
    Fidelity seed packet :=
  (C.sound seed packet hCompile).1

theorem packetization_contract_no_authority
    (C : PacketizationContract) (seed : RawSeed) (packet : TypedPacket)
    (hCompile : C.compile seed = some packet) :
    packet.authorityEffect = AuthorityEffect.none :=
  (C.sound seed packet hCompile).2

inductive PromptWorld where
  | faithful
  | silentMutation
  deriving DecidableEq, Repr

def packetShape (_world : PromptWorld) : Unit :=
  ()

def semanticTruth : PromptWorld → Bool
  | PromptWorld.faithful => true
  | PromptWorld.silentMutation => false

theorem packet_shape_forgets_semantic_truth :
    ¬ ∃ F : Unit → Bool,
        ∀ world : PromptWorld, F (packetShape world) = semanticTruth world := by
  intro h
  rcases h with ⟨F, hF⟩
  have hFaithful := hF PromptWorld.faithful
  have hMutation := hF PromptWorld.silentMutation
  change F () = true at hFaithful
  change F () = false at hMutation
  rw [hFaithful] at hMutation
  cases hMutation


end SnPacketGame

end ModPacketContracts

section ModTowerProfiles

/-!
# ANA-001 optional arithmetic profiles and indexed-data contracts

`TowerProfile.coord` is the supplied progression `base + delta * k`.
Its index is separate from a `LicensedLift` chain and from a productive S(n)
construction. Delta 2 is an explicit example, not a derived universal step.

The historical name `zetaAt` denotes an arbitrary `Nat → Nat → Int` function.
No law connects it to analytic zeta, primes, a finite sampling procedure, or its
profile parameter. The continuum-admissibility record checks Boolean flags,
not proofs of an analytic theorem. Collision statements below are ordinary
report-factorization obstructions under their stated assumptions.

Adapted from the supplied TowerZeta.lean. Declaration bodies and narrow theorem
statements are retained; historical imports and axiom-print commands are replaced
by this package's modules and centralized audit.
-/

namespace SnPacketGame

universe u v w

structure TowerProfile where
  base : Nat
  delta : Nat
  deriving Repr

def TowerProfile.coord (T : TowerProfile) (k : Nat) : Nat :=
  T.base + T.delta * k

def deltaTwoTower : TowerProfile :=
  { base := 0, delta := 2 }

def deltaTower (delta : Nat) : TowerProfile :=
  { base := 0, delta := delta }

def positiveDeltaTower (index : Nat) : TowerProfile :=
  deltaTower (index + 1)

theorem delta_tower_first_coordinate (delta : Nat) :
    (deltaTower delta).coord 1 = delta := by
  unfold deltaTower TowerProfile.coord
  rw [Nat.mul_one, Nat.zero_add]

theorem positive_delta_tower_first_coordinate (index : Nat) :
    (positiveDeltaTower index).coord 1 = index + 1 := by
  unfold positiveDeltaTower
  exact delta_tower_first_coordinate (index + 1)

theorem positive_delta_tower_has_positive_step (index : Nat) :
    0 < (positiveDeltaTower index).delta := by
  unfold positiveDeltaTower deltaTower
  exact Nat.succ_pos index

theorem positive_delta_tower_family_injective_first_coordinate :
    Function.Injective (fun index : Nat =>
      (positiveDeltaTower index).coord 1) := by
  intro indexA indexB hEq
  change (positiveDeltaTower indexA).coord 1 =
    (positiveDeltaTower indexB).coord 1 at hEq
  rw [positive_delta_tower_first_coordinate indexA,
    positive_delta_tower_first_coordinate indexB] at hEq
  change Nat.succ indexA = Nat.succ indexB at hEq
  exact Nat.succ.inj hEq

theorem distinct_positive_delta_towers_have_distinct_first_coordinates
    {indexA indexB : Nat} (hIndex : indexA ≠ indexB) :
    (positiveDeltaTower indexA).coord 1 ≠
      (positiveDeltaTower indexB).coord 1 := by
  intro hEq
  exact hIndex (positive_delta_tower_family_injective_first_coordinate hEq)

theorem positive_delta_tower_index_one_is_delta_two :
    positiveDeltaTower 1 = deltaTwoTower := by
  rfl

theorem positive_delta_tower_packet_game_index_iff_first_coordinate_two
    (index : Nat) :
    (positiveDeltaTower index).coord 1 = 2 ↔ index = 1 := by
  constructor
  · intro hEq
    rw [positive_delta_tower_first_coordinate] at hEq
    change Nat.succ index = Nat.succ 1 at hEq
    exact Nat.succ.inj hEq
  · intro hIndex
    rw [positive_delta_tower_first_coordinate, hIndex]

theorem delta_tower_first_coordinate_injective :
    Function.Injective (fun delta : Nat => (deltaTower delta).coord 1) := by
  intro deltaA deltaB hEq
  change (deltaTower deltaA).coord 1 = (deltaTower deltaB).coord 1 at hEq
  rw [delta_tower_first_coordinate deltaA] at hEq
  rw [delta_tower_first_coordinate deltaB] at hEq
  exact hEq

theorem distinct_delta_towers_have_distinct_first_coordinates
    {deltaA deltaB : Nat} (hDelta : deltaA ≠ deltaB) :
    (deltaTower deltaA).coord 1 ≠ (deltaTower deltaB).coord 1 := by
  intro hEq
  exact hDelta (delta_tower_first_coordinate_injective hEq)

theorem delta_tower_is_delta_two_iff_first_coordinate_two (delta : Nat) :
    (deltaTower delta).coord 1 = 2 ↔ delta = 2 := by
  constructor
  · intro hEq
    rw [delta_tower_first_coordinate] at hEq
    exact hEq
  · intro hDelta
    rw [delta_tower_first_coordinate, hDelta]

theorem tower_step_law (T : TowerProfile) (k : Nat) :
    T.coord (k + 1) = T.coord k + T.delta := by
  unfold TowerProfile.coord
  rw [Nat.mul_succ, Nat.add_assoc]

theorem positive_delta_tower_step_law (index k : Nat) :
    (positiveDeltaTower index).coord (k + 1) =
      (positiveDeltaTower index).coord k + (index + 1) := by
  unfold positiveDeltaTower
  exact tower_step_law (deltaTower (index + 1)) k

theorem delta_two_tower_step (k : Nat) :
    deltaTwoTower.coord (k + 1) = deltaTwoTower.coord k + 2 := by
  simpa [deltaTwoTower] using tower_step_law deltaTwoTower k

theorem positive_delta_step_strict
    (T : TowerProfile) (hDelta : 0 < T.delta) (k : Nat) :
    T.coord k < T.coord (k + 1) := by
  rw [tower_step_law]
  exact Nat.lt_add_of_pos_right hDelta

theorem positive_delta_no_terminal_coordinate
    (T : TowerProfile) (hDelta : 0 < T.delta) :
    ∀ k : Nat, ∃ j : Nat, T.coord k < T.coord j := by
  intro k
  exact ⟨k + 1, positive_delta_step_strict T hDelta k⟩

theorem same_base_first_coordinate_equal_forces_delta_equal
    (base deltaA deltaB : Nat) :
    ({ base := base, delta := deltaA : TowerProfile }).coord 1 =
        ({ base := base, delta := deltaB : TowerProfile }).coord 1 →
      deltaA = deltaB := by
  intro hEq
  change base + deltaA * 1 = base + deltaB * 1 at hEq
  rw [Nat.mul_one, Nat.mul_one] at hEq
  induction base with
  | zero =>
      simpa using hEq
  | succ base ih =>
      have hSucc : (base + deltaA).succ = (base + deltaB).succ := by
        simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hEq
      apply ih
      exact Nat.succ.inj hSucc

structure TowerZetaFamily (T : TowerProfile) where
  zetaAt : Nat → Nat → Int
  authorityEffect : AuthorityEffect

def evidenceOnlyZetaFamily
    (T : TowerProfile) (zetaAt : Nat → Nat → Int) : TowerZetaFamily T :=
  { zetaAt, authorityEffect := AuthorityEffect.none }

theorem evidence_only_zeta_family_no_authority
    (T : TowerProfile) (zetaAt : Nat → Nat → Int) :
    (evidenceOnlyZetaFamily T zetaAt).authorityEffect = AuthorityEffect.none := by
  rfl

def deltaTowerZetaFamily
    (delta : Nat) (zetaAt : Nat → Nat → Int) :
    TowerZetaFamily (deltaTower delta) :=
  evidenceOnlyZetaFamily (deltaTower delta) zetaAt

theorem delta_tower_zeta_family_no_authority
    (delta : Nat) (zetaAt : Nat → Nat → Int) :
    (deltaTowerZetaFamily delta zetaAt).authorityEffect = AuthorityEffect.none := by
  rfl

theorem every_delta_has_evidence_only_zeta_family
    (delta : Nat) :
    ∃ Z : TowerZetaFamily (deltaTower delta),
      Z.authorityEffect = AuthorityEffect.none := by
  exact ⟨deltaTowerZetaFamily delta (fun _ _ => 0), rfl⟩

theorem every_positive_delta_tower_has_evidence_only_zeta_family
    (index : Nat) :
    ∃ Z : TowerZetaFamily (positiveDeltaTower index),
      Z.authorityEffect = AuthorityEffect.none := by
  unfold positiveDeltaTower
  exact every_delta_has_evidence_only_zeta_family (index + 1)

theorem delta_tower_zeta_family_carrier_first_coordinate
    (delta : Nat) (zetaAt : Nat → Nat → Int) :
    (deltaTower delta).coord 1 = delta ∧
      (deltaTowerZetaFamily delta zetaAt).authorityEffect =
        AuthorityEffect.none := by
  exact ⟨delta_tower_first_coordinate delta,
    delta_tower_zeta_family_no_authority delta zetaAt⟩

theorem distinct_delta_zeta_family_carriers_have_distinct_first_coordinates
    {deltaA deltaB : Nat}
    (_ZA : TowerZetaFamily (deltaTower deltaA))
    (_ZB : TowerZetaFamily (deltaTower deltaB))
    (hDelta : deltaA ≠ deltaB) :
    (deltaTower deltaA).coord 1 ≠ (deltaTower deltaB).coord 1 := by
  exact distinct_delta_towers_have_distinct_first_coordinates hDelta

theorem delta_tower_zeta_family_delta_two_iff_first_coordinate_two
    (delta : Nat) (_Z : TowerZetaFamily (deltaTower delta)) :
    (deltaTower delta).coord 1 = 2 ↔ delta = 2 :=
  delta_tower_is_delta_two_iff_first_coordinate_two delta

structure PositiveTowerFamilyBridge (Source : Type u) where
  indexOf : Source → Nat
  zetaAt : Source → Nat → Nat → Int

def PositiveTowerFamilyBridge.tower
    {Source : Type u} (B : PositiveTowerFamilyBridge Source)
    (source : Source) : TowerProfile :=
  positiveDeltaTower (B.indexOf source)

def PositiveTowerFamilyBridge.zetaFamily
    {Source : Type u} (B : PositiveTowerFamilyBridge Source)
    (source : Source) : TowerZetaFamily (B.tower source) :=
  deltaTowerZetaFamily (B.indexOf source + 1) (B.zetaAt source)

theorem positive_tower_family_bridge_first_coordinate
    {Source : Type u} (B : PositiveTowerFamilyBridge Source)
    (source : Source) :
    (B.tower source).coord 1 = B.indexOf source + 1 := by
  unfold PositiveTowerFamilyBridge.tower
  exact positive_delta_tower_first_coordinate (B.indexOf source)

theorem positive_tower_family_bridge_zeta_no_authority
    {Source : Type u} (B : PositiveTowerFamilyBridge Source)
    (source : Source) :
    (B.zetaFamily source).authorityEffect = AuthorityEffect.none := by
  unfold PositiveTowerFamilyBridge.zetaFamily
  exact delta_tower_zeta_family_no_authority
    (B.indexOf source + 1) (B.zetaAt source)

theorem positive_tower_family_bridge_distinct_indices_have_distinct_first_coordinates
    {Source : Type u} (B : PositiveTowerFamilyBridge Source)
    {sourceA sourceB : Source}
    (hIndex : B.indexOf sourceA ≠ B.indexOf sourceB) :
    (B.tower sourceA).coord 1 ≠ (B.tower sourceB).coord 1 := by
  unfold PositiveTowerFamilyBridge.tower
  exact distinct_positive_delta_towers_have_distinct_first_coordinates hIndex

theorem positive_tower_family_bridge_same_first_coordinate_forces_same_index
    {Source : Type u} (B : PositiveTowerFamilyBridge Source)
    {sourceA sourceB : Source}
    (hCoord : (B.tower sourceA).coord 1 = (B.tower sourceB).coord 1) :
    B.indexOf sourceA = B.indexOf sourceB := by
  change (positiveDeltaTower (B.indexOf sourceA)).coord 1 =
    (positiveDeltaTower (B.indexOf sourceB)).coord 1 at hCoord
  exact positive_delta_tower_family_injective_first_coordinate hCoord

theorem positive_tower_family_bridge_delta_two_iff_index_one
    {Source : Type u} (B : PositiveTowerFamilyBridge Source)
    (source : Source) :
    (B.tower source).coord 1 = 2 ↔ B.indexOf source = 1 := by
  unfold PositiveTowerFamilyBridge.tower
  exact positive_delta_tower_packet_game_index_iff_first_coordinate_two
    (B.indexOf source)

theorem positive_tower_family_bridge_same_index_has_same_first_coordinate
    {Source : Type u} (B : PositiveTowerFamilyBridge Source)
    {sourceA sourceB : Source}
    (hIndex : B.indexOf sourceA = B.indexOf sourceB) :
    (B.tower sourceA).coord 1 = (B.tower sourceB).coord 1 := by
  rw [positive_tower_family_bridge_first_coordinate B sourceA,
    positive_tower_family_bridge_first_coordinate B sourceB, hIndex]

theorem positive_tower_family_bridge_index_collision_blocks_target_decode
    {Source : Type u} {Value : Type v}
    (B : PositiveTowerFamilyBridge Source) (target : Source → Value)
    {sourceA sourceB : Source}
    (hIndex : B.indexOf sourceA = B.indexOf sourceB)
    (hTarget : target sourceA ≠ target sourceB) :
    ¬ ∃ decode : Nat → Value,
        ∀ source : Source, decode (B.indexOf source) = target source := by
  intro h
  rcases h with ⟨decode, hDecode⟩
  have hA := hDecode sourceA
  have hB := hDecode sourceB
  have hDecodeSame :
      decode (B.indexOf sourceA) = decode (B.indexOf sourceB) := by
    rw [hIndex]
  have hTargetEq : target sourceA = target sourceB := by
    rw [← hA, ← hB]
    exact hDecodeSame
  exact hTarget hTargetEq

structure PositiveTowerFiniteZetaBridge
    (Source : Type u) (Sample : Type v) where
  indexOf : Source → Nat
  zetaAt : Source → Nat → Nat → Int
  sampleOf : Source → Sample

def PositiveTowerFiniteZetaBridge.tower
    {Source : Type u} {Sample : Type v}
    (B : PositiveTowerFiniteZetaBridge Source Sample)
    (source : Source) : TowerProfile :=
  positiveDeltaTower (B.indexOf source)

def PositiveTowerFiniteZetaBridge.zetaFamily
    {Source : Type u} {Sample : Type v}
    (B : PositiveTowerFiniteZetaBridge Source Sample)
    (source : Source) : TowerZetaFamily (B.tower source) :=
  deltaTowerZetaFamily (B.indexOf source + 1) (B.zetaAt source)

def PositiveTowerFiniteZetaBridge.packet
    {Source : Type u} {Sample : Type v}
    (B : PositiveTowerFiniteZetaBridge Source Sample)
    (source : Source) : Nat × Sample :=
  (B.indexOf source, B.sampleOf source)

theorem positive_tower_finite_zeta_bridge_first_coordinate
    {Source : Type u} {Sample : Type v}
    (B : PositiveTowerFiniteZetaBridge Source Sample) (source : Source) :
    (B.tower source).coord 1 = B.indexOf source + 1 := by
  unfold PositiveTowerFiniteZetaBridge.tower
  exact positive_delta_tower_first_coordinate (B.indexOf source)

theorem positive_tower_finite_zeta_bridge_zeta_no_authority
    {Source : Type u} {Sample : Type v}
    (B : PositiveTowerFiniteZetaBridge Source Sample) (source : Source) :
    (B.zetaFamily source).authorityEffect = AuthorityEffect.none := by
  unfold PositiveTowerFiniteZetaBridge.zetaFamily
  exact delta_tower_zeta_family_no_authority
    (B.indexOf source + 1) (B.zetaAt source)

theorem positive_tower_finite_zeta_bridge_packet_eq
    {Source : Type u} {Sample : Type v}
    (B : PositiveTowerFiniteZetaBridge Source Sample)
    {sourceA sourceB : Source}
    (hIndex : B.indexOf sourceA = B.indexOf sourceB)
    (hSample : B.sampleOf sourceA = B.sampleOf sourceB) :
    B.packet sourceA = B.packet sourceB := by
  unfold PositiveTowerFiniteZetaBridge.packet
  exact Prod.ext hIndex hSample

theorem positive_tower_finite_zeta_bridge_decode_implies_packet_invariant
    {Source : Type u} {Sample : Type v} {Value : Type w}
    (B : PositiveTowerFiniteZetaBridge Source Sample)
    (target : Source → Value) (decode : Nat × Sample → Value)
    (hDecode : ∀ source : Source, decode (B.packet source) = target source)
    {sourceA sourceB : Source}
    (hIndex : B.indexOf sourceA = B.indexOf sourceB)
    (hSample : B.sampleOf sourceA = B.sampleOf sourceB) :
    target sourceA = target sourceB := by
  have hPacket :
      B.packet sourceA = B.packet sourceB :=
    positive_tower_finite_zeta_bridge_packet_eq B hIndex hSample
  rw [← hDecode sourceA, ← hDecode sourceB, hPacket]

theorem positive_tower_finite_zeta_bridge_collision_blocks_target_decode
    {Source : Type u} {Sample : Type v} {Value : Type w}
    (B : PositiveTowerFiniteZetaBridge Source Sample)
    (target : Source → Value) {sourceA sourceB : Source}
    (hIndex : B.indexOf sourceA = B.indexOf sourceB)
    (hSample : B.sampleOf sourceA = B.sampleOf sourceB)
    (hTarget : target sourceA ≠ target sourceB) :
    ¬ ∃ decode : Nat × Sample → Value,
        ∀ source : Source, decode (B.packet source) = target source := by
  intro h
  rcases h with ⟨decode, hDecode⟩
  exact hTarget
    (positive_tower_finite_zeta_bridge_decode_implies_packet_invariant
      B target decode hDecode hIndex hSample)

structure TowerFamilyBridge (Source : Type u) where
  deltaOf : Source → Nat
  zetaAt : Source → Nat → Nat → Int

def TowerFamilyBridge.tower
    {Source : Type u} (B : TowerFamilyBridge Source) (source : Source) :
    TowerProfile :=
  deltaTower (B.deltaOf source)

def TowerFamilyBridge.zetaFamily
    {Source : Type u} (B : TowerFamilyBridge Source) (source : Source) :
    TowerZetaFamily (B.tower source) :=
  deltaTowerZetaFamily (B.deltaOf source) (B.zetaAt source)

theorem tower_family_bridge_first_coordinate
    {Source : Type u} (B : TowerFamilyBridge Source) (source : Source) :
    (B.tower source).coord 1 = B.deltaOf source := by
  unfold TowerFamilyBridge.tower
  exact delta_tower_first_coordinate (B.deltaOf source)

theorem tower_family_bridge_zeta_no_authority
    {Source : Type u} (B : TowerFamilyBridge Source) (source : Source) :
    (B.zetaFamily source).authorityEffect = AuthorityEffect.none := by
  unfold TowerFamilyBridge.zetaFamily
  exact delta_tower_zeta_family_no_authority
    (B.deltaOf source) (B.zetaAt source)

theorem tower_family_bridge_distinct_deltas_have_distinct_first_coordinates
    {Source : Type u} (B : TowerFamilyBridge Source) {sourceA sourceB : Source}
    (hDelta : B.deltaOf sourceA ≠ B.deltaOf sourceB) :
    (B.tower sourceA).coord 1 ≠ (B.tower sourceB).coord 1 := by
  unfold TowerFamilyBridge.tower
  exact distinct_delta_towers_have_distinct_first_coordinates hDelta

theorem tower_family_bridge_same_first_coordinate_forces_same_delta
    {Source : Type u} (B : TowerFamilyBridge Source) {sourceA sourceB : Source}
    (hCoord : (B.tower sourceA).coord 1 = (B.tower sourceB).coord 1) :
    B.deltaOf sourceA = B.deltaOf sourceB := by
  change (deltaTower (B.deltaOf sourceA)).coord 1 =
    (deltaTower (B.deltaOf sourceB)).coord 1 at hCoord
  exact delta_tower_first_coordinate_injective hCoord

theorem tower_family_bridge_delta_two_iff_first_coordinate_two
    {Source : Type u} (B : TowerFamilyBridge Source) (source : Source) :
    (B.tower source).coord 1 = 2 ↔ B.deltaOf source = 2 := by
  unfold TowerFamilyBridge.tower
  exact delta_tower_is_delta_two_iff_first_coordinate_two (B.deltaOf source)

theorem tower_family_bridge_same_delta_has_same_first_coordinate
    {Source : Type u} (B : TowerFamilyBridge Source) {sourceA sourceB : Source}
    (hDelta : B.deltaOf sourceA = B.deltaOf sourceB) :
    (B.tower sourceA).coord 1 = (B.tower sourceB).coord 1 := by
  rw [tower_family_bridge_first_coordinate B sourceA,
    tower_family_bridge_first_coordinate B sourceB, hDelta]

theorem tower_family_bridge_delta_shadow_collision_blocks_target_decode
    {Source : Type u} {Value : Type v} (B : TowerFamilyBridge Source)
    (target : Source → Value) {sourceA sourceB : Source}
    (hDelta : B.deltaOf sourceA = B.deltaOf sourceB)
    (hTarget : target sourceA ≠ target sourceB) :
    ¬ ∃ decode : Nat → Value,
        ∀ source : Source, decode (B.deltaOf source) = target source := by
  intro h
  rcases h with ⟨decode, hDecode⟩
  have hA := hDecode sourceA
  have hB := hDecode sourceB
  have hDecodeSame :
      decode (B.deltaOf sourceA) = decode (B.deltaOf sourceB) := by
    rw [hDelta]
  have hTargetEq : target sourceA = target sourceB := by
    rw [← hA, ← hB]
    exact hDecodeSame
  exact hTarget hTargetEq

theorem tower_family_bridge_augmented_decode_implies_pair_invariant
    {Source : Type u} {Extra : Type v} {Value : Type w}
    (B : TowerFamilyBridge Source) (extra : Source → Extra)
    (target : Source → Value) (decode : Nat × Extra → Value)
    (hDecode : ∀ source : Source,
      decode (B.deltaOf source, extra source) = target source)
    {sourceA sourceB : Source}
    (hDelta : B.deltaOf sourceA = B.deltaOf sourceB)
    (hExtra : extra sourceA = extra sourceB) :
    target sourceA = target sourceB := by
  have hPair :
      (B.deltaOf sourceA, extra sourceA) =
        (B.deltaOf sourceB, extra sourceB) := by
    exact Prod.ext hDelta hExtra
  rw [← hDecode sourceA, ← hDecode sourceB, hPair]

theorem tower_family_bridge_augmented_collision_blocks_target_decode
    {Source : Type u} {Extra : Type v} {Value : Type w}
    (B : TowerFamilyBridge Source) (extra : Source → Extra)
    (target : Source → Value) {sourceA sourceB : Source}
    (hDelta : B.deltaOf sourceA = B.deltaOf sourceB)
    (hExtra : extra sourceA = extra sourceB)
    (hTarget : target sourceA ≠ target sourceB) :
    ¬ ∃ decode : Nat × Extra → Value,
        ∀ source : Source,
          decode (B.deltaOf source, extra source) = target source := by
  intro h
  rcases h with ⟨decode, hDecode⟩
  exact hTarget
    (tower_family_bridge_augmented_decode_implies_pair_invariant
      B extra target decode hDecode hDelta hExtra)

structure ContinuumSourceClaim where
  namesRiemannHypothesis : Bool
  finiteBridgePacket : Bool
  terminalizedCertifiedTheorem : Bool
  deriving Repr

def ContinuumSourceAdmissible (claim : ContinuumSourceClaim) : Prop :=
  claim.finiteBridgePacket = true ∧ claim.terminalizedCertifiedTheorem = true

def rhSourceClaimWithoutBridge : ContinuumSourceClaim :=
  { namesRiemannHypothesis := true,
    finiteBridgePacket := false,
    terminalizedCertifiedTheorem := false }

theorem rh_source_claim_alone_not_admissible :
    ¬ ContinuumSourceAdmissible rhSourceClaimWithoutBridge := by
  intro hAdmissible
  have hBridge := hAdmissible.1
  change false = true at hBridge
  cases hBridge

theorem continuum_source_admissible_requires_bridge_packet
    (claim : ContinuumSourceClaim) :
    ContinuumSourceAdmissible claim → claim.finiteBridgePacket = true := by
  intro hAdmissible
  exact hAdmissible.1

theorem continuum_source_admissible_requires_certified_terminal
    (claim : ContinuumSourceClaim) :
    ContinuumSourceAdmissible claim →
      claim.terminalizedCertifiedTheorem = true := by
  intro hAdmissible
  exact hAdmissible.2

inductive ContinuumZetaWorld where
  | riemannSource
  | alternateSource
  deriving DecidableEq, Repr

def finiteZetaShadow (_world : ContinuumZetaWorld) : Unit :=
  ()

def namesRhContinuumSource : ContinuumZetaWorld → Bool
  | ContinuumZetaWorld.riemannSource => true
  | ContinuumZetaWorld.alternateSource => false

theorem finite_zeta_shadow_forgets_continuum_source :
    ¬ ∃ F : Unit → Bool,
        ∀ world : ContinuumZetaWorld,
          F (finiteZetaShadow world) = namesRhContinuumSource world := by
  intro h
  rcases h with ⟨F, hF⟩
  have hRh := hF ContinuumZetaWorld.riemannSource
  have hAlt := hF ContinuumZetaWorld.alternateSource
  change F () = true at hRh
  change F () = false at hAlt
  rw [hRh] at hAlt
  cases hAlt

inductive TowerDeltaWorld where
  | deltaTwo
  | deltaThree
  deriving DecidableEq, Repr

def finiteTowerZetaShape (_world : TowerDeltaWorld) : Unit :=
  ()

def isDeltaTwoOutcome : TowerDeltaWorld → Bool
  | TowerDeltaWorld.deltaTwo => true
  | TowerDeltaWorld.deltaThree => false

theorem finite_zeta_shadow_forgets_delta_two_status :
    ¬ ∃ F : Unit → Bool,
        ∀ world : TowerDeltaWorld,
          F (finiteTowerZetaShape world) = isDeltaTwoOutcome world := by
  intro h
  rcases h with ⟨F, hF⟩
  have hTwo := hF TowerDeltaWorld.deltaTwo
  have hThree := hF TowerDeltaWorld.deltaThree
  change F () = true at hTwo
  change F () = false at hThree
  rw [hTwo] at hThree
  cases hThree

inductive RhNamedTowerWorld where
  | rhDeltaTwo
  | rhDeltaThree
  deriving DecidableEq, Repr

def namesRhSourceForTower (_world : RhNamedTowerWorld) : Bool := true

def rhNamedTowerIsDeltaTwo : RhNamedTowerWorld → Bool
  | RhNamedTowerWorld.rhDeltaTwo => true
  | RhNamedTowerWorld.rhDeltaThree => false

theorem rh_source_name_forgets_delta_two_status :
    ¬ ∃ F : Bool → Bool,
        ∀ world : RhNamedTowerWorld,
          F (namesRhSourceForTower world) = rhNamedTowerIsDeltaTwo world := by
  intro h
  rcases h with ⟨F, hF⟩
  have hTwo := hF RhNamedTowerWorld.rhDeltaTwo
  have hThree := hF RhNamedTowerWorld.rhDeltaThree
  change F true = true at hTwo
  change F true = false at hThree
  rw [hTwo] at hThree
  cases hThree


end SnPacketGame

end ModTowerProfiles

end SN

namespace Aleph001

/-! ### Bridges to `AnomalonCosmos.TheLibraryOfBabel.Aleph001`, Heron non-contraction witnesses, and Open Frontier `Q-01`..`Q-07` -/

section AlephBridges

/-- Bijection from `SN.SnNat.Tally` to `AnomalonCosmos.TheLibraryOfBabel.Aleph001.Tally`. -/
def toAlephTally : SN.SnNat.Tally → Tally
  | .empty => .zero
  | .extend n => .next (toAlephTally n)

/-- Bijection from `AnomalonCosmos.TheLibraryOfBabel.Aleph001.Tally` to `SN.SnNat.Tally`. -/
def ofAlephTally : Tally → SN.SnNat.Tally
  | .zero => .empty
  | .next n => .extend (ofAlephTally n)

theorem ofAlephTally_toAlephTally (n : SN.SnNat.Tally) :
    ofAlephTally (toAlephTally n) = n := by
  induction n with
  | empty => rfl
  | extend n ih => simp [toAlephTally, ofAlephTally, ih]

theorem toAlephTally_ofAlephTally (n : Tally) :
    toAlephTally (ofAlephTally n) = n := by
  induction n with
  | zero => rfl
  | next n ih => simp [toAlephTally, ofAlephTally, ih]

/-- `SN.FirstAdmission.Obstruction` is inhabited iff `Collision` holds. -/
theorem obstruction_iff_collision {H R A : Type} (rep : H → R) (need : H → A) :
    Nonempty (SN.FirstAdmission.Obstruction (SN.FirstAdmission.ReportTask.mk rep need)) ↔
      ∃ a b : H, Collision rep need a b := by
  constructor
  · rintro ⟨obs⟩
    exact ⟨obs.x, obs.y, obs.sameRep, obs.diffNeed⟩
  · rintro ⟨a, b, hRep, hNeed⟩
    exact ⟨⟨a, b, hRep, hNeed⟩⟩

private theorem balInt_eq_of_toInt {x y : SN.SnInt.BalInt}
    (h : SN.SnInt.balIntToInt x = SN.SnInt.balIntToInt y) : x = y := by
  rw [← SN.SnInt.intToBalInt_balIntToInt x, ← SN.SnInt.intToBalInt_balIntToInt y, h]

/-- Helper embedding `Int → SN.SnGaussRat.SnGaussRat` via `SN.SnInt.intToBalInt`. -/
def intRat (k : Int) : SN.SnGaussRat.SnGaussRat :=
  SN.SnGaussRat.embedGauss (SN.SnComplex.embedInt (SN.SnInt.intToBalInt k))

theorem intRat_ne_zero {k : Int} (hk : k ≠ 0) :
    SN.SnComplex.embedInt (SN.SnInt.intToBalInt k) ≠ SN.SnComplex.gZero := by
  intro h
  have h1 := congrArg (fun z => SN.SnInt.balIntToInt z.re) h
  change SN.SnInt.balIntToInt (SN.SnInt.intToBalInt k) =
      SN.SnInt.balIntToInt SN.SnInt.bZero at h1
  rw [SN.SnInt.balIntToInt_intToBalInt] at h1
  exact hk h1

/-- Exact rational non-contraction witness for `heronStep` at `x = 1/2` in `SnGaussRat`:
`|x² - 2| = 7/4 = 28/16`, whereas `|heronStep(1/2)² - 2| = |(9/4)² - 2| = 49/16 > 28/16`. -/
theorem heron_non_contraction_half :
    let x := SN.SnGaussRat.qHalf
    let fx := SN.SnGaussRat.heronStep x
    let r7_4 := SN.SnGaussRat.qMk
      (SN.SnComplex.embedInt (SN.SnInt.intToBalInt 7))
      (SN.SnComplex.embedInt (SN.SnInt.intToBalInt 4))
      (intRat_ne_zero (by omega))
    let r49_16 := SN.SnGaussRat.qMk
      (SN.SnComplex.embedInt (SN.SnInt.intToBalInt 49))
      (SN.SnComplex.embedInt (SN.SnInt.intToBalInt 16))
      (intRat_ne_zero (by omega))
    x ≠ SN.SnGaussRat.qZero ∧
    SN.SnGaussRat.qSub (SN.SnGaussRat.qMul x x) SN.SnGaussRat.qTwo = SN.SnGaussRat.qNeg r7_4 ∧
    SN.SnGaussRat.qSub (SN.SnGaussRat.qMul fx fx) SN.SnGaussRat.qTwo = r49_16 ∧
    (7 * 16 < 49 * 4) := by
  have hxNe : SN.SnGaussRat.qHalf ≠ SN.SnGaussRat.qZero := by
    intro h
    have hmul := congrArg (fun u => SN.SnGaussRat.qMul SN.SnGaussRat.qTwo u) h
    rw [SN.SnGaussRat.snGaussRat_resolves_half, SN.SnGaussRat.qMul_zero_right] at hmul
    exact SN.SnGaussRat.gOne_ne_gZero (by
      have h' : SN.SnGaussRat.embedGauss SN.SnComplex.gOne =
          SN.SnGaussRat.embedGauss SN.SnComplex.gZero := hmul
      exact SN.SnGaussRat.embedGauss_inj h')
  have hInvHalf : SN.SnGaussRat.qInv SN.SnGaussRat.qHalf = SN.SnGaussRat.qTwo := by
    have h1 : SN.SnGaussRat.qInv SN.SnGaussRat.qHalf =
        SN.SnGaussRat.qMul (SN.SnGaussRat.qInv SN.SnGaussRat.qHalf) SN.SnGaussRat.qOne :=
      (SN.SnGaussRat.qMul_one_right _).symm
    rw [h1, ← SN.SnGaussRat.snGaussRat_resolves_half, ← SN.SnGaussRat.qMul_assoc,
        SN.SnGaussRat.qMul_comm (SN.SnGaussRat.qInv SN.SnGaussRat.qHalf) SN.SnGaussRat.qTwo,
        SN.SnGaussRat.qMul_assoc, SN.SnGaussRat.qMul_inv_left _ hxNe,
        SN.SnGaussRat.qMul_one_right]
  have hQuad : SN.SnGaussRat.qSub (SN.SnGaussRat.qMul SN.SnGaussRat.qHalf SN.SnGaussRat.qHalf)
      SN.SnGaussRat.qTwo =
      SN.SnGaussRat.qNeg (SN.SnGaussRat.qMk (SN.SnComplex.embedInt (SN.SnInt.intToBalInt 7))
        (SN.SnComplex.embedInt (SN.SnInt.intToBalInt 4)) (intRat_ne_zero (by omega))) := by
    dsimp only [SN.SnGaussRat.qHalf, SN.SnGaussRat.qTwo, SN.SnGaussRat.qNeg, SN.SnGaussRat.qSub]
    apply SN.SnGaussRat.qMk_sound
    apply SN.SnComplex.snGauss_ext
    · apply balInt_eq_of_toInt
      simp [SN.SnComplex.gMul, SN.SnComplex.gAdd, SN.SnComplex.gNeg, SN.SnComplex.bSub,
        SN.SnComplex.embedInt, SN.SnInt.bTwo,
        SN.SnInt.balIntToInt_add, SN.SnInt.balIntToInt_neg, SN.SnInt.balIntToInt_mul,
        SN.SnInt.balIntToInt_intToBalInt]
      rfl
    · apply balInt_eq_of_toInt
      simp [SN.SnComplex.gMul, SN.SnComplex.gAdd, SN.SnComplex.gNeg, SN.SnComplex.bSub,
        SN.SnComplex.embedInt, SN.SnInt.bTwo,
        SN.SnInt.balIntToInt_add, SN.SnInt.balIntToInt_neg, SN.SnInt.balIntToInt_mul,
        SN.SnInt.balIntToInt_intToBalInt]
      rfl
  have hFxEq : SN.SnGaussRat.heronStep SN.SnGaussRat.qHalf =
      SN.SnGaussRat.qMk (SN.SnComplex.embedInt (SN.SnInt.intToBalInt 9))
        (SN.SnComplex.embedInt (SN.SnInt.intToBalInt 4)) (intRat_ne_zero (by omega)) := by
    dsimp only [SN.SnGaussRat.heronStep, SN.SnGaussRat.qDiv]
    rw [hInvHalf]
    dsimp only [SN.SnGaussRat.qHalf, SN.SnGaussRat.qTwo]
    apply SN.SnGaussRat.qMk_sound
    apply SN.SnComplex.snGauss_ext
    · apply balInt_eq_of_toInt
      simp [SN.SnComplex.gMul, SN.SnComplex.gAdd, SN.SnComplex.bSub, SN.SnComplex.embedInt,
        SN.SnInt.bTwo, SN.SnInt.balIntToInt_add, SN.SnInt.balIntToInt_neg,
        SN.SnInt.balIntToInt_mul, SN.SnInt.balIntToInt_intToBalInt]
      rfl
    · apply balInt_eq_of_toInt
      simp [SN.SnComplex.gMul, SN.SnComplex.gAdd, SN.SnComplex.bSub, SN.SnComplex.embedInt,
        SN.SnInt.bTwo, SN.SnInt.balIntToInt_add, SN.SnInt.balIntToInt_neg,
        SN.SnInt.balIntToInt_mul, SN.SnInt.balIntToInt_intToBalInt]
      rfl
  have hHeronQuad : SN.SnGaussRat.qSub
      (SN.SnGaussRat.qMul (SN.SnGaussRat.heronStep SN.SnGaussRat.qHalf)
        (SN.SnGaussRat.heronStep SN.SnGaussRat.qHalf))
      SN.SnGaussRat.qTwo =
      SN.SnGaussRat.qMk (SN.SnComplex.embedInt (SN.SnInt.intToBalInt 49))
        (SN.SnComplex.embedInt (SN.SnInt.intToBalInt 16)) (intRat_ne_zero (by omega)) := by
    rw [hFxEq]
    dsimp only [SN.SnGaussRat.qSub, SN.SnGaussRat.qTwo, SN.SnGaussRat.qNeg]
    apply SN.SnGaussRat.qMk_sound
    apply SN.SnComplex.snGauss_ext
    · apply balInt_eq_of_toInt
      simp [SN.SnComplex.gMul, SN.SnComplex.gAdd, SN.SnComplex.gNeg, SN.SnComplex.bSub,
        SN.SnComplex.embedInt, SN.SnInt.bTwo,
        SN.SnInt.balIntToInt_add, SN.SnInt.balIntToInt_neg, SN.SnInt.balIntToInt_mul,
        SN.SnInt.balIntToInt_intToBalInt]
      rfl
    · apply balInt_eq_of_toInt
      simp [SN.SnComplex.gMul, SN.SnComplex.gAdd, SN.SnComplex.gNeg, SN.SnComplex.bSub,
        SN.SnComplex.embedInt, SN.SnInt.bTwo,
        SN.SnInt.balIntToInt_add, SN.SnInt.balIntToInt_neg, SN.SnInt.balIntToInt_mul,
        SN.SnInt.balIntToInt_intToBalInt]
      rfl
  refine ⟨hxNe, hQuad, hHeronQuad, by decide⟩

/-- Exact integer residual check for `x = 1/10`: `|x² - 2| = 199/100 < 39601/400 = |heronStep(1/10)² - 2|`. -/
theorem heron_non_contraction_one_tenth_nat :
    let xNum := 1
    let xDen := 10
    let hxNum := xNum * xNum + 2 * xDen * xDen
    let hxDen := 2 * xNum * xDen
    (hxNum = 201 ∧ hxDen = 20) ∧
    (2 * xDen * xDen - xNum * xNum = 199) ∧
    (hxNum * hxNum - 2 * hxDen * hxDen = 39601) ∧
    (199 * 4 < 39601) := by
  decide

/-- Typed open-frontier ledger for `ANA-001-SN` (`Q-01`..`Q-07`), explicitly marked open. -/
inductive OpenFrontierId where
  | q01_initialTransition
  | q02_repairTransport
  | q03_evolvingTower
  | q04_rivalLowerBounds
  | q05_constructiveInverse
  | q06_realizedQuotient
  | q07_analyticCompletion
  deriving DecidableEq, Repr

structure OpenFrontierEntry where
  id : OpenFrontierId
  settledInCore : Bool
  deriving DecidableEq, Repr

def ana001OpenFrontier : List OpenFrontierEntry :=
  [ ⟨.q01_initialTransition, false⟩
  , ⟨.q02_repairTransport, false⟩
  , ⟨.q03_evolvingTower, false⟩
  , ⟨.q04_rivalLowerBounds, false⟩
  , ⟨.q05_constructiveInverse, false⟩
  , ⟨.q06_realizedQuotient, false⟩
  , ⟨.q07_analyticCompletion, false⟩ ]

theorem ana001_open_frontier_none_claimed_settled :
    ana001OpenFrontier.all (fun e => !e.settledInCore) = true := by
  decide

end AlephBridges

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

/-! ## 5. Terms and the learner -/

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

section Learner

variable {H A : Type} [DecidableEq A]

/-- A mistake of the learner: a witnessed collision of its report with the need. -/
def Mistake (T : Terms H A) (σ : Aleph H) (a b : H) : Prop :=
  Collision σ.report T.need a b

instance instDecidableMistake (T : Terms H A) (σ : Aleph H) (a b : H) :
    Decidable (Mistake T σ a b) :=
  inferInstanceAs (Decidable (σ.report a = σ.report b ∧ T.need a ≠ T.need b))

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
def live (T : Terms H A) : Aleph H → List (H × H) → Aleph H
  | σ, [] => σ
  | σ, e :: es => live T (learn T σ e) es

theorem live_nil (T : Terms H A) (σ : Aleph H) : live T σ [] = σ := rfl

theorem learn_confirmation (T : Terms H A) (σ : Aleph H) (e : H × H)
    (h : ¬ Mistake T σ e.1 e.2) : learn T σ e = σ := by
  unfold learn
  rw [if_neg h]

theorem learn_mistake (T : Terms H A) (σ : Aleph H) (e : H × H)
    (h : Mistake T σ e.1 e.2) :
    learn T σ e = retain e (addStructure (T.lesson e.1 e.2) σ) := by
  unfold learn
  rw [if_pos h]

/-- Every step is either nothing, or rule 2 (add the lesson, retain the
witness) followed by rule 1 (the witnessed collision is gone). -/
theorem learn_two_rules (T : Terms H A) (σ : Aleph H) (e : H × H) :
    learn T σ e = σ ∨
      (Mistake T σ e.1 e.2 ∧
        learn T σ e = retain e (addStructure (T.lesson e.1 e.2) σ) ∧
        ¬ Mistake T (learn T σ e) e.1 e.2) := by
  by_cases hm : Mistake T σ e.1 e.2
  · refine Or.inr ⟨hm, learn_mistake T σ e hm, ?_⟩
    rw [learn_mistake T σ e hm]
    exact addStructure_separating_removes T _ σ (T.separates e.1 e.2 hm.2)
  · exact Or.inl (learn_confirmation T σ e hm)

/-- The rules one learning step enacts, in order: add the lesson, retain the
witness (both rule 2), and the witnessed collision is gone (rule 1). A
confirmation enacts none. -/
def steps (T : Terms H A) (σ : Aleph H) (e : H × H) : List Rule :=
  if Mistake T σ e.1 e.2 then [.addStructure, .addStructure, .removeObstruction] else []

/-- After a step, the encountered pair is not a mistake. -/
theorem learn_resolves (T : Terms H A) (σ : Aleph H) (e : H × H) :
    ¬ Mistake T (learn T σ e) e.1 e.2 := by
  rcases learn_two_rules T σ e with h | ⟨_, _, h⟩
  · by_cases hm : Mistake T σ e.1 e.2
    · rw [learn_mistake T σ e hm]
      exact addStructure_separating_removes T _ σ (T.separates e.1 e.2 hm.2)
    · rw [h]; exact hm
  · exact h

/-- No label, no change. -/
theorem steps_nil_noop (T : Terms H A) (σ : Aleph H) (e : H × H)
    (h : steps T σ e = []) : learn T σ e = σ := by
  by_cases hm : Mistake T σ e.1 e.2
  · unfold steps at h
    rw [if_pos hm] at h
    cases h
  · exact learn_confirmation T σ e hm

/-- The `addStructure` label is present exactly when one feature and one
ledger entry are added. -/
theorem steps_add_iff (T : Terms H A) (σ : Aleph H) (e : H × H) :
    Rule.addStructure ∈ steps T σ e ↔
      ((learn T σ e).features.length = σ.features.length + 1 ∧
        (learn T σ e).ledger.length = σ.ledger.length + 1) := by
  unfold steps
  by_cases hm : Mistake T σ e.1 e.2
  · rw [if_pos hm, learn_mistake T σ e hm]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => by decide⟩
  · rw [if_neg hm, learn_confirmation T σ e hm]
    exact ⟨(fun h => nomatch h), fun h => absurd h.1 (by omega)⟩

/-- The `removeObstruction` label is present exactly when the encountered pair
was a collision before the step and is not one after it. -/
theorem steps_remove_iff (T : Terms H A) (σ : Aleph H) (e : H × H) :
    Rule.removeObstruction ∈ steps T σ e ↔
      (Mistake T σ e.1 e.2 ∧ ¬ Mistake T (learn T σ e) e.1 e.2) := by
  unfold steps
  by_cases hm : Mistake T σ e.1 e.2
  · rw [if_pos hm]
    exact ⟨fun _ => ⟨hm, learn_resolves T σ e⟩, fun _ => by decide⟩
  · rw [if_neg hm]
    exact ⟨(fun h => nomatch h), fun h => absurd h.1 hm⟩

/-- A step never creates a mistake. -/
theorem learn_no_new_mistake (T : Terms H A) (σ : Aleph H) (e : H × H) {x y : H}
    (h : Mistake T (learn T σ e) x y) : Mistake T σ x y := by
  by_cases hm : Mistake T σ e.1 e.2
  · rw [learn_mistake T σ e hm] at h
    exact addStructure_no_new_collision T _ σ h
  · rw [learn_confirmation T σ e hm] at h
    exact h

theorem live_no_new_mistake (T : Terms H A) (es : List (H × H)) :
    ∀ (σ : Aleph H) {x y : H}, Mistake T (live T σ es) x y → Mistake T σ x y := by
  induction es with
  | nil => intro σ _ _ h; exact h
  | cons e es ih =>
    intro σ _ _ h
    exact learn_no_new_mistake T σ e (ih (learn T σ e) h)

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
  by_cases hm : Mistake T σ e.1 e.2
  · rw [learn_mistake T σ e hm]
    show T.lesson e.1 e.2 :: σ.features = (e :: σ.ledger).map (fun e => T.lesson e.1 e.2)
    rw [List.map_cons, h]
  · rw [learn_confirmation T σ e hm]
    exact h

theorem live_selfProduced (T : Terms H A) (es : List (H × H)) :
    ∀ {σ : Aleph H}, SelfProduced T σ → SelfProduced T (live T σ es) := by
  induction es with
  | nil => intro _ h; exact h
  | cons e es ih => intro σ h; exact ih (learn_selfProduced T h e)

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
  by_cases hm : Mistake T σ e.1 e.2
  · intro d hd
    have hd' : d ∈ e :: σ.ledger := by
      rw [learn_mistake T σ e hm] at hd; exact hd
    cases hd' with
    | head => exact ⟨hm.2, learn_resolves T σ e⟩
    | tail _ hold =>
      exact ⟨(h d hold).1, fun hl => (h d hold).2 (learn_no_new_mistake T σ e hl)⟩
  · rw [learn_confirmation T σ e hm]
    exact h

theorem live_ledgerSound (T : Terms H A) (es : List (H × H)) :
    ∀ {σ : Aleph H}, LedgerSound T σ → LedgerSound T (live T σ es) := by
  induction es with
  | nil => intro _ h; exact h
  | cons e es ih => intro σ h; exact ih (learn_ledgerSound T h e)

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
  by_cases hm : Mistake T σ e.1 e.2
  · rw [if_pos hm, learn_mistake T σ e hm]; rfl
  · rw [if_neg hm, learn_confirmation T σ e hm]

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

theorem byNeed_ledger_nodup (need : H → A) (es : List (H × H)) :
    ((live (Terms.byNeed need) bare es).ledger.map (fun e => need e.1)).Nodup := by
  suffices key : ∀ (σ : Aleph H), SelfProduced (Terms.byNeed need) σ →
      (σ.ledger.map (fun e => need e.1)).Nodup →
      ((live (Terms.byNeed need) σ es).ledger.map (fun e => need e.1)).Nodup from
    key bare (bare_selfProduced _) List.nodup_nil
  induction es with
  | nil => intro _ _ h; exact h
  | cons d es ih =>
    intro σ hσ hn
    apply ih (learn (Terms.byNeed need) σ d) (learn_selfProduced _ hσ d)
    by_cases hm : Mistake (Terms.byNeed need) σ d.1 d.2
    · rw [learn_mistake _ σ d hm]
      show ((d :: σ.ledger).map (fun e => need e.1)).Nodup
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hn⟩
      intro hmem
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
      exact byNeed_no_repeat_class need hσ hm e he heq.symm
    · rw [learn_confirmation _ σ d hm]
      exact hn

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

variable [DecidableEq A]

/-- Active obstruction count on a finite listing (compare the active count
`activeObstructions` versus the cumulative ledger `cumulativeHistory` in
`ANA-001-SN/lean4/SnCarrier.lean`). -/
def obstructions (T : Terms H A) (W : List H) (σ : Aleph H) : Nat :=
  ((pairsWith W W).filter (fun e => decide (Mistake T σ e.1 e.2))).length

theorem obstructions_learn_le (T : Terms H A) (W : List H) (σ : Aleph H) (e : H × H) :
    obstructions T W (learn T σ e) ≤ obstructions T W σ :=
  filter_length_le _ _ _ (fun _ _ hq =>
    decide_eq_true (learn_no_new_mistake T σ e (of_decide_eq_true hq)))

theorem obstructions_learn_lt (T : Terms H A) (W : List H) (σ : Aleph H) (e : H × H)
    (hW : e.1 ∈ W ∧ e.2 ∈ W) (hm : Mistake T σ e.1 e.2) :
    obstructions T W (learn T σ e) < obstructions T W σ :=
  filter_length_lt _ _ _
    (fun _ _ hq => decide_eq_true (learn_no_new_mistake T σ e (of_decide_eq_true hq)))
    ⟨e, mem_pairsWith hW.1 hW.2, decide_eq_true hm, decide_eq_false (learn_resolves T σ e)⟩

/-- Ledger length plus active obstructions does not increase in one step. -/
theorem learn_potential (T : Terms H A) (W : List H) (σ : Aleph H) (e : H × H)
    (hW : e.1 ∈ W ∧ e.2 ∈ W) :
    (learn T σ e).ledger.length + obstructions T W (learn T σ e) ≤
      σ.ledger.length + obstructions T W σ := by
  by_cases hm : Mistake T σ e.1 e.2
  · have hlt := obstructions_learn_lt T W σ e hW hm
    have hl : (learn T σ e).ledger.length = σ.ledger.length + 1 := by
      rw [learn_mistake T σ e hm]; rfl
    omega
  · rw [learn_confirmation T σ e hm]
    exact Nat.le_refl _

theorem live_potential (T : Terms H A) (W : List H) (es : List (H × H))
    (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    ∀ σ : Aleph H, (live T σ es).ledger.length + obstructions T W (live T σ es) ≤
      σ.ledger.length + obstructions T W σ := by
  induction es with
  | nil => intro σ; exact Nat.le_refl _
  | cons e es ih =>
    intro σ
    have h1 := learn_potential T W σ e (hes e (List.Mem.head es))
    have h2 := ih (fun d hd => hes d (List.mem_cons_of_mem e hd)) (learn T σ e)
    exact Nat.le_trans h2 h1

/-- The mistake budget: the learner retains at most as many mistakes as there
were obstructions at `<>`. -/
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
  refine ⟨?_, learn_resolves T σ e⟩
  unfold obstructions
  exact length_pos_of_mem_filter (fun d => decide (Mistake T σ d.1 d.2))
    (mem_pairsWith hW.1 hW.2) (decide_eq_true hm)

/-- A complete curriculum leaves a learner whose report decodes the need. -/
theorem complete_curriculum_decodes (T : Terms H A) (W : List H) (hW : ∀ h, h ∈ W)
    (fallback : A) (es : List (H × H)) (hes : ∀ a b, (a, b) ∈ es) (σ : Aleph H) :
    ∃ decode : List Bool → A, ∀ x, decode ((live T σ es).report x) = T.need x :=
  (decoder_iff_no_collision W hW _ T.need fallback).mpr
    (fun a b => live_resolves T es σ (a, b) (hes a b))

/-! ## 7. The acting learner: answers, wrong answers, and practice -/

/-- The learner consults its memory: the first listed occasion with the same report. -/
def consult (W : List H) (σ : Aleph H) (x : H) : Option H :=
  W.find? (fun y => decide (σ.report y = σ.report x))

/-- Its answer, read off the consulted occasion. `none` is a typed refusal. -/
def answer (T : Terms H A) (W : List H) (σ : Aleph H) (x : H) : Option A :=
  (consult W σ x).map T.need

/-- Act on an occasion: when corrected, learn from the pair (consulted, actual). -/
def act (T : Terms H A) (W : List H) (σ : Aleph H) (x : H) : Aleph H :=
  match consult W σ x with
  | some h => learn T σ (h, x)
  | none => σ

theorem consult_some (W : List H) (σ : Aleph H) {x : H} (hx : x ∈ W) :
    ∃ h, consult W σ x = some h := by
  unfold consult
  cases hf : W.find? (fun y => decide (σ.report y = σ.report x)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (decide_eq_true rfl) (hf x hx)
  | some h => exact ⟨h, rfl⟩

theorem consult_spec {W : List H} {σ : Aleph H} {x h : H} (hc : consult W σ x = some h) :
    σ.report h = σ.report x ∧ h ∈ W :=
  ⟨of_decide_eq_true (List.find?_some (p := fun y => decide (σ.report y = σ.report x)) hc),
    List.mem_of_find?_eq_some hc⟩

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
  have hpos := length_pos_of_mem_filter (fun e => decide (Mistake T σ e.1 e.2))
    (mem_pairsWith (consult_spec hc).2 hx) (decide_eq_true hm)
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

/-- Mistake-bounded practice: the learner gives at most as many wrong answers
as there were obstructions when practice began. -/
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

/-- The record of what was checked against the terms. -/
structure Receipt where
  occasions : Nat
  wrongAnswers : Nat
  mistakesRetained : Nat
  obstructionsBefore : Nat
  obstructionsAfter : Nat
  deriving DecidableEq, Repr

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
  mem.find? (fun m => decide (σ.report m.1 = σ.report x))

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
  ⟨List.mem_of_find?_eq_some h,
    of_decide_eq_true
      (List.find?_some (p := fun m : H × A => decide (σ.report m.1 = σ.report x)) h)⟩

theorem recall_none {σ : Aleph H} {mem : List (H × A)} {x : H}
    (h : recall σ mem x = none) : ∀ m ∈ mem, σ.report m.1 ≠ σ.report x := by
  intro m hm he
  unfold recall at h
  rw [List.find?_eq_none] at h
  exact h m hm (decide_eq_true he)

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
def drill (T : Terms H A) : Agent H A → List H → Agent H A
  | s, [] => s
  | s, x :: xs => drill T (meet T s x) xs

def drillWrongs (T : Terms H A) : Agent H A → List H → Nat
  | _, [] => 0
  | s, x :: xs => wrongAt T s x + drillWrongs T (meet T s x) xs

def drillRefusals (T : Terms H A) : Agent H A → List H → Nat
  | _, [] => 0
  | s, x :: xs => refusedAt s x + drillRefusals T (meet T s x) xs

/-- Mistake-bounded practice from memory: the ledger grows by exactly the
number of wrong replies, and wrong replies plus remaining obstructions never
exceed the obstructions present when practice began. -/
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
listed pairs is kept along practice from memory. -/
theorem drill_preserves (T : Terms H A) (W : List H) (P : Aleph H → Prop)
    (hP : ∀ σ e, e.1 ∈ W → e.2 ∈ W → P σ → P (learn T σ e))
    (xs : List H) (hxs : ∀ x ∈ xs, x ∈ W) :
    ∀ s : Agent H A, MemSound T W s.memory → P s.self → P (drill T s xs).self := by
  induction xs with
  | nil => intro s _ h; exact h
  | cons x xs ih =>
    intro s hs h
    have hx : x ∈ W := hxs x (List.Mem.head xs)
    apply ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)) (meet T s x) (meet_step T W s hs hx).1
    rcases meet_cases T W s x hs with ⟨_, he⟩ | ⟨_, he⟩ | ⟨m, _, _, hmW, _, he⟩
    · rw [he]; exact h
    · rw [he]; exact h
    · rw [he]; exact hP s.self (m.1, x) hmW hx h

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
  by_cases hm : Mistake (Terms.byNeed need) σ e.1 e.2
  · have hs' := learn_selfProduced (Terms.byNeed need) hs e
    rw [learn_mistake (Terms.byNeed need) σ e hm] at hs' ⊢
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
  · rw [learn_confirmation (Terms.byNeed need) σ e hm]
    exact ⟨hs, hn, hw, hy⟩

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
    ∀ σ : Aleph H, ClassInv need W σ → ClassInv need W (live (Terms.byNeed need) σ es) := by
  induction es with
  | nil => intro _ h; exact h
  | cons e es ih =>
    intro σ h
    have he := hes e (List.Mem.head es)
    exact ih (fun d hd => hes d (List.mem_cons_of_mem e hd)) _
      (classInv_learn need W h e he.1 he.2)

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

/-! ## 11. A pool learner without the `cover` row

The learner takes a need and a supplied pool and no separation term. On a
witnessed collision it adds the first separating pool feature if there is one;
otherwise it emits the typed refusal `PoolVerdict.refused`, retains the pair
as a residual obstruction, and continues with the next encounter. -/

section PoolResidual

variable {H A : Type} [DecidableEq A]

instance instDecidableCollision {R : Type} [DecidableEq R] (report : H → R) (need : H → A)
    (a b : H) : Decidable (Collision report need a b) :=
  inferInstanceAs (Decidable (report a = report b ∧ need a ≠ need b))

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

/-- Active collisions of the pool learner on a finite listing. -/
def gaps (need : H → A) (W : List H) (σ : PoolAleph H) : Nat :=
  ((pairsWith W W).filter (fun e => decide (Collision σ.self.report need e.1 e.2))).length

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

def poolLive (need : H → A) (pool : List (H → Bool)) : PoolAleph H → List (H × H) → PoolAleph H
  | σ, [] => σ
  | σ, e :: es => poolLive need pool (poolLearn need pool σ e) es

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
      Collision σ.self.report need x y := by
  induction es with
  | nil => intro σ _ _ h; exact h
  | cons e es ih =>
    intro σ _ _ h
    exact poolLearn_no_new_collision need pool σ e (ih (poolLearn need pool σ e) h)

theorem poolLive_residual_mono (need : H → A) (pool : List (H → Bool)) (es : List (H × H)) :
    ∀ (σ : PoolAleph H) {r : H × H}, r ∈ σ.residual → r ∈ (poolLive need pool σ es).residual := by
  induction es with
  | nil => intro σ _ h; exact h
  | cons e es ih =>
    intro σ _ h
    exact ih (poolLearn need pool σ e) (poolLearn_residual_mono need pool σ e h)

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
    ∀ σ : PoolAleph H, PoolSound need pool W σ → PoolSound need pool W (poolLive need pool σ es) := by
  induction es with
  | nil => intro _ h; exact h
  | cons e es ih =>
    intro σ h
    have he := hes e (List.Mem.head es)
    exact ih (fun d hd => hes d (List.mem_cons_of_mem e hd)) _
      (poolLearn_sound need pool W h e he.1 he.2)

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
  · have hlt : gaps need W (poolLearn need pool σ e) < gaps need W σ := by
      unfold gaps
      exact filter_length_lt _ _ _
        (fun _ _ hq => decide_eq_true
          (poolLearn_no_new_collision need pool σ e (of_decide_eq_true hq)))
        ⟨e, mem_pairsWith hW.1 hW.2, decide_eq_true hc,
          decide_eq_false (poolLearn_resolves need pool σ e ⟨f, hfp, hf⟩)⟩
    rw [he] at hlt ⊢
    show σ.self.ledger.length + 1 + _ ≤ _
    omega
  · have hg : gaps need W (addResidual σ e) = gaps need W σ := by
      unfold gaps
      rw [addResidual_self]
    rw [he, hg, addResidual_self] <;> exact Nat.le_refl _

theorem poolLive_potential (need : H → A) (pool : List (H → Bool)) (W : List H)
    (es : List (H × H)) (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    ∀ σ : PoolAleph H, (poolLive need pool σ es).self.ledger.length +
        gaps need W (poolLive need pool σ es) ≤ σ.self.ledger.length + gaps need W σ := by
  induction es with
  | nil => intro σ; exact Nat.le_refl _
  | cons e es ih =>
    intro σ
    have h1 := poolLearn_potential need pool W σ e (hes e (List.Mem.head es))
    have h2 := ih (fun d hd => hes d (List.mem_cons_of_mem e hd)) (poolLearn need pool σ e)
    exact Nat.le_trans h2 h1

/-- Budget without `cover`: resolved mistakes plus retained residuals are at
most the collisions present at `<>`. -/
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
      by_cases hc : Collision σ.report need e.1 e.2
      · obtain ⟨f, hf⟩ := firstSeparator_exists (cover e.1 e.2 hc.2)
        rw [learn_mistake (Terms.ofPool need pool cover) σ e hc]
        unfold poolLearn
        rw [if_pos hc]
        show _ = (⟨retain e (addStructure (poolLesson pool e.1 e.2) σ), r⟩ : PoolAleph H)
        unfold poolLesson
        rw [hf]
      · rw [learn_confirmation (Terms.ofPool need pool cover) σ e hc]
        unfold poolLearn
        rw [if_neg hc]
    show poolLive need pool (poolLearn need pool ⟨σ, r⟩ e) es = _
    rw [step]
    exact ih _ r

end PoolResidual

/-! ## 11A. Native pool-length bounds for `Terms.ofPool`, `poolLive`, and `drill`

Constructive (`Init`-only, zero `Classical.choice`) bound showing that every resolved
mistake consumes a distinct index in `pool`, so `ledger.length ≤ pool.length`. -/

section PoolLedgerBounds

/-- Index of the first feature in `pool` separating `a` from `b`. -/
def firstSepIdx {H : Type} : List (H → Bool) → H → H → Option Nat
  | [], _, _ => none
  | f :: fs, a, b => if f a != f b then some 0 else (firstSepIdx fs a b).map Nat.succ

theorem firstSeparator_eq_some_idx {H : Type} {pool : List (H → Bool)} {a b : H} {f : H → Bool}
    (h : firstSeparator pool a b = some f) :
    ∃ k : Nat, firstSepIdx pool a b = some k ∧ k < pool.length ∧
      ∀ c d : H, f c = f d → firstSepIdx pool c d ≠ some k := by
  induction pool with
  | nil =>
    unfold firstSeparator at h
    cases h
  | cons g gs ih =>
    cases hgab : (g a != g b) with
    | true =>
      have hg : g = f := by
        unfold firstSeparator at h
        change (match (g a != g b) with | true => some g | false => gs.find? (fun p => p a != p b)) = some f at h
        rw [hgab] at h
        exact Option.some.inj h
      subst hg
      refine ⟨0, ?_, Nat.succ_pos _, ?_⟩
      · unfold firstSepIdx
        rw [hgab]
        rfl
      · intro c d hcd heq
        have hgcd : (g c != g d) = false := bne_eq_false_iff_eq.mpr hcd
        unfold firstSepIdx at heq
        rw [hgcd] at heq
        cases hsub : firstSepIdx gs c d with
        | none => rw [hsub] at heq; cases heq
        | some j => rw [hsub] at heq; cases heq
    | false =>
      have hsub : firstSeparator gs a b = some f := by
        unfold firstSeparator at h ⊢
        change (match (g a != g b) with | true => some g | false => gs.find? (fun p => p a != p b)) = some f at h
        rw [hgab] at h
        exact h
      obtain ⟨k, hk, hlt, hne⟩ := ih hsub
      refine ⟨k + 1, ?_, Nat.succ_lt_succ hlt, ?_⟩
      · unfold firstSepIdx
        rw [hgab, hk]
        rfl
      · intro c d hcd heq
        unfold firstSepIdx at heq
        cases hgcd : (g c != g d) with
        | true =>
          rw [hgcd] at heq
          cases heq
        | false =>
          rw [hgcd] at heq
          cases hrec : firstSepIdx gs c d with
          | none => rw [hrec] at heq; cases heq
          | some k' =>
            rw [hrec] at heq
            have hk' : k' + 1 = k + 1 := Option.some.inj heq
            have hkEq : k' = k := Nat.succ.inj hk'
            subst hkEq
            exact hne c d hcd hrec

/-- Invariant tracking the distinct `pool` indices consumed by retained ledger pairs. -/
def PoolIdxInv {H : Type} (pool : List (H → Bool)) (σ : Aleph H) : Prop :=
  ∃ idxs : List Nat,
    idxs.length = σ.ledger.length ∧
    idxs.Nodup ∧
    (∀ k ∈ idxs, k < pool.length) ∧
    (∀ k ∈ idxs, ∀ c d : H, σ.report c = σ.report d → firstSepIdx pool c d ≠ some k)

theorem poolIdxInv_bare {H : Type} (pool : List (H → Bool)) :
    PoolIdxInv pool (bare : Aleph H) :=
  ⟨[], rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem poolIdxInv_step {H : Type} (pool : List (H → Bool)) {σ : Aleph H}
    (hInv : PoolIdxInv pool σ) (e : H × H) (hRep : σ.report e.1 = σ.report e.2)
    {f : H → Bool} (hf : firstSeparator pool e.1 e.2 = some f) :
    PoolIdxInv pool (retain e (addStructure f σ)) := by
  obtain ⟨idxs, hlen, hnd, hlt, hno⟩ := hInv
  obtain ⟨k, hk, hkLt, hne⟩ := firstSeparator_eq_some_idx hf
  have hkNotMem : k ∉ idxs := fun hmem => hno k hmem e.1 e.2 hRep hk
  refine ⟨k :: idxs, ?_, List.nodup_cons.mpr ⟨hkNotMem, hnd⟩, ?_, ?_⟩
  · show idxs.length + 1 = σ.ledger.length + 1
    rw [hlen]
  · intro m hm
    cases hm with
    | head => exact hkLt
    | tail _ h' => exact hlt m h'
  · intro m hm c d hcd
    have hcd' : f c = f d ∧ σ.report c = σ.report d := by
      change readout (f :: σ.features) c = readout (f :: σ.features) d at hcd
      rw [readout_cons, readout_cons] at hcd
      have hinj := List.cons.inj hcd
      exact ⟨hinj.1, hinj.2⟩
    cases hm with
    | head => exact hne c d hcd'.1
    | tail _ h' => exact hno m h' c d hcd'.2

theorem poolIdxInv_learn_ofPool {H A : Type} [DecidableEq A]
    (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (σ : Aleph H) (e : H × H) (hInv : PoolIdxInv pool σ) :
    PoolIdxInv pool (learn (Terms.ofPool need pool cover) σ e) := by
  by_cases hm : Mistake (Terms.ofPool need pool cover) σ e.1 e.2
  · rw [learn_mistake (Terms.ofPool need pool cover) σ e hm]
    obtain ⟨f, hf⟩ := firstSeparator_exists (cover e.1 e.2 hm.2)
    have hlesson : (Terms.ofPool need pool cover).lesson e.1 e.2 = f := by
      show poolLesson pool e.1 e.2 = f
      unfold poolLesson
      rw [hf]
    rw [hlesson]
    exact poolIdxInv_step pool hInv e hm.1 hf
  · rw [learn_confirmation (Terms.ofPool need pool cover) σ e hm]
    exact hInv

theorem poolIdxInv_live_ofPool {H A : Type} [DecidableEq A]
    (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (es : List (H × H)) :
    ∀ σ : Aleph H, PoolIdxInv pool σ →
      PoolIdxInv pool (live (Terms.ofPool need pool cover) σ es) := by
  induction es with
  | nil => intro _ h; exact h
  | cons e es ih =>
    intro σ h
    exact ih _ (poolIdxInv_learn_ofPool need pool cover σ e h)

theorem poolIdxInv_poolLearn {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H) (e : H × H)
    (hInv : PoolIdxInv pool σ.self) :
    PoolIdxInv pool (poolLearn need pool σ e).self := by
  unfold poolLearn
  by_cases hc : Collision σ.self.report need e.1 e.2
  · simp only [if_pos hc]
    cases hf : firstSeparator pool e.1 e.2 with
    | some f => exact poolIdxInv_step pool hInv e hc.1 hf
    | none => rw [addResidual_self]; exact hInv
  · simp only [if_neg hc]
    exact hInv

theorem poolIdxInv_poolLive {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool)) (es : List (H × H)) :
    ∀ σ : PoolAleph H, PoolIdxInv pool σ.self →
      PoolIdxInv pool (poolLive need pool σ es).self := by
  induction es with
  | nil => intro _ h; exact h
  | cons e es ih =>
    intro σ h
    exact ih _ (poolIdxInv_poolLearn need pool σ e h)

theorem poolIdxInv_ledger_le_pool {H : Type} {pool : List (H → Bool)} {σ : Aleph H}
    (hInv : PoolIdxInv pool σ) : σ.ledger.length ≤ pool.length := by
  obtain ⟨idxs, hlen, hnd, hlt, _⟩ := hInv
  have hsub : idxs ⊆ List.range pool.length := fun k hk => List.mem_range.mpr (hlt k hk)
  have hle := nodup_length_le_of_subset hnd hsub
  rw [List.length_range, hlen] at hle
  exact hle

/-- With a supplied `cover` term, the `Terms.ofPool` learner retains at most
`pool.length` witnessed mistakes on any encounter stream. -/
theorem ofPool_ledger_le_pool {H A : Type} [DecidableEq A]
    (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (es : List (H × H)) :
    (live (Terms.ofPool need pool cover) bare es).ledger.length ≤ pool.length :=
  poolIdxInv_ledger_le_pool
    (poolIdxInv_live_ofPool need pool cover es bare (poolIdxInv_bare pool))

/-- Even without `cover`, the cover-free `poolLive` learner resolves at most
`pool.length` witnessed mistakes into its ledger on any stream. -/
theorem poolLive_resolved_le_pool {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool)) (es : List (H × H)) :
    (poolLive need pool PoolAleph.start es).self.ledger.length ≤ pool.length :=
  poolIdxInv_ledger_le_pool
    (poolIdxInv_poolLive need pool es PoolAleph.start (poolIdxInv_bare pool))

/-- Memory-agent drill under `Terms.ofPool`: retained ledger is bounded by `pool.length`. -/
theorem drill_ofPool_ledger_le_pool {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (W : List H) (xs : List H) (hxs : ∀ x ∈ xs, x ∈ W) :
    (drill (Terms.ofPool need pool cover) Agent.start xs).self.ledger.length ≤ pool.length :=
  poolIdxInv_ledger_le_pool
    (drill_preserves (Terms.ofPool need pool cover) W (PoolIdxInv pool)
      (fun σ e _ _ h => poolIdxInv_learn_ofPool need pool cover σ e h)
      xs hxs Agent.start (memSound_start _ W) (poolIdxInv_bare pool))

end PoolLedgerBounds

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

def memoryReceipt (T : Terms (Fin 4) Nat) (xs : List (Fin 4)) : MemoryReceipt :=
  ⟨xs.length, drillWrongs T Agent.start xs, drillRefusals T Agent.start xs,
    (drill T Agent.start xs).self.ledger.length,
    obstructions T world4 bare, obstructions T world4 (drill T Agent.start xs).self⟩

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

`Mind` holds `(Aleph H, memory, belief)` with no neural or spatial container.
Transporting features along `e : H₁ → H₂` preserves reports and collisions
(`mind_substrate_invariance`). On a belief-coupled world (`BeliefWorld`),
changing belief alone — with zero added or removed features — can strictly
reduce active obstructions (placebo) or strictly create them (nocebo). -/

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
  unfold obstructions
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
actor's obstruction cost `cost i p : Nat` depends on beliefs alone. When the
coupled costs carry an exact potential `Φ`, strict unilateral improvements
strictly lower `Φ`, and potential minimizers are pure Nash equilibria. -/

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
   - **Co-location as an `Aleph` `Collision`:** In `state_2`, `ship_0` and
     `ship_1` share current position and rest velocity `(10086, 0)` while their
     clocks satisfy `t_ship_0 = 34945` vs. `t_ship_1 ∈ [1164, 5756]`
     (`6 * t_ship_1 < t_ship_0`). That snapshot collision blocks any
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

/-! ### Concrete `state_1 → state_2` black-hole `'G'` spaceship rendezvous -/

/-- Exact integer parameters:
* Black hole `'G'` Schwarzschild scale: `rs = 5040`.
* `state_1`: `ship_1` is at distance `d₁ = 5043` from `'G'` (`(5043 - 5040)/5043 = (1/41)²`),
  and `ship_0` is at distance `d₀ = 5043` farther out (`r₀ = 10086`,
  `(10086 - 5040)/10086 = (29/41)²`).
* Dwell window `dt_hold = 41000` (`v = 0`): `ship_0` ticks `29000`, `ship_1` ticks `1000`.
* Transit `state_1 → state_2`: `ship_1` travels distance `dx = d₁ = 5043` in
  `dt_move = 8405` at subluminal relative speed `v/c = 3/5` (`3 < 5`, `v !> c`),
  arriving co-located with `ship_0` at `r₀ = 10086`.
* Over any monotone radial climb from `5043` to `10086`, `ship_1`'s transit ticks
  lie in the exact integer interval `[164, 4756]` (inner vs. outer Schwarzschild
  factor times `4/5`), so total `t_ship_1 ∈ [1164, 5756]` while
  `t_ship_0 = 29000 + 5945 = 34945` (`6 * t_ship_1 < t_ship_0`). -/
theorem spaceship_rendezvous_dilation :
    -- Hold phase (`state_1`)
    schwarzschildVelFits 5040 10086 0 1 41000 29000 = true ∧
    schwarzschildVelFits 5040 5043 0 1 41000 1000 = true ∧
    -- Transit phase (`state_1 → state_2`, travel `dx = 5043`, speed `3/5 ≤ 1`)
    checkVacuumStep 1 5043 8405 = .subluminal ∧
    5043 + 5043 = 10086 ∧
    schwarzschildVelFits 5040 10086 0 1 8405 5945 = true ∧
    schwarzschildVelFits 5040 5043 3 5 8405 164 = true ∧
    schwarzschildVelFits 5040 10086 3 5 8405 4756 = true ∧
    -- At `state_2` reunion: `t_ship_0 = 34945 >> t_ship_1` across the entire `[1164, 5756]` enclosure
    6 * (1000 + 4756) < 29000 + 5945 ∧
    29 * (1000 + 164) < 29000 + 5945 := by
  decide

/-- `state_1` records after the hold window (`d₁ = 5043`, `d₀ = 5043`,
`r₀ = d₁ + d₀ = 10086`), before `ship_1` departs. -/
def ship0State1 : ShipRecord := ⟨10086, 0, 1, 0, false, 29000⟩
def ship1State1 : ShipRecord := ⟨5043, 0, 1, 0, true, 1000⟩

/-- `state_1 → state_2` transition: `ship_0` holds station at `r₀ = 10086`
(`+5945` ticks), while `ship_1` adds outward travel `d₁ = 5043` at relative
speed `v/c = 3/5` (`3 ≤ 5`, `v !> c`), co-locating at `10086` and braking to
relative rest (`+4756` upper-bound ticks, total `5756`). -/
def ship0State2 : ShipRecord :=
  { ship0State1 with properTicks := ship0State1.properTicks + 5945 }

def ship1State2 : ShipRecord :=
  { ship1State1 with
    radiusFromG := ship1State1.radiusFromG + 5043
    traveledDist := ship1State1.traveledDist + 5043
    properTicks := ship1State1.properTicks + 4756 }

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
snapshot reports (`[true, true]`) yet distinct clock readings (`34945 ≠ 5756`,
with `6 * 5756 < 34945`): a witnessed `Collision` that blocks every history-free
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

/-! ## 18. Cochain gluing, `H¹ ≠ 0`, and local-green / global-red witness (`CochainGluing`)

Oriented 3-cycle (`0 → 1 → 2 → 0`):
- `d¹ ∘ d⁰ = 0` (`d1_comp_d0_zero`) and exactness iff `d¹ g = 0` (`d1_zero_iff_exact`).
- Non-exact 1-cocycle witness `twistedOneCochain` (`nonExactCocycle_h1_nonzero`).
- Boolean `xor` local-vs-global gluing witness `twistCycle`: every edge is locally
  consistent, yet no global 0-cochain agrees on all three edges
  (`twistCycle_locally_green_globally_red`).
- Fail-closed `GluingReceipt` with `AuthorityEffect.none` (`certifyGluing_authority_none`). -/

namespace CochainGluing

/-- Source vertex of directed 3-cycle edge `e` (`0→1, 1→2, 2→0`). -/
def src (e : Fin 3) : Fin 3 := e

/-- Target vertex of directed 3-cycle edge `e` (`0→1, 1→2, 2→0`). -/
def tgt : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩

abbrev C0 := Fin 3 → Int
abbrev C1 := Fin 3 → Int

def d0 (f : C0) : C1 := fun e => f (tgt e) - f (src e)

def d1 (g : C1) : Int := g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩

def IsExact (g : C1) : Prop := ∃ f : C0, d0 f = g

theorem d1_comp_d0_zero (f : C0) : d1 (d0 f) = 0 := by
  dsimp [d1, d0, src, tgt]
  omega

theorem d1_zero_iff_exact (g : C1) : d1 g = 0 ↔ IsExact g := by
  constructor
  · intro h
    let f : C0 := fun v =>
      match v with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => g ⟨0, by decide⟩
      | ⟨2, _⟩ => g ⟨0, by decide⟩ + g ⟨1, by decide⟩
    refine ⟨f, funext fun e => ?_⟩
    match e with
    | ⟨0, _⟩ => dsimp [d0, src, tgt, f]; omega
    | ⟨1, _⟩ => dsimp [d0, src, tgt, f]; omega
    | ⟨2, _⟩ => dsimp [d0, src, tgt, f]; dsimp [d1] at h; omega
  · rintro ⟨f, hf⟩
    rw [← hf]
    exact d1_comp_d0_zero f

def twistedOneCochain : C1 := fun e => if e.val = 0 then 1 else 0

theorem nonExactCocycle_h1_nonzero :
    d1 twistedOneCochain ≠ 0 ∧ ¬ IsExact twistedOneCochain := by
  have hne : d1 twistedOneCochain ≠ 0 := by decide
  exact ⟨hne, fun hex => hne ((d1_zero_iff_exact twistedOneCochain).mpr hex)⟩

def edgeMatches (g : Fin 3 → Bool) (f : Fin 3 → Bool) (e : Fin 3) : Bool :=
  (xor (f (src e)) (f (tgt e))) == g e

def LocallyGreen (g : Fin 3 → Bool) : Prop :=
  ∀ e : Fin 3, ∃ a b : Bool, (xor a b) == g e

def GloballyGreen (g : Fin 3 → Bool) : Prop :=
  ∃ f : Fin 3 → Bool, ∀ e : Fin 3, edgeMatches g f e = true

def twistCycle : Fin 3 → Bool := fun e => decide (e.val = 0)

theorem twistCycle_locally_green_globally_red :
    LocallyGreen twistCycle ∧ ¬ GloballyGreen twistCycle := by
  refine ⟨?_, ?_⟩
  · intro e
    match e with
    | ⟨0, _⟩ => exact ⟨false, true, rfl⟩
    | ⟨1, _⟩ => exact ⟨false, false, rfl⟩
    | ⟨2, _⟩ => exact ⟨false, false, rfl⟩
  · rintro ⟨f, hf⟩
    have h0 : edgeMatches twistCycle f ⟨0, by decide⟩ = true := hf ⟨0, by decide⟩
    have h1 : edgeMatches twistCycle f ⟨1, by decide⟩ = true := hf ⟨1, by decide⟩
    have h2 : edgeMatches twistCycle f ⟨2, by decide⟩ = true := hf ⟨2, by decide⟩
    have hnone : ∀ (b0 b1 b2 : Bool),
        ¬ ((xor b0 b1 == true) ∧ (xor b1 b2 == false) ∧ (xor b2 b0 == false)) := by
      decide
    exact hnone (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨2, by decide⟩)
      ⟨h0, h1, h2⟩

inductive AuthorityEffect where
  | none
  | claimed
  deriving DecidableEq, Repr

structure GluingReceipt where
  localGreen : Bool
  globalBoundary : Int
  globallyGreen : Bool
  authority : AuthorityEffect
  deriving DecidableEq, Repr

def certifyGluing (g : C1) : GluingReceipt :=
  { localGreen := true
  , globalBoundary := d1 g
  , globallyGreen := decide (d1 g = 0)
  , authority := .none }

theorem certifyGluing_authority_none (g : C1) :
    (certifyGluing g).authority = .none := rfl

theorem certifyGluing_globallyGreen_iff_exact (g : C1) :
    (certifyGluing g).globallyGreen = true ↔ IsExact g :=
  decide_eq_true_iff.trans (d1_zero_iff_exact g)

theorem twistedOneCochain_receipt_check :
    certifyGluing twistedOneCochain =
      { localGreen := true, globalBoundary := 1, globallyGreen := false, authority := .none } := by
  decide

end CochainGluing

/-! ## 19. `AlephZero`: containerless bilateral micro-kernel across all 6 strata

Minimal self-contained Cosmos kernel operating directly on two-party sheets
(`PartySheet`, `BilateralTerms`) with no ambient container or external viewer:
- `PartySheet.flip` swaps parties involutively (`flip_involutive`), and
  `bilateral_flip_preserves_collision` preserves collisions without a third frame.
- Decidable checker `checkCosmosDerivation` across the six strata (`mark`,
  `license`, `separate`, `lift`, `glue`, `authorityRefusal`) with soundness
  and `AuthorityEffect.none` enforcement.
- Packages seven per-stratum witnesses (`unifiedCosmosTrace_checked`,
  `cosmos_authority_none`, the `Type 1` and `Type 0` Pre-Genesis pairs,
  `SN.FirstAdmission`, `SN.SnGaussRat`, quantified `PoolLedgerBounds`, and
  `CochainGluing`) into `unified_cosmos_six_stratum_bundle`. -/

namespace AlephZero

structure PartySheet (H : Type) where
  leftReadout : H → List Bool
  rightReadout : H → List Bool

def PartySheet.flip {H : Type} (s : PartySheet H) : PartySheet H :=
  ⟨s.rightReadout, s.leftReadout⟩

theorem PartySheet.flip_involutive {H : Type} (s : PartySheet H) :
    s.flip.flip = s := rfl

structure BilateralTerms (H A : Type) where
  sheet : PartySheet H
  need : H → A

def BilateralTerms.flip {H A : Type} (bt : BilateralTerms H A) : BilateralTerms H A :=
  ⟨bt.sheet.flip, bt.need⟩

theorem bilateral_flip_preserves_collision {H A : Type} (bt : BilateralTerms H A) (a b : H) :
    Collision bt.flip.sheet.leftReadout bt.flip.need a b ↔
      Collision bt.sheet.rightReadout bt.need a b :=
  Iff.rfl

inductive Stratum where
  | mark
  | license
  | separate
  | lift
  | glue
  | authorityRefusal
  deriving DecidableEq, Repr

structure CosmosStep where
  stratum : Stratum
  frame : List UInt8
  scopeOk : Bool
  uniqueFibersCheck : Bool
  collisionResolved : Bool
  poolLen : Nat
  ledgerLen : Nat
  cocycleSum : Int
  authority : CochainGluing.AuthorityEffect
  deriving DecidableEq, Repr

def checkStep (st : CosmosStep) : Bool :=
  st.authority == .none &&
  match st.stratum with
  | .mark => st.frame == PreGenesis.markBytes
  | .license => st.frame == PreGenesis.markBytes && st.scopeOk && st.uniqueFibersCheck
  | .separate => st.collisionResolved
  | .lift => st.ledgerLen <= st.poolLen
  | .glue => decide (st.cocycleSum = 0)
  | .authorityRefusal => true

def checkCosmosDerivation (steps : List CosmosStep) : Bool :=
  steps.all checkStep

theorem checkCosmosDerivation_sound (steps : List CosmosStep)
    (h : checkCosmosDerivation steps = true) :
    ∀ st ∈ steps, checkStep st = true := by
  intro st hmem
  exact List.all_eq_true.mp h st hmem

theorem cosmos_authority_none (steps : List CosmosStep)
    (h : checkCosmosDerivation steps = true) :
    ∀ st ∈ steps, st.authority = .none := by
  intro st hmem
  have hst := checkCosmosDerivation_sound steps h st hmem
  unfold checkStep at hst
  cases hauth : st.authority with
  | none => rfl
  | claimed =>
    rw [hauth] at hst
    simp at hst

private theorem subsingleton_eq_unit (T : Type) (h : T = Unit) (a b : T) : a = b := by
  subst h
  cases a
  cases b
  rfl

theorem unit_ne_bool : Unit ≠ Bool := by
  intro h
  exact Bool.noConfusion (subsingleton_eq_unit Bool h.symm false true)

/-- Universe-0 indexed Pre-Genesis offer matching `PreGenesis.acceptsIndexed`. -/
structure IndexedOffer where
  frame : List UInt8
  receiptScope : Nat
  reportScope : Nat
  bits : List Bool
  deriving DecidableEq, Repr

def indexedX : IndexedOffer := ⟨PreGenesis.markBytes, 0, 0, [false, true]⟩
def indexedY : IndexedOffer := ⟨PreGenesis.markBytes, 0, 0, [false]⟩

/-- The indexed finite Pre-Genesis pair `(indexedX, indexedY)` is a `Collision`
in `Aleph001.Collision` (`Type 0`): identical frame bytes `<>`, unequal `acceptsIndexed`. -/
theorem pregenesis_indexed_is_collision :
    Collision
      (fun o : IndexedOffer => o.frame)
      (fun o : IndexedOffer => PreGenesis.acceptsIndexed o.frame o.receiptScope (some (o.reportScope, o.bits)))
      indexedX
      indexedY :=
  ⟨rfl, by decide⟩

/-- The running `PreGenesisOffer` (`Type 1`) pair `(x, y)` has identical raw bytes
`markBytes` while separating the carrier types `Bool ≠ Unit`. -/
theorem pregenesis_pair_is_collision :
    PreGenesis.preGenesisHistoryX.frame = PreGenesis.preGenesisHistoryY.frame ∧
    PreGenesis.preGenesisHistoryX.X ≠ PreGenesis.preGenesisHistoryY.X :=
  ⟨rfl, Ne.symm unit_ne_bool⟩

def exactCycleCochain : CochainGluing.C1 := fun _ => 0

def unifiedCosmosTrace : List CosmosStep :=
  [ { stratum := .mark, frame := PreGenesis.markBytes, scopeOk := true,
      uniqueFibersCheck := true, collisionResolved := true, poolLen := 2,
      ledgerLen := 2, cocycleSum := 0, authority := .none }
  , { stratum := .license, frame := PreGenesis.markBytes, scopeOk := true,
      uniqueFibersCheck := true, collisionResolved := true, poolLen := 2,
      ledgerLen := 2, cocycleSum := 0, authority := .none }
  , { stratum := .separate, frame := PreGenesis.markBytes, scopeOk := true,
      uniqueFibersCheck := true, collisionResolved := true, poolLen := 2,
      ledgerLen := 2, cocycleSum := 0, authority := .none }
  , { stratum := .lift, frame := PreGenesis.markBytes, scopeOk := true,
      uniqueFibersCheck := true, collisionResolved := true, poolLen := 2,
      ledgerLen := 2, cocycleSum := 0, authority := .none }
  , { stratum := .glue, frame := PreGenesis.markBytes, scopeOk := true,
      uniqueFibersCheck := true, collisionResolved := true, poolLen := 2,
      ledgerLen := 2, cocycleSum := CochainGluing.d1 exactCycleCochain,
      authority := .none }
  , { stratum := .authorityRefusal, frame := PreGenesis.markBytes, scopeOk := true,
      uniqueFibersCheck := true, collisionResolved := true, poolLen := 2,
      ledgerLen := 2, cocycleSum := 0, authority := .none } ]

theorem unifiedCosmosTrace_checked :
    checkCosmosDerivation unifiedCosmosTrace = true := by
  decide

/-- Seven-part witness conjunction bundling per-stratum checks from `AlephZero`,
`PreGenesis`, `SN.FirstAdmission`, `SN.SnGaussRat`, quantified `PoolLedgerBounds`,
and `CochainGluing`. -/
theorem unified_cosmos_six_stratum_bundle
    {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (es : List (H × H)) (S : SN.FirstAdmission.FirstAdmissionSystem)
    (hRep : SN.FirstAdmission.T_report S) (hRet : SN.FirstAdmission.T_retain S)
    (hDist : SN.FirstAdmission.T_distinct S) (hRen : SN.FirstAdmission.T_renew S) :
    checkCosmosDerivation unifiedCosmosTrace = true ∧
    (∀ st ∈ unifiedCosmosTrace, st.authority = .none) ∧
    (PreGenesis.receive PreGenesis.preGenesisHistoryX.frame = some .mark ∧
      PreGenesis.preGenesisHistoryX.frame = PreGenesis.preGenesisHistoryY.frame ∧
      PreGenesis.preGenesisHistoryX.X ≠ PreGenesis.preGenesisHistoryY.X ∧
      Collision
        (fun o : IndexedOffer => o.frame)
        (fun o : IndexedOffer => PreGenesis.acceptsIndexed o.frame o.receiptScope (some (o.reportScope, o.bits)))
        indexedX
        indexedY) ∧
    (∃ r0 r1 : S.R, r1 ≠ r0 ∧ S.val1 r0 = S.cZero ∧ S.val1 r1 = S.cOne) ∧
    (¬ ∃ z : SN.SnGaussRat.SnGaussRat,
      SN.SnGaussRat.qMul z z = SN.SnGaussRat.qTwo) ∧
    ((live (Terms.ofPool need pool cover) bare es).ledger.length ≤ pool.length ∧
      (poolLive need pool PoolAleph.start es).self.ledger.length ≤ pool.length) ∧
    (CochainGluing.LocallyGreen CochainGluing.twistCycle ∧
      ¬ CochainGluing.GloballyGreen CochainGluing.twistCycle ∧
      (CochainGluing.certifyGluing CochainGluing.twistedOneCochain).authority = .none) :=
  ⟨unifiedCosmosTrace_checked,
   cosmos_authority_none unifiedCosmosTrace unifiedCosmosTrace_checked,
   ⟨rfl, pregenesis_pair_is_collision.1, pregenesis_pair_is_collision.2,
    pregenesis_indexed_is_collision⟩,
   SN.FirstAdmission.first_four_terms_force_second_distinct_report S hRep hRet hDist hRen,
   SN.SnGaussRat.snGaussRat_no_sqrt_two,
   ⟨ofPool_ledger_le_pool need pool cover es, poolLive_resolved_le_pool need pool es⟩,
   ⟨CochainGluing.twistCycle_locally_green_globally_red.1,
    CochainGluing.twistCycle_locally_green_globally_red.2,
    CochainGluing.certifyGluing_authority_none CochainGluing.twistedOneCochain⟩⟩

end AlephZero

/-! ## 20. Axiom report -/

#print axioms push_irrefl_iff_no_collision
#print axioms decoder_iff_no_collision
#print axioms learn_two_rules
#print axioms live_resolves
#print axioms repair_after_damage
#print axioms byNeed_ledger_nodup
#print axioms mistake_budget
#print axioms wrongs_le_obstructions
#print axioms mistake_teaches_more
#print axioms Vec.tensor_obstruction
#print axioms receipt_byNeed
#print axioms receipt_pool
#print axioms steps_add_iff
#print axioms steps_remove_iff
#print axioms retract_learn_mistake
#print axioms old_report_readback
#print axioms live_no_retained_obstruction
#print axioms pool_gap_retained
#print axioms ofPool_features_from_pool
#print axioms ofPool_lesson_reads_no_need
#print axioms lift_only_under_pressure
#print axioms recall_spec
#print axioms reply_from_memory
#print axioms reply_ne_none_of_mem
#print axioms meet_reads_need_only_here
#print axioms meet_refusal
#print axioms meet_cases
#print axioms meet_right
#print axioms meet_step
#print axioms wrong_reply_teaches_more
#print axioms drill_sound
#print axioms drill_preserves
#print axioms unmet_nil
#print axioms meet_refusal_step
#print axioms drill_refusals_le
#print axioms aleph_autopoietic
#print axioms classInv_learn
#print axioms classInv_ledger_bound
#print axioms byNeed_ledger_le_classes
#print axioms drill_byNeed_ledger_le_classes
#print axioms poolLearn_cases
#print axioms poolVerdict_refused_iff
#print axioms poolLearn_no_new_collision
#print axioms poolLearn_resolves
#print axioms poolLive_encountered
#print axioms poolLearn_sound
#print axioms poolSound_residual_active
#print axioms poolSound_residual_le
#print axioms poolLive_potential
#print axioms poolLive_budget
#print axioms poolLive_eq_live_ofPool
#print axioms receipt_memory_byNeed
#print axioms receipt_memory_byIdentity
#print axioms receipt_memory_pool
#print axioms receipt_memory_all_right
#print axioms receipt_memory_classes
#print axioms receipt_pool_verdicts
#print axioms receipt_pool_residual
#print axioms memoryConflict_breaks_memSound
#print axioms consistent_relabel_same_collisions
#print axioms no_bool_self_negation
#print axioms stratified_liar_refused
#print axioms stratified_liar_resolved
#print axioms mind_substrate_invariance
#print axioms receipt_flow_boredom
#print axioms receipt_flow_active
#print axioms receipt_flow_overwhelm
#print axioms no_placebo_without_belief_coupling
#print axioms placebo_strictly_reduces_obstructions
#print axioms nocebo_strictly_increases_obstructions
#print axioms best_response_lowers_potential
#print axioms potential_min_is_nash
#print axioms beliefCoord_is_exact_potential
#print axioms social_nocebo_nash_trap
#print axioms crowd_joint_collision_iff
#print axioms crowd_selfProduced
#print axioms crowd_survives_member_damage
#print axioms crowd_decodes_while_every_member_obstructed
#print axioms answer_vote_blind_where_report_pooling_decodes
#print axioms divergent_needs_no_shared_action
#print axioms distance_alone_does_not_force_dilation
#print axioms horizon_or_inside_refused
#print axioms gravitational_dilation_strict
#print axioms vacuum_superluminal_no_proper_time
#print axioms galilean_breaks_c_bound
#print axioms relVelNum_antisymm
#print axioms einstein_rel_vel_sq_identity
#print axioms rel_velocity_not_gt_c
#print axioms spaceship_rendezvous_dilation
#print axioms rendezvous_relative_velocity_within_c
#print axioms colocated_ships_collide_without_history
#print axioms worldline_feature_resolves_ships
#print axioms PreGenesis.receive_exact
#print axioms PreGenesis.inscription_underdetermines_floor
#print axioms PreGenesis.licensed_has_unique_occurrence
#print axioms PreGenesis.oneOcc_iso_d2
#print axioms PreGenesis.licensed_models_beginning_and_iso_oneOcc
#print axioms PreGenesis.acceptsIndexed_models_beginning
#print axioms PreGenesis.bytes_underdetermine_occurrence
#print axioms PreGenesis.dropping_unique_fibers_collapses_relation
#print axioms PreGenesis.pregenesis_running_pair
#print axioms PreGenesis.unit_diffKernel_empty
#print axioms PreGenesis.licensed_nonempty_diffKernel
#print axioms PreGenesis.listed_history_report_criterion
#print axioms PreGenesis.listed_factor_exists
#print axioms SN.FirstAdmission.first_four_terms_force_second_distinct_report
#print axioms SN.FirstAdmission.fin_pigeonhole
#print axioms SN.SnNat.ch03_bridge_tower_exact_obstruction
#print axioms SN.SnInt.balInt_universal_property
#print axioms SN.SnComplex.snGauss_universal_property
#print axioms SN.SnGaussRat.snGaussRat_universal_property
#print axioms SN.SnGaussRat.snGaussRat_no_sqrt_two
#print axioms SN.SnGaussRat.heron_step_residual
#print axioms SN.SnTowerData.capacity_lower_bound_of_resolves
#print axioms SN.SnTowerData.no_zeroCost_lift_unit_to_bool
#print axioms SN.CarrierBoundary.oriented_rigid
#print axioms SN.ReportBoundary.shadow_quotient_descent_iff_fiber_invariance
#print axioms SN.SnPacketGame.packetization_contract_no_authority
#print axioms SN.SnPacketGame.finite_zeta_shadow_forgets_continuum_source
#print axioms SN.SnPacketGame.rh_source_name_forgets_delta_two_status
#print axioms ana001_open_frontier_none_claimed_settled
#print axioms heron_non_contraction_half
#print axioms heron_non_contraction_one_tenth_nat
#print axioms ofPool_ledger_le_pool
#print axioms poolLive_resolved_le_pool
#print axioms drill_ofPool_ledger_le_pool
#print axioms CochainGluing.d1_comp_d0_zero
#print axioms CochainGluing.d1_zero_iff_exact
#print axioms CochainGluing.nonExactCocycle_h1_nonzero
#print axioms CochainGluing.twistCycle_locally_green_globally_red
#print axioms CochainGluing.certifyGluing_authority_none
#print axioms CochainGluing.certifyGluing_globallyGreen_iff_exact
#print axioms AlephZero.PartySheet.flip_involutive
#print axioms AlephZero.bilateral_flip_preserves_collision
#print axioms AlephZero.checkCosmosDerivation_sound
#print axioms AlephZero.cosmos_authority_none
#print axioms AlephZero.pregenesis_indexed_is_collision
#print axioms AlephZero.pregenesis_pair_is_collision
#print axioms AlephZero.unifiedCosmosTrace_checked
#print axioms AlephZero.unified_cosmos_six_stratum_bundle

end AnomalonCosmos.TheLibraryOfBabel.Aleph001
