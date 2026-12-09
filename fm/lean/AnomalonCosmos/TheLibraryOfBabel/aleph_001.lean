import PrimitiveDifference
import WdpReasoning.WitnessedReasoning
import TheAleph.aleph
import TheLibraryOfBabel.DistinctionKernel
import TheLibraryOfBabel.RsabreakTower
import TheLibraryOfBabel.CosmosAssemblyGate
import TheLibraryOfBabel.GenesisDiscoveries
import PricedObservation

/-!
# The Library of Babel (`aleph_001`): Unified Anomalon Cosmos Hub

AuthorityEffect: None. GenesisEffect: None.

Non-normative overview: this module docstring is a navigation index only. The
elaborated Lean declarations below and in `AnomalonCosmos.TheAleph`, together
with the exhaustive machine-generated closing `#print axioms` ledger, form
the normative record.

Lean core only (no Mathlib, no `Classical.choice`, zero `sorry`). Imports:

* `PrimitiveDifference` (`fm/lean/AnomalonCosmos/PrimitiveDifference.lean`)
* `WdpReasoning.WitnessedReasoning` (`fm/lean/AnomalonCosmos/WdpReasoning/WitnessedReasoning.lean`)
* `TheAleph.aleph` (`fm/lean/AnomalonCosmos/TheAleph/aleph.lean`, namespace
  `AnomalonCosmos.TheAleph`): canonical home of `Bare`, `Rule`, `Collision`,
  the §3 host-backed ladder (`Tally`, `Signed`, `Ratio`, `Vec`), `Aleph`,
  `Terms`, `live`, `Agent`, `drill`, need-class bounds, refusal-first
  `poolLearn` (`ofPool_never_refuses`, `learn_eq_refusal_free_poolLearn`,
  `poolLive_ledger_le_pool`, `ofPool_ledger_le_pool`), unified `RunReceipt`,
  informant/Liar channels, substrate-invariant `Mind` & `BeliefWorld`, exact
  belief potential games, crowd vs. person (`crowdAleph`), exterior
  Schwarzschild & 1+1D vacuum encounter with `N`-step radial quadrature
  (`rendezvous_quadrature_refinement_ladder`, `colocated_ships_collide_without_history`,
  `worldline_feature_resolves_ships`), and §18 second-order empty-pool climb
  (`GrowingPoolAleph`, `receipt_climb_from_empty_pool`).

Deduplication and PR #1147 integration:

* **Deduplicated onto `TheAleph.aleph`:** All duplicate definitions and theorems
  previously copied inside `aleph_001.lean` (`Bare`..`RelativisticEncounter`)
  are removed here and resolved directly from `import TheAleph.aleph`, while
  gaining GLM-reviewed consolidations, `N`-step quadrature `[3567, 3605]`,
  refusal-first primacy, and §18 empty-pool growth.
* **§0A `CosmosLadder` (`ANA-007-COSMOS-LADDER` / PR #1147 + `oneOcc` housing):** opens on
  a two-constructor `Mark` and constructive `dif_irrefl` before purchasing
  host `Nat`, keeping `OWE-05` open (`carrier_underspecified`, bridged into
  `TheAleph.Collision` via `cosmos_carrier_underspecified_is_collision` and into
  `Beginning.oneOcc` via `cosmosLadder_mark_is_oneOcc_hom`), then records the
  `G3` non-transitivity countermodel, `collision4into3` / `pigeon10into3`, clone
  lineage disagreement, Rule-224 `veto_deadlock`, `escalation_closed` +
  `control1_peace`..`control4_peace`, and zero-axiom `weakest_injured` /
  `strong_uninjured`.
* **`TheLibraryOfBabel.DistinctionKernel` (GLM Part II + repaired `CosmosV2`):**
  canonical single `ne_of_status` engine with 6 named coats, unified
  `no_decoder` with 7 named instantiations, strictly-dropping `Budget` schema,
  72-cell primitive selection adopting `PredA`, classical-boundary locatedness
  pricing (`located_p_decides`, `em_of_uniform_located_realization`), the Merge
  Theorem (`one_warrant_three_witnesses`), and Stage 1 receipt
  (`receipt_two_marks_repaired`).
* **§0B `PreGenesis` (`ANA-000-PREGEN`):** boundary frame `<>` (`markBytes`),
  `UniqueFibers`, `Licensed`, pointed initiality (`oneOcc`, `d2`, `s2`), and
  choice-free `ListedHistory` reconstruction.
* **§3A `SN` (`ANA-001-SN`) + §3B `AlephBridges`:** full 12-section `Init`-only
  S(n) tower (`Tally → BalInt → SnGauss → SnGaussRat`, `GLM v2`/`G39`, boundary
  modules, Heron non-contraction witnesses, `Q-01`..`Q-07` frontier register),
  bridged directly to `AnomalonCosmos.TheAleph.Tally` and `Collision`.
* **`TheLibraryOfBabel.RsabreakTower` & `§3C RsabreakSnBridge` (`experiments/rsabreak`):**
  containerless factoring algebraic kernels (`RSB-07`..`RSB-10`: `279-01`
  Lemma 3.2 / Eq. (28) / Lemma 5.1 / `ZeroSumFree`, `142-01` ring-lifting &
  Prop. 2.3 orientation parity, `378-01` Remark 4.4 & mod-4 lift), finite
  descent / `K5` / torus checks (`RSB-01`, `RSB-02` `376`/`648`, `RSB-05`,
  `RSB-06`), choice-free finite-stage `ISP` tower core (`SlotVec`,
  `DiscreteIspTower`, `isp_splitting_telescope`, `isp_fibers_averaging_bound`),
  and `*`-ring isomorphism `RsabreakTower.GI ≃ SN.SnComplex.SnGauss`.
* **`TheLibraryOfBabel.CosmosAssemblyGate` & `CosmosAssemblyGateBridge`:**
  four-layer separation + `OWE-05` one-way operational gate, Star Map
  6-scale / 10-kind / 4-assembly-label graph discipline (`citation_is_derivation = false`),
  DDC 8-letter alphabet vs live `F2` 5-letter capability gate, `Layer8Fda` &
  `PrimeDescentCoordinator` authority conservation (`RouteClosedResidual` /
  `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`), `VOCAB-FOUR` non-identity witness,
  demand-record separation, twin-crate nominal boundary, and `cosmos_assembly`
  live summary.
* **`PricedObservation` (`fm/lean/Math/InformationTheory/PricedObservation.lean`) & `§3D PricedObservationBridge` (`DER-340` / `GEN-WDP-47`):**
  canonical finite priced observation (`fixedOpt`, Bellman `V`/`adaptiveOpt`,
  hitting-set equivalence `sufficient_iff_hits`, `adaptiveOpt_le_fixedOpt`,
  `fourState` separation `4 < 7`, `fano` fixed optimum `3`, and `submittedInfeasible`
  `BadPair` blocking fixed suites, adaptive strategies, and total decoders via
  `TheAleph.collision_blocks_decoder`).
* **`TheLibraryOfBabel.GenesisDiscoveries` & `GenesisDiscoveriesBridge` (Stages `01`–`08` & Reading Path Ch. `00`–`06`):**
  exhaustively audited 16-relation Boolean census, scope coverage collision,
  `owe05_woland_run` nine-bit uplift refusal and WIR scaled dual witness,
  `R2L` fresh-target exhaustion / `TFQ-0385` `ruleAll` erasure / `RT-09` re-collapse,
  glyph-growth comparison classes and `RT-01`, `TFQ-0519` keep-ID collision and
  `NON_DESCENT`, `BypassContact` 5-term independence and `PartnerOrbitCoverage`,
  Woland 16-history census and execution gates, seed `2312` 16-leaf `b3` criterion
  and enclosure control, `DER-9304` concrete carrier, and Reading Path Ch. `03`–`06`
  gluing, anchor, 3-team, sign-holonomy, and WDP stop-boundary controls.
* **§11A `PoolLedgerBounds`:** extends `TheAleph.poolLive_ledger_le_pool` to
  memory-agent `drill` (`drill_ofPool_ledger_le_pool`) using zero
  `Classical.choice`.
* **§18 `CochainGluing` & §19 `AlephZero`:** oriented 3-cycle cochain gluing
  (`twistCycle_locally_green_globally_red`, `GluingReceipt`), containerless
  `BilateralTerms`, `checkCosmosDerivation`, and unified bundles
  (`unified_cosmos_six_stratum_bundle`, `unified_cosmos_full_bundle`).

## Terms and scope

A result here holds only on the declared `Terms` written into its statement:
host Lean finite types and evaluation (`Empty`, `Bool`, `Fin`, `List`, `Option`,
`UInt8`, `Nat`, `Int`, `DecidableEq`, `decide`), total supplied `need : H → A`,
finite listings `W : List H`, encounter streams, `BelieWorld`/`Belief`
tables, and §17's factored relativistic parameters. Restated `ANA-002-MSSN`
shapes in `TheAleph` remain shape matches rather than direct atlas imports.

## What this file does not support

* No claim about large language models, human psychology, neuroscience, clinical
  trials, empirical sociology, or deriving spacetime metrics from `<>` without
  supplied `Terms`.
* No closed internal bridge resolving open frontier items `OWE-05` or `Q-01`..`Q-07`.

## Narrowest defensible claim

Given declared `Terms`, this integrated `Init`-only Lean 4 module verifies the
conditional path from the pre-arithmetic two-constructor floor (`CosmosLadder`)
and raw frame `<>` (`PreGenesis`), through the `ANA-001-SN` arithmetic tower
(`SN`), to the audited `TheAleph` mistake-driven learner, memory drill pool
bounds (`§11A`), 3-cycle cochain gluing (`CochainGluing`), and containerless
bilateral checker (`AlephZero`), with zero `sorry` and zero `Classical.choice`.

## Next test

Deduplicate the remaining unregistered files across `fm/lean/AnomalonCosmos`
and the unpinned subset of `fm/lean/Archive` listed in
`fm/lean/AnomalonCosmos/TheTowerOfBabel/fm_lean_cosmos_inventory.yaml`, and
register direct atlas `ANA-001-SN`/`ANA-002-MSSN` library roots in
`fm/lean/lakefile.toml` when authorized.
-/

namespace AnomalonCosmos.TheLibraryOfBabel.Aleph001

/-! ## 0. Re-exported foundation from `AnomalonCosmos.TheAleph`

Core declarations (`Bare`, `Rule`, `Collision`, `Terms`, `Aleph`, `live`, `Agent`,
`drill`, `poolLearn`, `poolLive`, `poolLive_ledger_le_pool`, `Mind`, `BeliefWorld`,
`IsNashEquilibrium`, `crowdAleph`, `RelativisticEncounter`, `GrowingPoolAleph`)
live canonically in `fm/lean/AnomalonCosmos/TheAleph/aleph.lean` (`import TheAleph.aleph`). -/

/-! ## 0A. Pre-arithmetic Cosmos ladder floor (`ANA-007-COSMOS-LADDER` / PR #1147)

Opens on the two-constructor `Mark` and constructive `dif_irrefl` before any
host arithmetic purchase (`Nat`), leaving `OWE-05` open (`carrier_underspecified`),
then purchases host `Nat` at the clock/measurement rung, recording `G3`,
`collision4into3`, clone lineage disagreement, `veto_deadlock`,
`escalation_closed` + controls `1..4`, and zero-axiom `weakest_injured` /
`strong_uninjured`. -/

namespace CosmosLadder

/-! ## Floor — two constructors, difference read off them

Nothing numeric precedes `dif_irrefl`. No host arithmetic, no clock.
-/

inductive Mark where
  | lo
  | hi

/-- Difference read off the two constructors. -/
def dif (a b : Mark) : Bool :=
  match a, b with
  | .lo, .lo => false
  | .hi, .hi => false
  | .lo, .hi => true
  | .hi, .lo => true

/-- No mark differs from itself. -/
theorem dif_irrefl (a : Mark) : dif a a = false := by
  cases a <;> rfl

/-! ## Raw stream — two readings, license unproved

The channel yields two atom constructors. A reading attaches a mark.
OWE-05 stays open: the stream does not license a carrier.
-/

inductive Atom where
  | lt
  | gt

def RawStream : Type := List Atom

def pairStream : RawStream := [Atom.lt, Atom.gt]

/-- A reading interprets a raw stream by attaching a carrier mark.
The observation is the stream itself, before interpretation. -/
structure Reading where
  stream : RawStream
  carrier : Mark

def observe : Reading → RawStream := fun r => r.stream

/-- T-02: the same raw stream admits two readings with opposite carriers.
The carrier is a supply-side choice. OWE-05 stays open: this theorem
does not prove a license from the bytes to a reading. -/
theorem carrier_underspecified :
    ∃ r₁ r₂ : Reading,
      observe r₁ = observe r₂ ∧ dif r₁.carrier r₂.carrier = true :=
  ⟨⟨pairStream, Mark.lo⟩, ⟨pairStream, Mark.hi⟩, rfl, rfl⟩

/-! ## Clock/measurement purchase

Host arithmetic is purchased here. Numeric nearness, disagreement, and
the endpoint countermodel are stated only after this purchase.
-/

/-- Agreement on measured items: equal up to one unit. -/
def near (x y : Nat) : Bool := (x - y).ble 1 && (y - x).ble 1

/-- Disagreement over the purchased measurement: the complement of `near`. -/
def D (x y : Nat) : Bool := !near x y

/-- Disagreement stays irreflexive after the clock/measurement purchase. -/
theorem D_irrefl (x : Nat) : D x x = false := by
  have h : x - x = 0 := by omega
  have e : D x x = !((x - x).ble 1 && (x - x).ble 1) := rfl
  rw [e, h]
  rfl

/-- G3 obstacle: neighboring agreement does not force agreement of the endpoints. Disagreement refuses to chain. -/
theorem g3_not_transitive :
    D 10 11 = false ∧ D 11 12 = false ∧ D 10 12 = true := by
  unfold D near
  decide

/-! ## Counting — four carriers into three symbols, then a team of ten -/

/-- Minimal core: four carriers into three symbols force a repeat. -/
theorem collision4into3 (f : Nat → Nat) (h3 : ∀ n, f n < 3) :
    ∃ i j : Nat, i < 4 ∧ j < 4 ∧ i ≠ j ∧ f i = f j := by
  by_cases h01 : f 0 = f 1
  · exact ⟨0, 1, by omega, by omega, by omega, h01⟩
  by_cases h02 : f 0 = f 2
  · exact ⟨0, 2, by omega, by omega, by omega, h02⟩
  by_cases h03 : f 0 = f 3
  · exact ⟨0, 3, by omega, by omega, by omega, h03⟩
  by_cases h12 : f 1 = f 2
  · exact ⟨1, 2, by omega, by omega, by omega, h12⟩
  by_cases h13 : f 1 = f 3
  · exact ⟨1, 3, by omega, by omega, by omega, h13⟩
  by_cases h23 : f 2 = f 3
  · exact ⟨2, 3, by omega, by omega, by omega, h23⟩
  exfalso
  have h0 := h3 0
  have h1 := h3 1
  have h2 := h3 2
  have h3v := h3 3
  omega

/-- Ten observers is a purchased instance of `collision4into3`. -/
theorem pigeon10into3 (f : Nat → Nat) (h3 : ∀ n, f n < 3) :
    ∃ i j : Nat, i < 10 ∧ j < 10 ∧ i ≠ j ∧ f i = f j := by
  obtain ⟨i, j, hi, hj, hne, heq⟩ := collision4into3 f h3
  exact ⟨i, j, by omega, by omega, hne, heq⟩

/-! ## Shared ancestry -/

/-- Two kernels disagree on item `x` when their reports differ. -/
def disagree (k₁ k₂ : Nat → Bool) (x : Nat) : Bool := !(k₁ x == k₂ x)

/-- Shared ancestry (pointwise-equal kernels) gives zero internal
disagreement on every item. -/
theorem same_ancestry_zero_disagreement
    (k₁ k₂ : Nat → Bool) (same : ∀ n, k₁ n = k₂ n) (x : Nat) :
    disagree k₁ k₂ x = false := by
  simp [disagree, same x]

/-- Zero internal disagreement while every clone is wrong on every item.
The ground-truth map `truth` is a witness device, not a party purchase. -/
theorem zero_disagreement_with_all_wrong
    (k truth : Nat → Bool) (wrong : ∀ n, k n = !truth n) (x : Nat) :
    disagree k k x = false ∧ k x ≠ truth x := by
  constructor
  · simp [disagree]
  · intro h
    rw [wrong x] at h
    cases hb : truth x with
    | false => rw [hb] at h; simp at h
    | true => rw [hb] at h; simp at h

/-! ## Zero-veto rule and the escalation condition -/

/-- Faction utilities on the two collective proposals. Each faction
strictly prefers its own. -/
def uF1 : Nat → Nat := fun p => if p = 1 then 1 else 0
def uF2 : Nat → Nat := fun p => if p = 1 then 0 else 1

/-- Rule 224, the zero-veto rule: a proposal passes only when both
factions rate it acceptable. Any other voting rule is a different purchase. -/
def passes (p : Nat) : Bool := uF1 p == 1 && uF2 p == 1

/-- Deadlock under the zero-veto rule only. Orthogonal utilities veto both
proposals when passage requires zero vetoes. This is not a deadlock under
every voting rule. -/
theorem veto_deadlock : passes 1 = false ∧ passes 2 = false := by
  constructor <;> rfl

/-- Closed-regime flags: abstain, cheap exit, probe, audit. -/
structure Regime where
  abstainAllowed : Bool
  exitCheap : Bool
  probeOpen : Bool
  auditWindow : Bool

/-- Escalation condition, not a physical transition.
The Bool is exactly the conjunction of the four negated flags:
abstain withheld, exit not cheap, probe closed, and audit closed.
All four closed makes it true. Opening any one flag makes it false.
The physical event, if any, lives in the operational layer. -/
def escalation (r : Regime) : Bool :=
  !r.abstainAllowed && !r.exitCheap && !r.probeOpen && !r.auditWindow

/-- All four flags closed: the escalation condition holds. -/
theorem escalation_closed :
    escalation ⟨false, false, false, false⟩ = true := rfl

/-- Opening abstain makes the escalation condition false. -/
theorem control1_peace (r : Regime) (h : r.abstainAllowed = true) :
    escalation r = false := by
  simp [escalation, h]

/-- Opening cheap exit makes the escalation condition false. -/
theorem control2_peace (r : Regime) (h : r.exitCheap = true) :
    escalation r = false := by
  simp [escalation, h]

/-- Opening the probe makes the escalation condition false. -/
theorem control3_peace (r : Regime) (h : r.probeOpen = true) :
    escalation r = false := by
  simp [escalation, h]

/-- Opening the audit window makes the escalation condition false. -/
theorem control4_peace (r : Regime) (h : r.auditWindow = true) :
    escalation r = false := by
  simp [escalation, h]

/-! ## Injury — an inequality on the existing witnesses -/

/-- Injury is the inequality `budget j < cost`. -/
def injured (budget : Nat → Nat) (cost : Nat) (j : Nat) : Prop :=
  budget j < cost

/-- Conflict cost witness. Not retuned. -/
def conflictCost : Nat := 7

/-- Body budgets: index 7 carries 6, every other index carries 8. -/
def bodyBudget : Nat → Nat := fun i => if i = 7 then 6 else 8

/-- The weakest declared budget sits strictly under the conflict cost. -/
theorem weakest_injured : injured bodyBudget conflictCost 7 :=
  Nat.lt_succ_self 6

/-- A strong declared budget is not under the conflict cost. -/
theorem strong_uninjured : ¬ injured bodyBudget conflictCost 1 :=
  fun h => Nat.not_lt.mpr (Nat.le_succ 7) h


/-- Pointed witnessed relation housing for `CosmosLadder.Mark`. -/
def markPtdRel : WitnessedDifference.PointedInitiality.PtdRel where
  X := Mark
  r := fun a b => a = .lo ∧ b = .hi
  a := .lo
  b := .hi
  w := ⟨rfl, rfl⟩

/-- `markPtdRel` satisfies `WitnessedDifference.Beginning.beginningBill` without `Classical.choice`. -/
theorem markPtdRel_bill : WitnessedDifference.Beginning.beginningBill markPtdRel := by
  intro x hx
  cases x
  · exact Mark.noConfusion hx.2
  · exact Mark.noConfusion hx.1

/-- Bridge between PR #1147 and GLM §0.4: `CosmosLadder.Mark` receives the unique
injective morphism from `WitnessedDifference.Beginning.oneOcc`, showing the
two-constructor housing embeds after the unglued one-occurrence floor rather than
preceding it. -/
theorem cosmosLadder_mark_is_oneOcc_hom :
    ∃ h : WitnessedDifference.PointedInitiality.Hom
        WitnessedDifference.Beginning.oneOcc markPtdRel,
      (∀ h' : WitnessedDifference.PointedInitiality.Hom
          WitnessedDifference.Beginning.oneOcc markPtdRel, h' = h) ∧
      (∀ x y : WitnessedDifference.Beginning.oneOcc.X, h.f x = h.f y → x = y) := by
  obtain ⟨h, hunique⟩ := WitnessedDifference.Beginning.oneOcc_initial markPtdRel
  refine ⟨h, hunique, ?_⟩
  exact WitnessedDifference.Beginning.beginning_embeds markPtdRel markPtdRel_bill h

end CosmosLadder

/-- Bridge from the pre-arithmetic `CosmosLadder` carrier ambiguity to `TheAleph.Collision`:
two `Reading`s with identical observed raw stream `[atomLT, atomGT]` and opposite `Mark`
carriers form an irreflexive witnessed collision. -/
theorem cosmos_carrier_underspecified_is_collision :
    ∃ r₁ r₂ : CosmosLadder.Reading,
      AnomalonCosmos.TheAleph.Collision CosmosLadder.observe CosmosLadder.Reading.carrier r₁ r₂ :=
  ⟨⟨CosmosLadder.pairStream, CosmosLadder.Mark.lo⟩,
   ⟨CosmosLadder.pairStream, CosmosLadder.Mark.hi⟩,
   rfl, fun h => CosmosLadder.Mark.noConfusion h⟩

/-! ## 0B. Pre-Genesis (`ANA-000-PREGEN`): mark frame, scoped license, pointed initiality, and listed reconstruction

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

open AnomalonCosmos.TheAleph
open AnomalonCosmos.TheAleph.Aleph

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

/-! ## 3C. RSA-Break & Finite-Stage ISP Tower Bridge (`RsabreakSnBridge`)

Bridges `TheLibraryOfBabel.RsabreakTower` (`GI = Z[i]`, `279-01` Lemma 3.2,
Eq. (28), Lemma 5.1, `ZeroSumFree` obstruction, `142-01` ring-lifting & parity,
`378-01` mod-4 lift, `RSB-01`..`RSB-06` finite checks, and finite-stage
`DiscreteIspTower`) directly into `SN.SnComplex.SnGauss`. -/

section RsabreakSnBridge

private theorem balInt_eq_of_toInt_rsb {x y : SN.SnInt.BalInt}
    (h : SN.SnInt.balIntToInt x = SN.SnInt.balIntToInt y) : x = y := by
  rw [← SN.SnInt.intToBalInt_balIntToInt x, ← SN.SnInt.intToBalInt_balIntToInt y, h]

/-- Canonical ring map from `RsabreakTower.GI` (`Z[i]`) to `SN.SnComplex.SnGauss`. -/
def giToSnGauss (z : RsabreakTower.GI) : SN.SnComplex.SnGauss :=
  ⟨SN.SnInt.intToBalInt z.re, SN.SnInt.intToBalInt z.im⟩

/-- Canonical inverse map from `SN.SnComplex.SnGauss` back to `RsabreakTower.GI`. -/
def snGaussToGI (z : SN.SnComplex.SnGauss) : RsabreakTower.GI :=
  ⟨SN.SnInt.balIntToInt z.re, SN.SnInt.balIntToInt z.im⟩

theorem snGaussToGI_giToSnGauss (z : RsabreakTower.GI) :
    snGaussToGI (giToSnGauss z) = z := by
  cases z
  simp [snGaussToGI, giToSnGauss, SN.SnInt.balIntToInt_intToBalInt]

theorem giToSnGauss_snGaussToGI (z : SN.SnComplex.SnGauss) :
    giToSnGauss (snGaussToGI z) = z := by
  cases z
  simp [giToSnGauss, snGaussToGI, SN.SnInt.intToBalInt_balIntToInt]

theorem giToSnGauss_zero : giToSnGauss RsabreakTower.GI.zero = SN.SnComplex.gZero := by
  apply SN.SnComplex.snGauss_ext <;> apply balInt_eq_of_toInt_rsb <;> rfl

theorem giToSnGauss_one : giToSnGauss RsabreakTower.GI.one = SN.SnComplex.gOne := by
  apply SN.SnComplex.snGauss_ext <;> apply balInt_eq_of_toInt_rsb <;> rfl

theorem giToSnGauss_add (a b : RsabreakTower.GI) :
    giToSnGauss (RsabreakTower.GI.add a b) =
      SN.SnComplex.gAdd (giToSnGauss a) (giToSnGauss b) := by
  apply SN.SnComplex.snGauss_ext <;> apply balInt_eq_of_toInt_rsb <;>
    simp [giToSnGauss, RsabreakTower.GI.add, SN.SnComplex.gAdd,
      SN.SnInt.balIntToInt_add, SN.SnInt.balIntToInt_intToBalInt]

theorem giToSnGauss_mul (a b : RsabreakTower.GI) :
    giToSnGauss (RsabreakTower.GI.mul a b) =
      SN.SnComplex.gMul (giToSnGauss a) (giToSnGauss b) := by
  apply SN.SnComplex.snGauss_ext <;> apply balInt_eq_of_toInt_rsb <;>
    simp [giToSnGauss, RsabreakTower.GI.mul, SN.SnComplex.gMul, SN.SnComplex.bSub,
      SN.SnInt.balIntToInt_add, SN.SnInt.balIntToInt_neg,
      SN.SnInt.balIntToInt_mul, SN.SnInt.balIntToInt_intToBalInt, Int.sub_eq_add_neg]

theorem giToSnGauss_conj (a : RsabreakTower.GI) :
    giToSnGauss (RsabreakTower.GI.conj a) = SN.SnComplex.gConj (giToSnGauss a) := by
  apply SN.SnComplex.snGauss_ext <;> apply balInt_eq_of_toInt_rsb <;>
    simp [giToSnGauss, RsabreakTower.GI.conj, SN.SnComplex.gConj,
      SN.SnInt.balIntToInt_neg, SN.SnInt.balIntToInt_intToBalInt]

/-- OpenAI `279-01` Lemma 3.2 exact overlap transported into `SN.SnComplex.SnGauss`. -/
theorem openai_279_lemma32_in_snGauss (M q r : Nat) (hM : 0 < M) (hr : r < M) :
    giToSnGauss (RsabreakTower.chiOverlapNum M (q * M + r)) =
      giToSnGauss (RsabreakTower.gNum M q r) :=
  congrArg giToSnGauss (RsabreakTower.openai_279_lemma32_exact M q r hM hr)

/-- Contrasts positive `ZeroSumFree` arithmetic (`Nat` cannot cancel nonzero summands)
against signed cancellation inside `SN.SnComplex.SnGauss`. -/
theorem rsb_zero_sum_free_vs_snGauss_cancel :
    (∀ a b : Nat, a + b = 0 → a = 0 ∧ b = 0) ∧
      SN.SnComplex.gAdd SN.SnComplex.gOne (SN.SnComplex.gNeg SN.SnComplex.gOne) =
        SN.SnComplex.gZero :=
  ⟨RsabreakTower.nat_zero_sum_free_no_cancel, SN.SnComplex.gAdd_neg_right SN.SnComplex.gOne⟩

end RsabreakSnBridge


/-! ## 3D. Finite Priced Observation Bridge (`PricedObservation` / `DER-340` / `GEN-WDP-47`)

Connects canonical `OmegaCodex.PricedObservation` (`fm/lean/Math/InformationTheory/PricedObservation.lean`)
to `AnomalonCosmos.TheAleph.Collision`, bridging `Unresolved`, `Sufficient`, `BadPair`,
Bellman `adaptiveOpt ≤ fixedOpt`, and the `fourState` (`4 < 7`), `fano` (`3`), and
`submittedInfeasible` (`∞`) witnesses without duplicating the upstream Lean source. -/

section PricedObservationBridge

theorem unresolved_iff_aleph_collision
    {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
    (inst : OmegaCodex.PricedObservation.Instance n k P A M) (x y : Fin n) :
    OmegaCodex.PricedObservation.Unresolved inst x y ↔
      AnomalonCosmos.TheAleph.Collision inst.report inst.question x y :=
  Iff.rfl

theorem sufficient_suite_resolves_all_collisions
    {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
    (inst : OmegaCodex.PricedObservation.Instance n k P A M)
    (S : OmegaCodex.PricedObservation.Suite k) :
    OmegaCodex.PricedObservation.Sufficient inst S ↔
      ∀ x y : Fin n, AnomalonCosmos.TheAleph.Collision inst.report inst.question x y →
        ∃ i ∈ S, i ∈ OmegaCodex.PricedObservation.separators inst x y :=
  OmegaCodex.PricedObservation.sufficient_iff_hits inst S

theorem badPair_blocks_suite_strategy_and_decoder
    {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
    {inst : OmegaCodex.PricedObservation.Instance n k P A M} {x y : Fin n}
    (hbp : OmegaCodex.PricedObservation.BadPair inst x y) :
    (¬ ∃ S : OmegaCodex.PricedObservation.Suite k, OmegaCodex.PricedObservation.Sufficient inst S) ∧
      (¬ ∃ σ : P → OmegaCodex.PricedObservation.Tree k M,
        OmegaCodex.PricedObservation.ReportFirstCorrect inst σ) ∧
      (¬ ∃ d : P → A, ∀ z : Fin n, d (inst.report z) = inst.question z) :=
  ⟨(OmegaCodex.PricedObservation.fixed_infeasible_iff inst).mpr ⟨x, y, hbp⟩,
   fun ⟨σ, hσ⟩ => (OmegaCodex.PricedObservation.strategy_exists_iff inst).mp ⟨σ, hσ⟩ ⟨x, y, hbp⟩,
   AnomalonCosmos.TheAleph.collision_blocks_decoder hbp.1⟩

theorem priced_observation_adaptive_vs_fixed_witness :
    (∀ {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
        (inst : OmegaCodex.PricedObservation.Instance n k P A M),
        OmegaCodex.PricedObservation.adaptiveOpt inst ≤
          OmegaCodex.PricedObservation.fixedOpt inst) ∧
      (OmegaCodex.PricedObservation.adaptiveOpt OmegaCodex.PricedObservation.Witness.fourState = .fin 4 ∧
        OmegaCodex.PricedObservation.fixedOpt OmegaCodex.PricedObservation.Witness.fourState = .fin 7 ∧
        (4 : Nat) < 7) ∧
      OmegaCodex.PricedObservation.fixedOpt OmegaCodex.PricedObservation.Witness.fano = .fin 3 ∧
      (OmegaCodex.PricedObservation.fixedOpt OmegaCodex.PricedObservation.Witness.submittedInfeasible = .inf ∧
        OmegaCodex.PricedObservation.adaptiveOpt OmegaCodex.PricedObservation.Witness.submittedInfeasible = .inf) :=
  ⟨fun inst => OmegaCodex.PricedObservation.adaptiveOpt_le_fixedOpt inst,
   ⟨OmegaCodex.PricedObservation.Witness.fourState_adaptive,
    OmegaCodex.PricedObservation.Witness.fourState_fixed, by decide⟩,
   OmegaCodex.PricedObservation.Witness.fano_fixed,
   OmegaCodex.PricedObservation.Witness.submitted_infeasible⟩

end PricedObservationBridge


/-! ## 11A. Pool-length bounds extended to `Terms.ofPool` memory drills (`TheAleph` integration)

`AnomalonCosmos.TheAleph` establishes `poolLive_ledger_le_pool` and
`ofPool_ledger_le_pool` constructively without `Classical.choice`. This section
re-exports `poolLive_resolved_le_pool` under its legacy name and extends
`PoolIdxInv` through `drill_preserves` to bound memory-agent drills. -/

section PoolLedgerBounds

open AnomalonCosmos.TheAleph
open AnomalonCosmos.TheAleph.Aleph

/-- Alias of `TheAleph.poolLive_ledger_le_pool` preserving the `Aleph001` API name. -/
theorem poolLive_resolved_le_pool {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool)) (es : List (H × H)) :
    (poolLive need pool PoolAleph.start es).self.ledger.length ≤ pool.length :=
  poolLive_ledger_le_pool need pool es

/-- Transport `TheAleph.PoolIdxInv` across one refusal-free `Terms.ofPool` step. -/
theorem learn_ofPool_idxInv {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (σ : Aleph H) (e : H × H) (hInv : PoolIdxInv pool ⟨σ, []⟩) :
    PoolIdxInv pool ⟨learn (Terms.ofPool need pool cover) σ e, []⟩ := by
  have heq :
      poolLive need pool ⟨σ, []⟩ [e] = ⟨live (Terms.ofPool need pool cover) σ [e], []⟩ :=
    poolLive_eq_live_ofPool need pool cover [e] σ []
  have hp : PoolIdxInv pool (poolLive need pool ⟨σ, []⟩ [e]) :=
    poolLearn_idxInv need pool hInv e
  rw [heq] at hp
  exact hp

/-- Memory-agent drill under `Terms.ofPool`: retained ledger is bounded by `pool.length`. -/
theorem drill_ofPool_ledger_le_pool {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (W : List H) (xs : List H) (hxs : ∀ x ∈ xs, x ∈ W) :
    (drill (Terms.ofPool need pool cover) Agent.start xs).self.ledger.length ≤ pool.length := by
  have hInv : PoolIdxInv pool ⟨(drill (Terms.ofPool need pool cover) Agent.start xs).self, []⟩ :=
    drill_preserves (Terms.ofPool need pool cover) W
      (fun σ => PoolIdxInv pool ⟨σ, []⟩)
      (fun σ e _ _ h => learn_ofPool_idxInv need pool cover σ e h)
      xs hxs Agent.start (memSound_start _ W) (poolIdxInv_start pool)
  obtain ⟨idxs, hlen, hnd, hlt, _⟩ := hInv
  have hsub : idxs ⊆ List.range pool.length := fun k hk => List.mem_range.mpr (hlt k hk)
  have hbound := nodup_length_le_of_subset hnd hsub
  rw [List.length_range] at hbound
  exact Nat.le_trans (Nat.le_of_eq hlen.symm) hbound

end PoolLedgerBounds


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

open AnomalonCosmos.TheAleph
open AnomalonCosmos.TheAleph.Aleph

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

section CosmosAssemblyGateBridge

/-- Layer 8 firewall checks in `CosmosAssemblyGate` preserve `AuthorityEffect.none`,
matching the `AlephZero.Stratum.authority = .none` invariant verified along
`AlephZero.unifiedCosmosTrace`. -/
theorem assembly_layer8_agrees_with_alephZero_authority_none (hasGrant : Bool) :
    (CosmosAssemblyGate.evaluateLayer8 true true hasGrant).authority = .none ∧
      (CosmosAssemblyGate.evaluateLayer8 true true hasGrant).tokenMinted = false ∧
      AlephZero.checkCosmosDerivation AlephZero.unifiedCosmosTrace = true ∧
      (∀ st ∈ AlephZero.unifiedCosmosTrace, st.authority = .none) :=
  ⟨(CosmosAssemblyGate.layer8_never_permits_without_verifier true true hasGrant).2,
   CosmosAssemblyGate.layer8_never_mints_token true true hasGrant,
   AlephZero.unifiedCosmosTrace_checked,
   AlephZero.cosmos_authority_none AlephZero.unifiedCosmosTrace AlephZero.unifiedCosmosTrace_checked⟩

/-- Operational `F2` DDC checks accept active `E, I, M, T`, refuse `C`, keep
`AuthorityEffect.none`, leave `OWE-05` open, and match the `TheAleph.Collision`
witness on raw `markFrameBytes`. -/
theorem assembly_ddc_f2_and_owe05_barrier_summary :
    (CosmosAssemblyGate.operationalGate true).owe05 = .openObligation ∧
      AnomalonCosmos.TheAleph.Collision
        CosmosAssemblyGate.MarkCarrierOffer.frame
        CosmosAssemblyGate.MarkCarrierOffer.uniqueFibers
        CosmosAssemblyGate.markOfferUnique
        CosmosAssemblyGate.markOfferCollapsed ∧
      (CosmosAssemblyGate.evaluateDdcPacket ⟨.F2, [.E, .I, .M, .T], false⟩).route = .acceptedF2 ∧
      (CosmosAssemblyGate.evaluateDdcPacket ⟨.F2, [.E, .C, .T], false⟩).route =
        .refusedInactiveLetter :=
  ⟨CosmosAssemblyGate.operationalGate_never_closes_owe05 true,
   CosmosAssemblyGate.raw_bytes_mark_underdetermines_unique_fibers,
   CosmosAssemblyGate.ddc_assembly_f2_packet_accepted,
   CosmosAssemblyGate.ddc_assembly_c_packet_refused⟩

end CosmosAssemblyGateBridge

section GenesisDiscoveriesBridge

/-- Five canonical experimental collisions from `GenesisDiscoveries` block every
total report-to-answer decoder directly via `TheAleph.collision_blocks_decoder`. -/
theorem genesis_discoveries_collisions_block_decoders :
    (AnomalonCosmos.TheAleph.Collision
        GenesisDiscoveries.indexedObservation GenesisDiscoveries.falseFiberCount
        GenesisDiscoveries.recordA GenesisDiscoveries.recordB ∧
      ¬ ∃ dec : (Bool × Bool) → Nat,
        ∀ r, dec (GenesisDiscoveries.indexedObservation r) = GenesisDiscoveries.falseFiberCount r) ∧
    (AnomalonCosmos.TheAleph.Collision
        GenesisDiscoveries.toStanceSummary
        (fun c => (GenesisDiscoveries.withdrawLivId 0 c).bothStand)
        GenesisDiscoveries.cardLiv0Tom1 GenesisDiscoveries.cardTom0Liv1 ∧
      ¬ ∃ dec : GenesisDiscoveries.StanceSummary → Bool,
        ∀ c, dec (GenesisDiscoveries.toStanceSummary c) =
          (GenesisDiscoveries.withdrawLivId 0 c).bothStand) ∧
    (AnomalonCosmos.TheAleph.Collision
        GenesisDiscoveries.wolandVerdict GenesisDiscoveries.writesAppliedRecord
        .current .wrongReference ∧
      ¬ ∃ dec : GenesisDiscoveries.ReplayVerdict → Bool,
        ∀ h, dec (GenesisDiscoveries.wolandVerdict h) =
          GenesisDiscoveries.writesAppliedRecord h) ∧
    (AnomalonCosmos.TheAleph.Collision
        GenesisDiscoveries.b2312Verdict GenesisDiscoveries.b2312ClassifiedCount
        (false, false, true, false) (false, false, true, true) ∧
      ¬ ∃ dec : Bool → Nat,
        ∀ a, dec (GenesisDiscoveries.b2312Verdict a) =
          GenesisDiscoveries.b2312ClassifiedCount a) ∧
    (AnomalonCosmos.TheAleph.Collision
        GenesisDiscoveries.unanchoredDiff GenesisDiscoveries.valueAtZero
        (0, 0, 0) (1, 1, 1) ∧
      ¬ ∃ dec : GenesisDiscoveries.C0Tri → Int,
        ∀ c, dec (GenesisDiscoveries.unanchoredDiff c) =
          GenesisDiscoveries.valueAtZero c) := by
  exact
    ⟨⟨GenesisDiscoveries.indexed_report_collides_on_false_fiber_count.1,
      AnomalonCosmos.TheAleph.collision_blocks_decoder
        GenesisDiscoveries.indexed_report_collides_on_false_fiber_count.1⟩,
     ⟨GenesisDiscoveries.stance_bits_lose_citation_collision.1,
      AnomalonCosmos.TheAleph.collision_blocks_decoder
        GenesisDiscoveries.stance_bits_lose_citation_collision.1⟩,
     ⟨GenesisDiscoveries.woland_verified_collides_with_write.1,
      AnomalonCosmos.TheAleph.collision_blocks_decoder
        GenesisDiscoveries.woland_verified_collides_with_write.1⟩,
     ⟨GenesisDiscoveries.b2312_multiplicity_collision_0010_0011.1,
      AnomalonCosmos.TheAleph.collision_blocks_decoder
        GenesisDiscoveries.b2312_multiplicity_collision_0010_0011.1⟩,
     ⟨GenesisDiscoveries.unanchored_c1_collides_on_value_at_zero.1,
      AnomalonCosmos.TheAleph.collision_blocks_decoder
        GenesisDiscoveries.unanchored_c1_collides_on_value_at_zero.1⟩⟩

/-- Open experimental obligations (`OWE-05`, `DER-9304`, and `WDP` Ch. 06 external
supplies) remain open alongside `CosmosAssemblyGate` and `AlephZero.cosmos_authority_none`. -/
theorem genesis_discoveries_open_obligations_preserve_authority_none :
    GenesisDiscoveries.evalNineBitUplift GenesisDiscoveries.owe05CandidateUplift =
        .refusedUnlicensedLift ∧
      (CosmosAssemblyGate.operationalGate true).owe05 = .openObligation ∧
      (∀ o : GenesisDiscoveries.Der9304Obligation,
        GenesisDiscoveries.der9304ObligationStatus o = .openObligation) ∧
      (∀ o : GenesisDiscoveries.WdpExternalSupplyObligation,
        GenesisDiscoveries.wdpExternalSupplyStatus o = .openObligation) ∧
      AlephZero.checkCosmosDerivation AlephZero.unifiedCosmosTrace = true ∧
      (∀ st ∈ AlephZero.unifiedCosmosTrace, st.authority = .none) :=
  ⟨GenesisDiscoveries.owe05_nine_bit_gate_refuses_lift.2.2.1,
   CosmosAssemblyGate.operationalGate_never_closes_owe05 true,
   GenesisDiscoveries.der9304_open_obligations_stay_open,
   GenesisDiscoveries.wdp_stop_boundary_stays_open,
   AlephZero.unifiedCosmosTrace_checked,
   AlephZero.cosmos_authority_none AlephZero.unifiedCosmosTrace AlephZero.unifiedCosmosTrace_checked⟩

/-- Unified bridge summary for `TheLibraryOfBabel.GenesisDiscoveries`. -/
theorem genesis_discoveries_bridge_summary :
    (GenesisDiscoveries.allBoolRels16.length = 16 ∧
      GenesisDiscoveries.allBoolRels16.filter
        (fun r => r.isIrrefl && r.offDiagInhabited) =
          [GenesisDiscoveries.relD2Rev, GenesisDiscoveries.relD2, GenesisDiscoveries.relS2Bool]) ∧
    (GenesisDiscoveries.owe05CandidateUplift.passCount = 4 ∧
      GenesisDiscoveries.owe05CandidateUplift.failCount = 5 ∧
      GenesisDiscoveries.evalNineBitUplift GenesisDiscoveries.owe05CandidateUplift =
        .refusedUnlicensedLift) ∧
    (GenesisDiscoveries.freshCollapsedPairs GenesisDiscoveries.r2lInitial = [] ∧
      GenesisDiscoveries.r2lInitial.collapsed 0 1 = true) ∧
    (GenesisDiscoveries.rt01Cost [1, 1, 1] = 0 ∧ [1, 1, 1].length = 3) ∧
    (∀ mask : GenesisDiscoveries.Bit4,
      GenesisDiscoveries.maskFiberConstant mask = mask.2.2.1) ∧
    (GenesisDiscoveries.allWolandHistories.length = 16 ∧
      (GenesisDiscoveries.allWolandHistories.filter
        (fun h => GenesisDiscoveries.wolandVerdict h == .verified)).length = 13 ∧
      (GenesisDiscoveries.allWolandHistories.filter
        GenesisDiscoveries.writesAppliedRecord).length = 4) ∧
    ((GenesisDiscoveries.gluingDistinctFilling .square,
      GenesisDiscoveries.gluingTwoColorable .square,
      GenesisDiscoveries.gluingFreePartner .square) = (true, true, false)) ∧
    (GenesisDiscoveries.centeredVel4 GenesisDiscoveries.freeH2 1 0 = (0, 0) ∧
      GenesisDiscoveries.centeredVel4 GenesisDiscoveries.springH2 1 0 = (0, -4)) ∧
    (¬ ∃ dec : (Bool × Bool) → Nat,
      ∀ r, dec (GenesisDiscoveries.indexedObservation r) =
        GenesisDiscoveries.falseFiberCount r) ∧
    (¬ ∃ dec : GenesisDiscoveries.StanceSummary → Bool,
      ∀ c, dec (GenesisDiscoveries.toStanceSummary c) =
        (GenesisDiscoveries.withdrawLivId 0 c).bothStand) ∧
    (¬ ∃ dec : GenesisDiscoveries.ReplayVerdict → Bool,
      ∀ h, dec (GenesisDiscoveries.wolandVerdict h) =
        GenesisDiscoveries.writesAppliedRecord h) ∧
    (¬ ∃ dec : Bool → Nat,
      ∀ a, dec (GenesisDiscoveries.b2312Verdict a) =
        GenesisDiscoveries.b2312ClassifiedCount a) ∧
    (¬ ∃ dec : GenesisDiscoveries.C0Tri → Int,
      ∀ c, dec (GenesisDiscoveries.unanchoredDiff c) =
        GenesisDiscoveries.valueAtZero c) ∧
    (∀ o : GenesisDiscoveries.Der9304Obligation,
      GenesisDiscoveries.der9304ObligationStatus o = .openObligation) ∧
    (∀ o : GenesisDiscoveries.WdpExternalSupplyObligation,
      GenesisDiscoveries.wdpExternalSupplyStatus o = .openObligation) := by
  have hm := GenesisDiscoveries.genesis_discoveries_master_summary
  have hc := genesis_discoveries_collisions_block_decoders
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hc.1.2, hc.2.1.2, hc.2.2.1.2,
    hc.2.2.2.1.2, hc.2.2.2.2.2, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2⟩

end GenesisDiscoveriesBridge

namespace AlephZero

open AnomalonCosmos.TheAleph
open AnomalonCosmos.TheAleph.Aleph

/-- Extended unified bundle uniting the original six strata (`unified_cosmos_six_stratum_bundle`),
PR #1147 `CosmosLadder` + `oneOcc` initiality bridge, `TheAleph` §18 second-order empty-pool climb,
§17 `N`-step radial quadrature & rendezvous dilation, refusal-first specialization, unified run
receipts, `DistinctionKernel` (GLM Part II + Merge Theorem + repaired Stage 1 receipt),
`RsabreakTower` + `RsabreakSnBridge`, `CosmosAssemblyGate`, `PricedObservation` +
`PricedObservationBridge`, and `GenesisDiscoveries` + `GenesisDiscoveriesBridge` (Stages `01`–`08`
and Reading Path Ch. `00`–`06`). -/
theorem unified_cosmos_full_bundle
    {H A : Type} [DecidableEq H] [DecidableEq A]
    (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b)
    (es : List (H × H)) (S : SN.FirstAdmission.FirstAdmissionSystem)
    (hRep : SN.FirstAdmission.T_report S) (hRet : SN.FirstAdmission.T_retain S)
    (hDist : SN.FirstAdmission.T_distinct S) (hRen : SN.FirstAdmission.T_renew S) :
    (checkCosmosDerivation unifiedCosmosTrace = true ∧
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
        (CochainGluing.certifyGluing CochainGluing.twistedOneCochain).authority = .none)) ∧
    ((∀ a : CosmosLadder.Mark, CosmosLadder.dif a a = false) ∧
      (∃ r₁ r₂ : CosmosLadder.Reading,
        Collision CosmosLadder.observe CosmosLadder.Reading.carrier r₁ r₂) ∧
      CosmosLadder.escalation ⟨false, false, false, false⟩ = true ∧
      CosmosLadder.injured CosmosLadder.bodyBudget CosmosLadder.conflictCost 7 ∧
      ¬ CosmosLadder.injured CosmosLadder.bodyBudget CosmosLadder.conflictCost 1) ∧
    ((let step := fun k =>
        let g := climbFromEmptyPool parity (pairsWith world4 world4) k
        (g.pool.length, g.learner.self.features.length,
          g.learner.residual.length, gaps parity world4 g.learner)
      [step 0, step 1, step 2, step 3, step 4] =
        [(0, 0, 0, 8), (1, 1, 0, 4), (2, 2, 0, 2), (3, 3, 0, 0), (3, 3, 0, 0)]) ∧
      (∀ (σ : PoolAleph H) (e : H × H), poolVerdict need pool σ e ≠ .refused)) ∧
    (rendezvousExactBracket 123 205000 = (3567, 3605) ∧
      7 * (1000 + 3605) < 29000 + 5945 ∧
      (practiceReceipt (Terms.byNeed parity) twoPasses).toRunReceipt =
        ⟨.listingConsult, 8, 1, 0, 1, 8, 0⟩ ∧
      (memoryReceipt (Terms.byNeed parity) twoPasses).toRunReceipt =
        ⟨.memoryOnly, 8, 1, 1, 1, 8, 0⟩) ∧
    (WitnessedDifference.Beginning.Forced WitnessedDifference.Beginning.beginningBill
        (fun P => P.a ≠ P.b) ∧
      (∃ h : WitnessedDifference.PointedInitiality.Hom
          WitnessedDifference.Beginning.oneOcc CosmosLadder.markPtdRel,
        (∀ h' : WitnessedDifference.PointedInitiality.Hom
            WitnessedDifference.Beginning.oneOcc CosmosLadder.markPtdRel, h' = h) ∧
        (∀ x y : WitnessedDifference.Beginning.oneOcc.X, h.f x = h.f y → x = y)) ∧
      (∃ S' : DistinctionKernel.Setting, DistinctionKernel.PredA S' ∧ ¬ DistinctionKernel.PredBs S') ∧
      (∃ S' : DistinctionKernel.Setting, DistinctionKernel.PredA S' ∧ ¬ DistinctionKernel.PredBc S') ∧
      ((∀ S' : DistinctionKernel.Setting, DistinctionKernel.PredA S' → DistinctionKernel.LocatedDec S') →
        ∀ p : Prop, p ∨ ¬ p) ∧
      ((let hereU0 : U0.KeepEndorsement.History :=
          [⟨1, 1, ⟨.tom, 7, .privateReview⟩, .keep⟩, ⟨0, 1, ⟨.liv, 7, .privateReview⟩, .keep⟩]
        DistinctionKernel.Warrant [.left, .right]
          (fun p c => OmegaCodex.U1.LocalContactWarrant.ownContact p c)
          OmegaCodex.U1.LocalContactWarrant.bothClosed OmegaCodex.U1.LocalContactWarrant.live ∧
        DistinctionKernel.Warrant [()] (fun _ h => DistinctionKernel.retainRecord h)
          (fun h => U0.KeepEndorsement.joint 7 .privateReview
            (([] : List DistinctionKernel.EndorsementEvent).foldl
              DistinctionKernel.advanceRecord h) = true) hereU0 ∧
        DistinctionKernel.Warrant [()]
          (fun _ m => (m.verified, m.executor, m.pinnedTip))
          (fun m => DistinctionKernel.mandateValid 7 20 m = true) ⟨1, 7, 20, true⟩) ∧
       (NoOutside.certNegC ⟨Represented.genesis, [[[0, 1]], [[0, 1]]]⟩ 0 1 = true ∧
        Represented.sepB [0] 0 1 = true)) ∧
      ((DistinctionKernel.runCosmos id DistinctionKernel.evTwoMarks).wrongs = 1 ∧
        (DistinctionKernel.runCosmos id DistinctionKernel.evTwoMarks).state.features.length = 1 ∧
        obstructions (Terms.byNeed id) [false, true]
          (DistinctionKernel.runCosmos id DistinctionKernel.evTwoMarks).state = 0 ∧
        obstructions (Terms.byNeed id) [false, true] bare = 2)) ∧
    ((∀ a b : RsabreakTower.GI,
        Aleph001.giToSnGauss (RsabreakTower.GI.mul a b) =
          SN.SnComplex.gMul (Aleph001.giToSnGauss a) (Aleph001.giToSnGauss b)) ∧
      (∀ M q r : Nat, 0 < M → r < M →
        Aleph001.giToSnGauss (RsabreakTower.chiOverlapNum M (q * M + r)) =
          Aleph001.giToSnGauss (RsabreakTower.gNum M q r)) ∧
      ((∀ g b : Int, b = 3 * g →
          RsabreakTower.goodOut g b = 2 * (g + b) ∧ RsabreakTower.badOut g b = 0) ∧
        ((RsabreakTower.bipartiteCountK5 = 376 ∧ 1024 - RsabreakTower.bipartiteCountK5 = 648) ∧
         (35 : Nat) ≠ 39 ∧
         Collision RsabreakTower.bitLen RsabreakTower.smallerFactor 35 39 ∧
         Collision RsabreakTower.torusSyndrome RsabreakTower.torusLoops 0 5 ∧
         ¬ ∃ decode : (Bool × Bool × Bool × Bool) → Bool × Bool,
            ∀ e, decode (RsabreakTower.torusSyndrome e) = RsabreakTower.torusLoops e)) ∧
      ((∀ y : Int, RsabreakTower.p2_378 y % 4 = if y % 2 = 0 then 1 else 0) ∧
        (∀ y1 y2 : Int,
          RsabreakTower.trunc2_378 y1 y2 % 4 =
            (RsabreakTower.p2_378 y1 * RsabreakTower.p2_378 y2) % 4)) ∧
      (∀ (T : RsabreakTower.DiscreteIspTower) (b k : Nat) (u : T.K (b + k)),
        RsabreakTower.sumSigns k (fun s => T.normSq b (T.Vs b k s u)) ≤
          2 ^ k * T.normSq (b + k) u)) ∧
    ((CosmosAssemblyGate.operationalGate true).owe05 = .openObligation ∧
      CosmosAssemblyGate.cosmosAssemblyStarLinks.all CosmosAssemblyGate.wellFormedLink = true ∧
      (∀ p : CosmosAssemblyGate.DdcPacket,
        (CosmosAssemblyGate.evaluateDdcPacket p).authority = .none) ∧
      (CosmosAssemblyGate.evaluateDdcPacket ⟨.F2, [.E, .I, .M, .T], false⟩).route = .acceptedF2 ∧
      (CosmosAssemblyGate.evaluateDdcPacket ⟨.F2, [.E, .C, .T], false⟩).route =
        .refusedInactiveLetter ∧
      (∀ b1 b2 b3 : Bool, (CosmosAssemblyGate.evaluateLayer8 b1 b2 b3).tokenMinted = false) ∧
      ((CosmosAssemblyGate.evaluateLayer8 true true true).decision = .routeRefused ∧
        (CosmosAssemblyGate.evaluateLayer8 true true true).refusal =
          .externalGrantVerifierUnavailable) ∧
      (let D : Bool → Bool → Unit := fun _ _ => ()
       let Z : Unit → Prop := fun _ => True
       CosmosAssemblyGate.Sameness D Z false true ∧ (false : Bool) ≠ true ∧
         CosmosAssemblyGate.Nothingness D Z (fun _ => True)) ∧
      (CosmosAssemblyGate.cosmosAssemblyLiveSummary.collisionDetected = true ∧
        CosmosAssemblyGate.cosmosAssemblyLiveSummary.threeWindowIncompatible = true ∧
        CosmosAssemblyGate.cosmosAssemblyLiveSummary.lggrDefect = -1 ∧
        CosmosAssemblyGate.cosmosAssemblyLiveSummary.f2Accepted = true ∧
        CosmosAssemblyGate.cosmosAssemblyLiveSummary.cRefused = true ∧
        CosmosAssemblyGate.cosmosAssemblyLiveSummary.layer8NoGrant = .routeClosedResidual ∧
        CosmosAssemblyGate.cosmosAssemblyLiveSummary.layer8Grant = .routeRefused ∧
        CosmosAssemblyGate.cosmosAssemblyLiveSummary.owe05 = .openObligation ∧
        CosmosAssemblyGate.cosmosAssemblyLiveSummary.openWdpObligations = 5)) ∧
    (((∀ {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
          (inst : OmegaCodex.PricedObservation.Instance n k P A M),
          OmegaCodex.PricedObservation.adaptiveOpt inst ≤
            OmegaCodex.PricedObservation.fixedOpt inst) ∧
        (OmegaCodex.PricedObservation.adaptiveOpt OmegaCodex.PricedObservation.Witness.fourState = .fin 4 ∧
          OmegaCodex.PricedObservation.fixedOpt OmegaCodex.PricedObservation.Witness.fourState = .fin 7 ∧
          (4 : Nat) < 7) ∧
        OmegaCodex.PricedObservation.fixedOpt OmegaCodex.PricedObservation.Witness.fano = .fin 3 ∧
        (OmegaCodex.PricedObservation.fixedOpt OmegaCodex.PricedObservation.Witness.submittedInfeasible = .inf ∧
          OmegaCodex.PricedObservation.adaptiveOpt OmegaCodex.PricedObservation.Witness.submittedInfeasible = .inf)) ∧
      ((¬ ∃ S : OmegaCodex.PricedObservation.Suite 3,
          OmegaCodex.PricedObservation.Sufficient OmegaCodex.PricedObservation.Witness.submittedInfeasible S) ∧
        (¬ ∃ σ : Nat → OmegaCodex.PricedObservation.Tree 3 Nat,
          OmegaCodex.PricedObservation.ReportFirstCorrect OmegaCodex.PricedObservation.Witness.submittedInfeasible σ) ∧
        (¬ ∃ d : Nat → Nat, ∀ z : Fin 8,
          d (OmegaCodex.PricedObservation.Witness.submittedInfeasible.report z) =
            OmegaCodex.PricedObservation.Witness.submittedInfeasible.question z))) ∧
    ((GenesisDiscoveries.allBoolRels16.length = 16 ∧
        GenesisDiscoveries.allBoolRels16.filter
          (fun r => r.isIrrefl && r.offDiagInhabited) =
            [GenesisDiscoveries.relD2Rev, GenesisDiscoveries.relD2, GenesisDiscoveries.relS2Bool]) ∧
      (GenesisDiscoveries.owe05CandidateUplift.passCount = 4 ∧
        GenesisDiscoveries.owe05CandidateUplift.failCount = 5 ∧
        GenesisDiscoveries.evalNineBitUplift GenesisDiscoveries.owe05CandidateUplift =
          .refusedUnlicensedLift) ∧
      (GenesisDiscoveries.freshCollapsedPairs GenesisDiscoveries.r2lInitial = [] ∧
        GenesisDiscoveries.r2lInitial.collapsed 0 1 = true) ∧
      (GenesisDiscoveries.rt01Cost [1, 1, 1] = 0 ∧ [1, 1, 1].length = 3) ∧
      (∀ mask : GenesisDiscoveries.Bit4,
        GenesisDiscoveries.maskFiberConstant mask = mask.2.2.1) ∧
      (GenesisDiscoveries.allWolandHistories.length = 16 ∧
        (GenesisDiscoveries.allWolandHistories.filter
          (fun h => GenesisDiscoveries.wolandVerdict h == .verified)).length = 13 ∧
        (GenesisDiscoveries.allWolandHistories.filter
          GenesisDiscoveries.writesAppliedRecord).length = 4) ∧
      ((GenesisDiscoveries.gluingDistinctFilling .square,
        GenesisDiscoveries.gluingTwoColorable .square,
        GenesisDiscoveries.gluingFreePartner .square) = (true, true, false)) ∧
      (GenesisDiscoveries.centeredVel4 GenesisDiscoveries.freeH2 1 0 = (0, 0) ∧
        GenesisDiscoveries.centeredVel4 GenesisDiscoveries.springH2 1 0 = (0, -4)) ∧
      (¬ ∃ dec : (Bool × Bool) → Nat,
        ∀ r, dec (GenesisDiscoveries.indexedObservation r) =
          GenesisDiscoveries.falseFiberCount r) ∧
      (¬ ∃ dec : GenesisDiscoveries.StanceSummary → Bool,
        ∀ c, dec (GenesisDiscoveries.toStanceSummary c) =
          (GenesisDiscoveries.withdrawLivId 0 c).bothStand) ∧
      (¬ ∃ dec : GenesisDiscoveries.ReplayVerdict → Bool,
        ∀ h, dec (GenesisDiscoveries.wolandVerdict h) =
          GenesisDiscoveries.writesAppliedRecord h) ∧
      (¬ ∃ dec : Bool → Nat,
        ∀ a, dec (GenesisDiscoveries.b2312Verdict a) =
          GenesisDiscoveries.b2312ClassifiedCount a) ∧
      (¬ ∃ dec : GenesisDiscoveries.C0Tri → Int,
        ∀ c, dec (GenesisDiscoveries.unanchoredDiff c) =
          GenesisDiscoveries.valueAtZero c) ∧
      (∀ o : GenesisDiscoveries.Der9304Obligation,
        GenesisDiscoveries.der9304ObligationStatus o = .openObligation) ∧
      (∀ o : GenesisDiscoveries.WdpExternalSupplyObligation,
        GenesisDiscoveries.wdpExternalSupplyStatus o = .openObligation)) := by
  refine ⟨unified_cosmos_six_stratum_bundle need pool cover es S hRep hRet hDist hRen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Aleph001.genesis_discoveries_bridge_summary⟩
  · exact ⟨CosmosLadder.dif_irrefl, cosmos_carrier_underspecified_is_collision,
      CosmosLadder.escalation_closed, CosmosLadder.weakest_injured, CosmosLadder.strong_uninjured⟩
  · exact ⟨receipt_climb_from_empty_pool, ofPool_never_refuses need pool cover⟩
  · exact ⟨rendezvous_123_exact_enclosure, spaceship_rendezvous_dilation.2.2.2.2.2.2.2.1,
      receipt_unified_modes.1, receipt_unified_modes.2⟩
  · refine ⟨WitnessedDifference.Beginning.ne_forced, CosmosLadder.cosmosLadder_mark_is_oneOcc_hom,
      DistinctionKernel.A_does_not_imply_Bs, DistinctionKernel.A_does_not_imply_Bc,
      DistinctionKernel.em_of_uniform_located_realization, ?_,
      DistinctionKernel.receipt_two_marks_repaired⟩
    have hm := DistinctionKernel.one_warrant_three_witnesses (fun c => c.1 && c.2) 7
      .privateReview []
      [⟨1, 1, ⟨.tom, 7, .privateReview⟩, .keep⟩, ⟨0, 1, ⟨.liv, 7, .privateReview⟩, .keep⟩]
      (by decide) 7 20 ⟨1, 7, 20, true⟩ (by decide)
    exact ⟨⟨hm.1.1, hm.2.1.1, hm.2.2.1⟩, hm.2.2.2.2⟩
  · exact ⟨Aleph001.giToSnGauss_mul, Aleph001.openai_279_lemma32_in_snGauss,
      ⟨RsabreakTower.openai_279_exact_quarter_amplification,
       ⟨RsabreakTower.rsb02_five_vertex_bipartite_census, by decide,
        RsabreakTower.rsb05_bitlen_collision.2.2.2.2,
        RsabreakTower.rsb06_syndrome_collision.2.2,
        RsabreakTower.rsb06_syndrome_blocks_loop_decoder⟩⟩,
      ⟨RsabreakTower.openai_378_lemma51_p2_mod4, RsabreakTower.openai_378_lemma52_trunc2_mod4⟩,
      RsabreakTower.DiscreteIspTower.sum_normSq_Vs_le⟩
  · exact ⟨CosmosAssemblyGate.operationalGate_never_closes_owe05 true,
      CosmosAssemblyGate.cosmosAssemblyStarLinks_wellFormed,
      CosmosAssemblyGate.ddc_authority_always_none,
      CosmosAssemblyGate.ddc_assembly_f2_packet_accepted,
      CosmosAssemblyGate.ddc_assembly_c_packet_refused,
      CosmosAssemblyGate.layer8_never_mints_token,
      CosmosAssemblyGate.layer8_supplied_grant_refused_unavailable true true,
      CosmosAssemblyGate.sameness_does_not_entail_eq,
      CosmosAssemblyGate.cosmosAssemblyLiveSummary_sound⟩
  · exact ⟨Aleph001.priced_observation_adaptive_vs_fixed_witness,
      Aleph001.badPair_blocks_suite_strategy_and_decoder OmegaCodex.PricedObservation.Witness.submitted_badPair⟩

end AlephZero

end AnomalonCosmos.TheLibraryOfBabel.Aleph001
/-! ## 20. Axiom report (exhaustive, machine-generated: one entry per non-private declaration) -/

#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.Mark
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.dif
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.dif_irrefl
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.Atom
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.RawStream
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.pairStream
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.Reading
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.observe
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.carrier_underspecified
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.near
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.D
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.D_irrefl
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.g3_not_transitive
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.collision4into3
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.pigeon10into3
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.disagree
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.same_ancestry_zero_disagreement
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.zero_disagreement_with_all_wrong
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.uF1
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.uF2
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.passes
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.veto_deadlock
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.Regime
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.escalation
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.escalation_closed
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.control1_peace
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.control2_peace
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.control3_peace
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.control4_peace
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.injured
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.conflictCost
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.bodyBudget
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.weakest_injured
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.strong_uninjured
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.markPtdRel
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.markPtdRel_bill
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CosmosLadder.cosmosLadder_mark_is_oneOcc_hom
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.cosmos_carrier_underspecified_is_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.Receipt
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.markBytes
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.malformedBytes
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.receive
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.receive_exact
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.refused_frame_none
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.malformed_bytes_refused
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.inscription
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.Ends
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.U0
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.PairLabel
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.SamePair
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.UnorderedOccurrence
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.Ends.ofLabel
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.boolModel
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.TwoPointCarrier
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.floor_has_two_ends
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.decidable_two_ends_supply_floor
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.carrier_pair_has_unique_occurrence
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.inscription_underdetermines_floor
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.Denotes
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.interpreted_pair_seed_has_unique_occurrence
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.literal_does_not_denote_on_bool
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.UniqueFibers
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.Licensed
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.licensed_iff_received_scope_and_unique_fibers
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.licensed_has_unique_occurrence
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.flip_preserves_license
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.acceptsIndexed
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.check_indexed_iff_licensed
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.PtdRel
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.Hom
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.hom_ext
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.idH
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.comp
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.Initial
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.D2
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.S2
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.d2
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.s2
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.loop
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.Irrefl
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.d2_initial
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.initial_unique
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.initial_unique_endo
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.d2_unique_endo
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.d2_map_injective
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.s2_no_hom_to_d2
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.d2_map_not_injective_into_loop
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.qRel
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.quiver_token
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.quiver_irrefl_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.endS
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.endT
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.own_ends_noloop
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.glue
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.IsEnd
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.Supported
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.oneOcc
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.oneOcc_initial
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.oneOcc_iso_d2
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.twoOcc
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.twoOccA
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.twoOccB
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.twoOcc_not_initial
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.Forced
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.beginningBill
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.oneOcc_bill
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.ne_forced
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.beginning_embeds
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.step_oneway
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.step_carries_beginning
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.inducedRel
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.inducedRel_irrefl
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.inducedPtdRel
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.uniqueFibers_twoPointCarrier
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.licensed_induced_initial
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.licensed_induced_iso_oneOcc_and_d2
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.licensed_models_beginning_and_iso_oneOcc
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.acceptsIndexed_models_beginning
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.indexed_unit_relation_and_profile_irrefl_obstruction
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.bytes_underdetermine_occurrence
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.dropping_unique_fibers_collapses_relation
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.PreGenesisOffer
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.preGenesisHistoryX
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.preGenesisHistoryY
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.pregenesis_running_pair
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.DiffKernel
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.kernelOfReport
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.unit_diffKernel_empty
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.licensed_nonempty_diffKernel
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.FiberConstantOn
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.recon
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.ReportImage
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.find?_cons_true
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.find?_cons_false
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.find?_of_mem
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.find?_eq_none_iff'
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.option_get_of_eq_some
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.recon_of_fiberConstant
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.fiberConstant_of_recon
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.listed_history_report_criterion
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.recon_eq_none_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.recon_eq_none_of_off_image
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.off_image_of_recon_eq_none
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.recon_unique
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.listed_factor_exists
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.PreGenesis.listed_receipt_check_examples
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.IsApart
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.no_report_in_empty_expr
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.FirstAdmissionSystem
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.T_report
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.T_retain
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.T_distinct
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.T_renew
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.first_four_terms_force_second_distinct_report
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.HaltsAtMostOne
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.cmDropReportEmpty
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.cm_fa_drop_report_empty
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.cmDropRetainExternal
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.cm_fa_drop_retain_external
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.cmDropDistinctRebind
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.cm_fa_drop_distinct_rebind
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.cmDropRenewOneShot
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.cm_fa_drop_renew_one_shot
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.cmDropReportOnlySingleton
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.cm_fa_drop_report_only_singleton
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.ReportTask
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.Obstruction
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.Eliminable
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.not_eliminable_of_obstruction
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.Stage
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.LawfulLift
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.Resolves
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.ExtensionClass
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.EvolutionStep
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.WitnessTower
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.HasCapacity
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.fin_pigeonhole
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.ch03_alone_no_demand
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.empty_expr_no_lawful_lift_to_unit
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.ch03_counting_obstruction_at_stage
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.ch03MinimalCountingStep
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.FirstAdmission.ch03_counting_forces_minimal_lift
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.Tally
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tZero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tOne
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tTwo
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tThree
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tally_sep
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tally_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tally_ind
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyRec
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyRec_empty
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyRec_extend
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tally_initial
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tally_ne_isApart
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tAdd
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tAdd_empty_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tAdd_extend_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tAdd_empty_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tAdd_extend_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tAdd_assoc
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tAdd_comm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tAdd_cancel_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tAdd_cancel_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tAdd_eq_empty_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tMul
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tMul_empty_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tMul_extend_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tMul_empty_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tMul_extend_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tMul_comm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tMul_one_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tMul_one_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tMul_distrib_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tMul_distrib_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tMul_assoc
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tMul_eq_empty_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.TallyLt
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyLt_irrefl
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyLt_not_lt_empty
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyLt_trans
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyLt_extend_self
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyLt_of_add_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyLt_of_lt_extend
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyLt_extend_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.RepList
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.MemList
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.Distinct
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.Repertoire
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.Mem
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.repNil
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.repAdmit
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.repListCount
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.repCount
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.repCount_swap
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.repListRemove
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.memList_remove_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.distinct_remove
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.repListCount_remove
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.repListCount_ext
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.repCount_ext
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.rep013
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.cm_repertoire_013_contains_own_count
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.towerAux
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tower
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tower_mem_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.repCount_tower
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.not_mem_tower
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.zero_distinct_from_occurrence_of_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.admit_answers_preceding
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.renewed_demand
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.PointedEndo
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.D_sep
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.D_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.D_gen
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.bNat_sufficient
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.cmCycle
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.cm_drop_sep_cycle
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.cmFixedPoint
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.cm_drop_inj_fixedpoint
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.cmExtraCopy
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.cm_drop_gen_extra_copy
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.partialStepFin3
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.cm_missing_extension
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.repTwoTokens
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.reboundMeaning
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.cm_rebinding_meaning
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.collapsedRep
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.cm_erasing_distinctions
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.cm_frozen_snapshot
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.cm_idempotent_addition
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.pigeonhole_fin
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.pigeonhole_lt
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.natToTally
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.natToTally_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.ch03_bridge_tower_exact_obstruction
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.sep_and_inj_force_no_fin
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.g1_exact_threshold
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.UnaryGlyph
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.encodeUnary
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.encodeUnary_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.encodeUnary_prefix_free
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.bitsToFin
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.bitsToFin_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.g3_binary_width_lower_bound
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyToNat
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyToNat_natToTally
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.natToTally_tallyToNat
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyToNat_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tallyToNat_mul
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnNat.tally_iso_nat
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.tally_no_neg_one
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.tally_balance_obstructed
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.BalPair
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balEquiv
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balEquiv_refl
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balEquiv_symm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balEquiv_trans
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.boolBalRel
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.cm_noncancellative_trans_fails
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balEquiv_shift
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balSetoid
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.BalInt
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMk
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMk_sound
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balRecord_distinct_same_balance
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bZero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bOne
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bTwo
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bNegOne
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balAdd_respects
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bAdd
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balNeg_respects
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bNeg
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bAdd_mk
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bNeg_mk
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bAdd_zero_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bAdd_zero_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bAdd_assoc
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bAdd_comm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bAdd_neg_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bAdd_neg_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bNeg_bNeg
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bNeg_bAdd
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bAdd_cancel_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bAdd_cancel_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balMulPair
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balMulPair_comm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balMul_respects_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balMul_respects
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul_mk
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul_comm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul_zero_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul_zero_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul_one_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul_one_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul_distrib_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul_distrib_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul_assoc
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul_neg_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul_neg_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.embedTally
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.embedTally_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.embedTally_one
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.embedTally_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.embedTally_mul
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.embedTally_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balInt_is_difference
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balInt_solves_all_balances
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.GroupStruct
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.group_cancel_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.group_cancel_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.group_neg_unique
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.group_neg_add_rev
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.group_neg_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.tally_hom_comm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.tally_hom_comm_neg
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.tally_hom_neg_comm_neg
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balInt_universal_property
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.SignedInt
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.normalizePair
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.normalizePair_add_cancel
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.normalizePair_respects
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balIntToSigned
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.signedToBalInt
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balIntToSigned_signedToBalInt
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.signedToBalInt_normalizePair
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.signedToBalInt_balIntToSigned
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balInt_ne_isApart
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul_self_eq_embedTally
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balInt_mul_eq_zero_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bMul_self_eq_zero_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balInt_sq_add_sq_eq_zero_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balInt_no_sqrt_neg_one
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.TallyExtension
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.I_assoc
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.I_inv
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.I_hom
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.I_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.I_gen
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.group_generated_by_tally_is_comm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bInt_sufficient
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.tallyParity
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.tallyParity_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.cmIntZ2
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.cm_int_drop_inj_z2
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.fin3Add
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.fin3Neg
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.tallyMod3
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.tallyMod3_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.cmIntZ3
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.cm_int_drop_inj_z3
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.cmIntTally
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.cm_int_drop_inv_tally
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.cmIntExtraGen
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.cm_int_drop_gen_extra
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.cmIntShifted
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.cm_int_drop_hom_shifted
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bAddTweaked
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bAddTweaked_nonneg_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.bAddTweaked_zero_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.cmIntNonAssoc
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.cm_int_drop_assoc_loop
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.SignedUnaryGlyph
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.encodePosUnary
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.encodePosUnary_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.encodePosUnary_prefix_free
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.encodeSignedUnaryAux
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.encodeSignedUnary
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.encodeSignedUnaryAux_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.encodeSignedUnaryAux_prefix_free
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.encodeSignedUnary_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.neg_one_not_in_tally_image
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.encodePairUnaryAux
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.encodePairUnary
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.encodePairUnaryAux_prefix_free
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.encodePairUnary_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.symmetricRange
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.symmetricRange_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balIntToInt
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.intToBalInt
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balIntToInt_intToBalInt
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.intToBalInt_balIntToInt
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balIntToInt_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balIntToInt_neg
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balIntToInt_mul
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balIntToInt_embed
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnInt.balInt_iso_int
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.SnGauss
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.snGauss_ext
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.snGauss_ne_isApart
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gZero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gOne
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gI
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gAdd
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gNeg
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.bSub
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gMul
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gConj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gNorm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gAdd_assoc
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gAdd_comm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gAdd_zero_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gAdd_zero_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gAdd_neg_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gAdd_neg_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gMul_comm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gMul_zero_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gMul_zero_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gMul_one_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gMul_one_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gMul_distrib_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gMul_distrib_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gMul_assoc
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.embedInt
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.embedInt_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.embedInt_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.embedInt_one
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.embedInt_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.embedInt_mul
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.embedInt_neg
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gI_sq_add_one
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gI_sq_eq_neg_one
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gConj_involutive
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gConj_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gConj_mul
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gMul_conj_eq_norm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gNorm_mul
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.gNorm_eq_zero_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.snGauss_no_zero_divisors
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.snGauss_no_half
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.CommRingStruct
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.snGauss_universal_property
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.IntRingExtension
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.C_hom
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.C_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.C_quad
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.C_gen
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.bGauss_sufficient
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.fin5Ring
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.balIntMod5
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.cmGaussZ5
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.cm_gauss_drop_inj_z5
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.dualRing
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.cmGaussDual
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.cm_gauss_drop_quad_dual
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.snGaussRing
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.prodGaussRing
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.cmGaussProd
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.cm_gauss_drop_gen_prod
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.swapZeroOne
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.swapZeroOne_involutive
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.cmGaussSwappedHom
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.cm_gauss_drop_hom_swapped
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.SignedGaussGlyph
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.toGaussGlyph
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.map_toGaussGlyph_prefix_free
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.encodeSignedGauss
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.encodeSignedGauss_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.imaginary_unit_not_in_integer_image
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.encodePairGauss
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnComplex.encodePairGauss_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.gOne_ne_gZero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.gTwo_ne_gZero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.gMul_cancel_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.gMul_ne_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.gConj_eq_zero_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.GaussFracRaw
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qEquiv
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qEquiv_refl
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qEquiv_symm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qEquiv_trans
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.fin6Equiv
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.cm_zero_divisor_localization_trans_fails
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qSetoid
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.SnGaussRat
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMk
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMk_sound
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qRecord_distinct_same_ratio
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qEqBool
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qEqBool_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.snGaussRat_ne_isApart
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.embedGauss
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qZero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qOne
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qI
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qTwo
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qHalf
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qAdd
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qNeg
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qSub
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMul
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qInv
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qDiv
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qConj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qNorm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qAdd_comm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qAdd_zero_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qAdd_zero_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qAdd_assoc
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qAdd_neg_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qAdd_neg_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMul_comm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMul_assoc
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMul_one_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMul_one_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMul_zero_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMul_zero_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMul_distrib_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMul_distrib_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qOne_ne_qZero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMul_inv_right
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMul_inv_left
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.snGaussRat_no_zero_divisors
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.embedGauss_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.embedGauss_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.embedGauss_one
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.embedGauss_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.embedGauss_neg
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.embedGauss_mul
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qI_sq_add_one
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.snGaussRat_resolves_half
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.snGaussRat_solves_all_nonzero_div
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qRat_real_den_rep
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qConj_involutive
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qConj_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qConj_mul
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qMul_conj_eq_norm
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qNorm_mul
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.qNorm_eq_zero_iff
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.snGaussRatRing
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.snGaussRat_universal_property
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.GaussLocExtension
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.Q_hom
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.Q_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.Q_inv
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.Q_gen
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.bGaussRat_sufficient
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.cmQRatGauss
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.cm_qrat_drop_inv_gauss
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.unitRing
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.cmQRatUnit
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.cm_qrat_drop_inj_zero_ring
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.prodGaussRatRing
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.cmQRatProd
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.cm_qrat_drop_gen_prod
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.swapGaussOneNegOne
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.swapGaussOneNegOne_involutive
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.swapGaussOneNegOne_ne_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.cmQRatSwappedHom
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.cm_qrat_drop_hom_swapped
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.gNorm_toInt_pos
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.gaussRatCanonTuple
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.gaussRatCanonTuple_respects
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.gaussRatToCanon
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.canonToGaussRat
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.canonToGaussRat_gaussRatToCanon
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.gaussRatToCanon_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.SignedGaussRatGlyph
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.toGaussRatGlyph
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.map_toGaussRatGlyph_prefix_free
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.encodeSignedGaussRat
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.encodeSignedGaussRat_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.half_not_in_gaussian_integer_image
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.encodePairGaussRat
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.encodePairGaussRat_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.nat_no_sqrt_two
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.snGaussRat_no_sqrt_two
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.heronStep
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnGaussRat.heron_step_residual
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.lawfulLift_sectionLaw
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.lawfulLift_embed_inj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.lawfulLift_retract_off_image_none
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.lawfulLift_preservesPrior
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.capacity_lower_bound_of_resolves
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.no_zeroCost_lift_unit_to_bool
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.oracle_sum_cheat_blocked_by_zeroCost_surj
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.rule1_elimination_nonvacuous
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.repCompat_blocks_obstruction_resolution
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.eliminate_not_minimalLift
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.minimalLift_rules_out_zero_cost
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.minimalLift_cost_unique
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.uncertified_unit_to_fin4_lawfulLift
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.CertifiedStage
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.certifiedStage_hasCapacity
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.certified_unit_to_fin4_rejected_under_id_cap
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.certified_fin4_resolves_at_cap4
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.retract_forget_divergence_witness
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.ForgetEmbedCompat
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.forget_embed_and_zeroCost_forces_repCompat
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.forget_embed_and_zeroCost_blocks_obstruction_resolution
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.image_restricted_forget_embed_allows_rule1_split
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.resolves_not_implies_eliminable_empty
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.SigmaRepImage
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.witness_carrying_image_has_decoder
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.len_replicate
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.zero_fresh_glyph_unary_word_control
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.off_image_withdrawal_underdetermined
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.pow2
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.pow2_ge_succ
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.pow2_pos
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.pow2_mono
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.pow2_ge_double
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.tower_strict
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.pow2_gap'
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.pow2_gap
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.UofS
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.GlmMove
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.glmCost
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.eliminate_floor
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.eliminate_loses_patterns
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.eliminate_shrinks_backlog
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.U_step_up
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.lift_grows_debt
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.cost0_cannot_win
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.SubsetSchedule
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.subset_cap_counterexample_three_way
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.frugal
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.U
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.U_ground_one
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.S_one_forced
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.S_two_forced
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.S_three_range
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.S_ge_one
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.S_ge_id
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.U_min_frugal
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.U_grows
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.frugal_delta
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.greedyS
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.greedy
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.greedy_delta
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.maxLen
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.maxLen_ge
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.extendFinList
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.glm_diagonal
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.unbounded_list_violates_hasCapacity_id
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.glyphTally
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.sumAddedGlyphs
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.glyphTally_eq_init_plus_sum
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.greedyTieRepA
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.greedyTieRepB
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.lookahead_beats_greedy_tie
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.fin3_maximal_injective_stabilizes
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.cantor_no_surjection
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.cantor_demand_driver_step
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.cosmos_g39_tuples_disagree
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.mssn_reading_symmetry_off_line_zeros
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnTowerData.mssn_reading_nonunique_factorization_2_3
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.CarrierBoundary.irrefl_witness_ne
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.CarrierBoundary.no_witness_on_subsingleton
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.CarrierBoundary.D2
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.CarrierBoundary.oriented_rigid
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.CarrierBoundary.S2
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.CarrierBoundary.swap_is_S2_automorphism
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.CarrierBoundary.swapInvariant_classifier_cannot_separate
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.ReportBoundary.FiberConstant
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.ReportBoundary.reportSetoid
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.ReportBoundary.ReportQuotient
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.ReportBoundary.reportClass
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.ReportBoundary.shadow_collision_blocks_total_decoder
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.ReportBoundary.shadow_factorization_implies_fiber_invariance
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.ReportBoundary.shadow_quotient_descent_iff_fiber_invariance
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.ReportBoundary.shadow_coarsening_cannot_repair_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.ReportBoundary.shadow_augmentation_must_separate_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.ReportBoundary.shadow_derived_augmentation_cannot_repair_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.AuthorityEffect
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.SLevel
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.SLevel.declaredMass
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.LicensedLift
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.licensed_lift_forces_next_level
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.licensed_lift_consumes_budget
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.licensed_lift_not_silent_on_declared_structure
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.RawSeed
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.TypedPacket
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.Fidelity
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.PacketizationContract
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.packetization_contract_preserves_fidelity
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.packetization_contract_no_authority
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.PromptWorld
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.packetShape
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.semanticTruth
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.packet_shape_forgets_semantic_truth
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.TowerProfile
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.TowerProfile.coord
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.deltaTwoTower
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.deltaTower
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positiveDeltaTower
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.delta_tower_first_coordinate
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_delta_tower_first_coordinate
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_delta_tower_has_positive_step
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_delta_tower_family_injective_first_coordinate
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.distinct_positive_delta_towers_have_distinct_first_coordinates
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_delta_tower_index_one_is_delta_two
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_delta_tower_packet_game_index_iff_first_coordinate_two
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.delta_tower_first_coordinate_injective
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.distinct_delta_towers_have_distinct_first_coordinates
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.delta_tower_is_delta_two_iff_first_coordinate_two
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.tower_step_law
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_delta_tower_step_law
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.delta_two_tower_step
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_delta_step_strict
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_delta_no_terminal_coordinate
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.same_base_first_coordinate_equal_forces_delta_equal
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.TowerZetaFamily
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.evidenceOnlyZetaFamily
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.evidence_only_zeta_family_no_authority
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.deltaTowerZetaFamily
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.delta_tower_zeta_family_no_authority
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.every_delta_has_evidence_only_zeta_family
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.every_positive_delta_tower_has_evidence_only_zeta_family
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.delta_tower_zeta_family_carrier_first_coordinate
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.distinct_delta_zeta_family_carriers_have_distinct_first_coordinates
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.delta_tower_zeta_family_delta_two_iff_first_coordinate_two
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.PositiveTowerFamilyBridge
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.PositiveTowerFamilyBridge.tower
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.PositiveTowerFamilyBridge.zetaFamily
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_tower_family_bridge_first_coordinate
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_tower_family_bridge_zeta_no_authority
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_tower_family_bridge_distinct_indices_have_distinct_first_coordinates
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_tower_family_bridge_same_first_coordinate_forces_same_index
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_tower_family_bridge_delta_two_iff_index_one
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_tower_family_bridge_same_index_has_same_first_coordinate
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_tower_family_bridge_index_collision_blocks_target_decode
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.PositiveTowerFiniteZetaBridge
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.PositiveTowerFiniteZetaBridge.tower
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.PositiveTowerFiniteZetaBridge.zetaFamily
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.PositiveTowerFiniteZetaBridge.packet
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_tower_finite_zeta_bridge_first_coordinate
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_tower_finite_zeta_bridge_zeta_no_authority
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_tower_finite_zeta_bridge_packet_eq
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_tower_finite_zeta_bridge_decode_implies_packet_invariant
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.positive_tower_finite_zeta_bridge_collision_blocks_target_decode
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.TowerFamilyBridge
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.TowerFamilyBridge.tower
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.TowerFamilyBridge.zetaFamily
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.tower_family_bridge_first_coordinate
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.tower_family_bridge_zeta_no_authority
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.tower_family_bridge_distinct_deltas_have_distinct_first_coordinates
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.tower_family_bridge_same_first_coordinate_forces_same_delta
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.tower_family_bridge_delta_two_iff_first_coordinate_two
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.tower_family_bridge_same_delta_has_same_first_coordinate
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.tower_family_bridge_delta_shadow_collision_blocks_target_decode
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.tower_family_bridge_augmented_decode_implies_pair_invariant
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.tower_family_bridge_augmented_collision_blocks_target_decode
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.ContinuumSourceClaim
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.ContinuumSourceAdmissible
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.rhSourceClaimWithoutBridge
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.rh_source_claim_alone_not_admissible
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.continuum_source_admissible_requires_bridge_packet
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.continuum_source_admissible_requires_certified_terminal
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.ContinuumZetaWorld
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.finiteZetaShadow
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.namesRhContinuumSource
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.finite_zeta_shadow_forgets_continuum_source
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.TowerDeltaWorld
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.finiteTowerZetaShape
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.isDeltaTwoOutcome
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.finite_zeta_shadow_forgets_delta_two_status
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.RhNamedTowerWorld
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.namesRhSourceForTower
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.rhNamedTowerIsDeltaTwo
#print axioms AnomalonCosmos.TheLibraryOfBabel.SN.SnPacketGame.rh_source_name_forgets_delta_two_status
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.toAlephTally
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.ofAlephTally
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.ofAlephTally_toAlephTally
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.toAlephTally_ofAlephTally
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.obstruction_iff_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.intRat
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.intRat_ne_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.heron_non_contraction_half
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.heron_non_contraction_one_tenth_nat
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.OpenFrontierId
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.OpenFrontierEntry
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.ana001OpenFrontier
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.ana001_open_frontier_none_claimed_settled
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.giToSnGauss
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.snGaussToGI
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.snGaussToGI_giToSnGauss
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.giToSnGauss_snGaussToGI
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.giToSnGauss_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.giToSnGauss_one
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.giToSnGauss_add
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.giToSnGauss_mul
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.giToSnGauss_conj
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.openai_279_lemma32_in_snGauss
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.rsb_zero_sum_free_vs_snGauss_cancel
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.unresolved_iff_aleph_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.sufficient_suite_resolves_all_collisions
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.badPair_blocks_suite_strategy_and_decoder
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.priced_observation_adaptive_vs_fixed_witness
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.poolLive_resolved_le_pool
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.learn_ofPool_idxInv
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.drill_ofPool_ledger_le_pool
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.src
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.tgt
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.C0
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.C1
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.d0
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.d1
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.IsExact
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.d1_comp_d0_zero
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.d1_zero_iff_exact
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.twistedOneCochain
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.nonExactCocycle_h1_nonzero
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.edgeMatches
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.LocallyGreen
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.GloballyGreen
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.twistCycle
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.twistCycle_locally_green_globally_red
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.AuthorityEffect
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.GluingReceipt
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.certifyGluing
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.certifyGluing_authority_none
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.certifyGluing_globallyGreen_iff_exact
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.CochainGluing.twistedOneCochain_receipt_check
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.PartySheet
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.PartySheet.flip
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.PartySheet.flip_involutive
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.BilateralTerms
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.BilateralTerms.flip
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.bilateral_flip_preserves_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.Stratum
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.CosmosStep
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.checkStep
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.checkCosmosDerivation
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.checkCosmosDerivation_sound
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.cosmos_authority_none
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.unit_ne_bool
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.IndexedOffer
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.indexedX
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.indexedY
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.pregenesis_indexed_is_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.pregenesis_pair_is_collision
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.exactCycleCochain
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.unifiedCosmosTrace
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.unifiedCosmosTrace_checked
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.unified_cosmos_six_stratum_bundle
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.assembly_layer8_agrees_with_alephZero_authority_none
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.assembly_ddc_f2_and_owe05_barrier_summary
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.genesis_discoveries_collisions_block_decoders
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.genesis_discoveries_open_obligations_preserve_authority_none
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.genesis_discoveries_bridge_summary
#print axioms AnomalonCosmos.TheLibraryOfBabel.Aleph001.AlephZero.unified_cosmos_full_bundle
