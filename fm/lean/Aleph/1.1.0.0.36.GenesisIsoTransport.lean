import Aleph.«1.1.0.0.153.RungIso»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/GenesisIsoTransport.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Orbit readings carried along the regime isomorphism, and the genesis of reading L

Source: legacy repository 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b,
paths `research/second_engine/lean/SecondEngine/Orbit.lean`,
`research/second_engine/lean/SecondEngine/Stake.lean` and
`research/second_engine/lean/SecondEngine/Genesis.lean`. This is a Lean 4.33 core-only
reconstruction on Omega's carrier `WdpBatch9.RungRegime` and on `RungIso.Iso`; the source
restates a per-package kernel and its own composite `isoTrans`, which here is
`RungIso.Iso.trans`, cited and not written again.

Layer: formal distinction. The module says which orbit and requirement readings of a regime a
supplied isomorphism keeps, and which pair a reading labels at the genesis regime of two data.
It is not a structural obstruction, not an operational specification, not a performed
witnessing.

## Content

1. `OneOrbit r i j`: some automorphism `Iso r r` sends `i` to `j`. `ReqMember r i j`: the
   sorted pair is a requirement. `oneOrbit_iso` and `reqMember_iso` carry both, forward and
   back, along every `Iso r s` at admitted data (the orbit conjugates through `Iso.symm` and
   `Iso.trans`). Separability and collapse are carried by `RungIso.separable_iso` and
   `RungIso.collapsed_iso`; they are cited, not restated. New API for importers:
   `oneOrbit_symm`, `oneOrbit_trans`, `oneOrbit_refl` (sorted requirements needed,
   `oneOrbit_refl_needs_sorted`).
2. `Reading`: a pair of predicates (`apart`, `same`) on a regime and a pair. `Reading.flip`
   exchanges them. `ReadDemand`: labelled apart and collapsed, or labelled same and separable.
   `Carried`: both predicates are invariant, forward and back, under every `Iso r s`, at
   admitted data. `carried_flip_iff` and `demand_carried` are the general facts.
3. The four readings `E1` (apart when separable, same when collapsed), `E3` (same on one orbit,
   apart off it), `E4` (apart on one orbit, same off it), `E8` (apart on a requirement, never
   same) with `e1_carried`, `e3_carried`, `e4_carried`, `e8_carried`; `e1_never_demands`,
   `e1_flip_demands`, `e8_quiet_without_reqs`.
4. `E3.flip = E4` is true by `rfl` (both are defined by exchanging the two predicates), so it
   is not carried as a result. What is carried is its consequence `carried_e3_iff_e4`: `E3` is
   carried exactly when `E4` is.
5. Ties to Omega's definitions. `ruleReading` gives the reading of each `WdpBatch9.StakeMenuRule`
   that this module defines (`E1`, `E3`, `E4`, `E8`; none for the other five). The ruleReading
   table is chosen here by the rule names; WdpBatch9 declares the observable tables, and
   `ruleReading_observables` only records, by `decide`, the four entries of WdpBatch9's declared
   `primaryObservable` table for these rules (profile equality for `E1`, pair-orbit membership
   for `E3` and `E4`, requirement pattern for `E8`); it does not mention the readings.
   The tie of each reading to its observable is `readings_use_observables`: the predicates of
   `E1` are separability and collapse, those of `E3` and `E4` are orbit membership and its
   negation, that of `E8` is requirement membership, so redefining a reading breaks it.
   The pairing of rule and reading is a chosen admission. `readings_cover_orbit_cells` states that the rules WdpBatch9 marks as reading pair orbits
   (`readsPairOrbit`) are `E3`, `E4`, `E6`, and that this module has a reading, and a carried
   one (`ruleReading_carried`), for `E3` and `E4` only; `E6` has none here. `ofStake` and
   `demand_of_readDemand` relate `ReadDemand` to `RungIso.Demand` for a regime-independent
   stake, in one direction.
6. `genL = <2,[],[],[],[]>` and its swap automorphism `swapL`: `genL_replays` (two
   `admitDatum` events from `genesisRegime`), `genL_one_orbit`, `genL_collapsed`,
   `e4_demands_at_genL`, `e3_quiet_at_genL`, `e1_flip_demands_at_genL`,
   `minima_differ_at_genL`, and `allApart_demand_at_genL` (the `RungIso.Demand` of
   `allApartStake` at the same pair).
7. Negative fixtures: `oneOrbit_iso_needs_admitted`, `reqMember_iso_needs_admitted` (the
   admitted-range hypotheses of the two transports), `oneOrbit_refl_needs_sorted`,
   `oneOrbit_iso_needs_admitted_first` and `reqMember_iso_needs_admitted_first` (the same two
   transports with only the first datum outside the admitted range). The positive statement
   `e3_e4_differ_on_collapsed_orbit` shows `E3` and `E4` disagree about demand at a pair (they
   are not equal readings); it is not a fixture.

## Admissions, by name

* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `M2_indexed_context_family`: contexts `RungCtx` as an indexed family over a regime, through
  `separable` and `collapsed` of RungIso.
* Chosen carrier: `RungRegime`, data indexed by `Nat`.
* Supplied maps: every `Iso r s` is supplied by the caller; no theorem here constructs one from
  two regimes. The one constructed here is `swapL` and the two fixture isomorphisms.
* Chosen readout: `Reading` is a pair of predicates; the readings `E1`, `E3`, `E4`, `E8` are
  chosen mirrors of the declared menu rules, named by `ruleReading`; they are not derived
  from WdpBatch9's tables.
* Declared stake: only in `ofStake`, `demand_of_readDemand` and `allApart_demand_at_genL`,
  through `WdpBatch10.Stake`.
* No `DecidableEq` or decision procedure is assumed; the one decided statement about the
  menu uses `decide` on `StakeMenuRule` and `StakeObservable`.

## Differences from the source, and what is not carried

* `isoTrans` is `RungIso.Iso.trans`; `isoSymm` is `RungIso.Iso.symm`; `separable_iso_iff` and
  `collapsed_iso_iff` of the source are `RungIso.separable_iso` and `RungIso.collapsed_iso`
  (already equivalences there). The source theorems `sortPair_swap` and `sortPair_map` are
  RungIso's `sortPair_map` and are not repeated.
* `Demand` of the source is renamed `ReadDemand` here, because `RungIso.Demand` is the demand of
  a declared stake; the two are related by `demand_of_readDemand`, in one direction, with the conditions
  `i < j` and `j < r.data` that `RungIso.Demand` carries and `ReadDemand` does not.
* `e3_flip_eq_e4` and `e4_flip_eq_e3` of the source are `rfl` and not carried (see 4).
  `flip_flip` is `rfl` and is not carried.
* Wording limit: these theorems state invariance of the Lean-side readings under `Iso`. They
  do not replay the Python rectangle transport of WdpBatch9 (`checkedInvariantOnRectangle`
  counts the 1,345,706 cases checked outside Lean for the other rules). They discharge only
  the Lean side of the WdpBatch9 OPEN cell for `E3` and `E4`. `E6` stays OPEN: it has no
  reading here and this module states no result about it.
* `minima_differ_at_genL` states that at one regime the reading `E4` has a demand at the pair
  `(0, 1)` and `E1` has none. The source's remark that the count-minimal `E4` and `E1` engines
  differ at step one is a reading of this fact against the engine class census; no count, no
  engine and no minimum over a class is stated or derived here, so there is no task, comparison
  class or cost measure to give. The step-one count is carried only as the history of two
  `admitDatum` events reaching `genL`.
* The source `Genesis.lean` states the genesis history with four supply tokens; here the
  supply tokens are inert (WdpBatch9) and the replay is stated for the two `admitDatum`
  events alone.
* OPEN: whether a Python-side replay of `E3`, `E4` on renamed regimes agrees; the five rules
  that read a profile's emptiness, size or the class count have no reading here.
-/

namespace WitnessedDifference.GenesisIsoTransport

open WitnessedDifference.WdpBatch9
open WitnessedDifference.WdpBatch10
open WitnessedDifference.RungIso

/-! ## 1. Orbits and requirements along the isomorphism -/

/-- Some automorphism of the regime sends `i` to `j`. -/
def OneOrbit (r : RungRegime) (i j : Nat) : Prop :=
  ∃ f : Iso r r, f.dmap i = j

/-- The sorted pair is a requirement of the regime. -/
def ReqMember (r : RungRegime) (i j : Nat) : Prop :=
  sortPair (i, j) ∈ r.reqs

instance (r : RungRegime) (i j : Nat) : Decidable (ReqMember r i j) := by
  unfold ReqMember; infer_instance

/-- Orbit membership of two admitted data is orbit membership of their images. The
automorphism is conjugated by the isomorphism, or by its inverse. -/
theorem oneOrbit_iso {r s : RungRegime} (σ : Iso r s) {i j : Nat} (hi : i < r.data)
    (hj : j < r.data) : OneOrbit r i j ↔ OneOrbit s (σ.dmap i) (σ.dmap j) :=
  ⟨fun ⟨f, hf⟩ => ⟨(σ.symm.trans f).trans σ,
      congrArg σ.dmap ((congrArg f.dmap (σ.dinv_dmap i hi)).trans hf)⟩,
   fun ⟨g, hg⟩ => ⟨(σ.trans g).trans σ.symm,
      (congrArg σ.dinv hg).trans (σ.dinv_dmap j hj)⟩⟩

/-- Requirement membership of the sorted pair of two admitted data is requirement membership
of the sorted pair of their images. -/
theorem reqMember_iso {r s : RungRegime} (σ : Iso r s) {i j : Nat} (hi : i < r.data)
    (hj : j < r.data) : ReqMember r i j ↔ ReqMember s (σ.dmap i) (σ.dmap j) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e := σ.reqs_fwd _ h
    rwa [sortPair_map σ.dmap (i, j)] at e
  · have e := σ.reqs_bwd _ h
    rw [sortPair_map σ.dinv (σ.dmap i, σ.dmap j), σ.dinv_dmap i hi,
      σ.dinv_dmap j hj] at e
    exact e

/-- Orbit membership is symmetric, for an admitted first datum. -/
theorem oneOrbit_symm {r : RungRegime} {i j : Nat} (hi : i < r.data)
    (h : OneOrbit r i j) : OneOrbit r j i := by
  obtain ⟨α, hα⟩ := h
  refine ⟨α.symm, ?_⟩
  show α.dinv j = i
  rw [← hα]
  exact α.dinv_dmap i hi

/-- Orbit membership is transitive. -/
theorem oneOrbit_trans {r : RungRegime} {i j k : Nat}
    (h₁ : OneOrbit r i j) (h₂ : OneOrbit r j k) : OneOrbit r i k := by
  obtain ⟨α, hα⟩ := h₁
  obtain ⟨β, hβ⟩ := h₂
  refine ⟨α.trans β, ?_⟩
  show β.dmap (α.dmap i) = k
  rw [hα, hβ]

/-- A regime whose requirement pairs are in order has every datum in its own orbit. -/
theorem oneOrbit_refl {r : RungRegime} (hreqs : ∀ q ∈ r.reqs, q.1 ≤ q.2) (i : Nat) :
    OneOrbit r i i :=
  ⟨Iso.refl r hreqs, rfl⟩

/-- Without ordered requirement pairs the previous statement fails: `RungIso.reversedReq`
has no automorphism at all, so no datum is in its own orbit. -/
theorem oneOrbit_refl_needs_sorted : ¬ OneOrbit reversedReq 0 0 :=
  fun ⟨α, _⟩ => refl_needs_sorted_reqs ⟨α⟩

/-! ## 2. Readings, flips, demands and carrying -/

/-- A stake reading: labelled apart, labelled same; free otherwise. -/
structure Reading where
  apart : RungRegime → Nat → Nat → Prop
  same : RungRegime → Nat → Nat → Prop

/-- The flip exchanges the two labels. -/
def Reading.flip (ρ : Reading) : Reading where
  apart := ρ.same
  same := ρ.apart

/-- A labelled pair that the regime does not honour: labelled apart and collapsed, or labelled
same and separable. -/
def ReadDemand (ρ : Reading) (r : RungRegime) (i j : Nat) : Prop :=
  (collapsed r i j ∧ ρ.apart r i j) ∨ (separable r i j ∧ ρ.same r i j)

/-- Both predicates are invariant, forward and back, under every isomorphism, at admitted
data. -/
def Carried (ρ : Reading) : Prop :=
  ∀ (r s : RungRegime) (σ : Iso r s) (a b : Nat), a < r.data → b < r.data →
    (ρ.apart r a b ↔ ρ.apart s (σ.dmap a) (σ.dmap b)) ∧
    (ρ.same r a b ↔ ρ.same s (σ.dmap a) (σ.dmap b))

/-- A reading is carried exactly when its flip is. -/
theorem carried_flip_iff {ρ : Reading} : Carried ρ.flip ↔ Carried ρ :=
  ⟨fun h r s σ i j hi hj => ⟨(h r s σ i j hi hj).2, (h r s σ i j hi hj).1⟩,
   fun h r s σ i j hi hj => ⟨(h r s σ i j hi hj).2, (h r s σ i j hi hj).1⟩⟩

/-- The demands of a carried reading are carried, forward and back. -/
theorem demand_carried {ρ : Reading} (h : Carried ρ) {r s : RungRegime} (σ : Iso r s)
    {i j : Nat} (hi : i < r.data) (hj : j < r.data) :
    ReadDemand ρ r i j ↔ ReadDemand ρ s (σ.dmap i) (σ.dmap j) := by
  unfold ReadDemand
  rw [(h r s σ i j hi hj).1, (h r s σ i j hi hj).2, collapsed_iso σ hi hj,
    separable_iso σ hi hj]

/-! ## 3. The readings E1, E3, E4, E8 -/

/-- Apart when separable, same when collapsed. -/
def E1 : Reading where
  apart := separable
  same := collapsed

/-- Same on one orbit, apart off it. -/
def E3 : Reading where
  apart := fun r a b => ¬ OneOrbit r a b
  same := OneOrbit

/-- Apart on one orbit, same off it. -/
def E4 : Reading where
  apart := OneOrbit
  same := fun r a b => ¬ OneOrbit r a b

/-- Apart on a requirement, never same. -/
def E8 : Reading where
  apart := ReqMember
  same := fun _ _ _ => False

/-- `E1` is carried. -/
theorem e1_carried : Carried E1 := fun _ _ σ _ _ ha hb =>
  And.intro (separable_iso σ ha hb) (collapsed_iso σ ha hb)

/-- `E3` is carried. -/
theorem e3_carried : Carried E3 := fun _ _ σ _ _ ha hb =>
  And.intro (not_congr (oneOrbit_iso σ ha hb)) (oneOrbit_iso σ ha hb)

/-- `E4` is carried. -/
theorem e4_carried : Carried E4 := fun _ _ σ _ _ ha hb =>
  And.intro (oneOrbit_iso σ ha hb) (not_congr (oneOrbit_iso σ ha hb))

/-- `E8` is carried. -/
theorem e8_carried : Carried E8 := fun _ _ σ _ _ ha hb =>
  And.intro (reqMember_iso σ ha hb) Iff.rfl

/-- `E3.flip = E4` holds by `rfl`, so what is carried is the consequence: `E3` is carried
exactly when `E4` is. -/
theorem carried_e3_iff_e4 : Carried E3 ↔ Carried E4 :=
  (carried_flip_iff (ρ := E3)).symm

/-- `E1` has no demand anywhere: separable and collapsed are exclusive. -/
theorem e1_never_demands (r : RungRegime) (i j : Nat) : ¬ ReadDemand E1 r i j := by
  have key := (collapsed_iff_not_separable r i j).1
  intro h
  rcases h with ⟨hc, hs⟩ | ⟨hs, hc⟩
  · exact key hc hs
  · exact key hc hs

/-- The flip of `E1` has a demand at every collapsed pair and at every separable pair. -/
theorem e1_flip_demands (r : RungRegime) (i j : Nat) :
    ReadDemand E1.flip r i j ↔ (collapsed r i j ∨ separable r i j) := by
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨h, h⟩

/-- A regime with no requirement gives `E8` and its flip no demand. -/
theorem e8_quiet_without_reqs (r : RungRegime) (hr : r.reqs = []) (i j : Nat) :
    ¬ ReadDemand E8 r i j ∧ ¬ ReadDemand E8.flip r i j := by
  have hm : ReqMember r i j → False := fun h => by
    unfold ReqMember at h
    rw [hr] at h
    cases h
  constructor
  · intro h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact hm h
    · exact h
  · intro h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact hm h

/-- `E3` and `E4` are different readings, not the same one under two names: at a pair on one
orbit, `E4` has a demand where `E3` has none. -/
theorem e3_e4_differ_on_collapsed_orbit {r : RungRegime} {i j : Nat} (ho : OneOrbit r i j)
    (hc : collapsed r i j) : ReadDemand E4 r i j ∧ ¬ ReadDemand E3 r i j := by
  refine ⟨Or.inl ⟨hc, ho⟩, ?_⟩
  intro h
  rcases h with ⟨_, hn⟩ | ⟨hs, _⟩
  · exact hn ho
  · exact (collapsed_iff_not_separable r i j).1 hc hs

/-! ## 4. Ties to the WdpBatch9 menu and the WdpBatch10 stake -/

/-- The reading this module defines for a menu rule, when it has one. -/
def ruleReading : StakeMenuRule → Option Reading
  | .E1 => some E1
  | .E3 => some E3
  | .E4 => some E4
  | .E8 => some E8
  | _ => none

/-- Every reading attached to a menu rule is carried. -/
theorem ruleReading_carried (r : StakeMenuRule) (ρ : Reading)
    (h : ruleReading r = some ρ) : Carried ρ := by
  cases r <;> simp only [ruleReading] at h <;> cases h
  · exact e1_carried
  · exact e3_carried
  · exact e4_carried
  · exact e8_carried

/-- The observable each reading uses is the one WdpBatch9 declares as primary for its rule. -/
theorem ruleReading_observables :
    primaryObservable .E1 = .profileEquality ∧
    primaryObservable .E3 = .pairOrbitMembership ∧
    primaryObservable .E4 = .pairOrbitMembership ∧
    primaryObservable .E8 = .requirementPattern := by
  decide

/-- The predicates of each reading are the observable its rule is declared to read. -/
theorem readings_use_observables :
    (∀ r a b, E1.apart r a b ↔ separable r a b) ∧ (∀ r a b, E1.same r a b ↔ collapsed r a b) ∧
    (∀ r a b, E3.same r a b ↔ OneOrbit r a b) ∧ (∀ r a b, E3.apart r a b ↔ ¬ OneOrbit r a b) ∧
    (∀ r a b, E4.apart r a b ↔ OneOrbit r a b) ∧ (∀ r a b, E4.same r a b ↔ ¬ OneOrbit r a b) ∧
    (∀ r a b, E8.apart r a b ↔ ReqMember r a b) ∧ (∀ r a b, ¬ E8.same r a b) :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
   fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ h => h⟩

/-- Among the rules WdpBatch9 marks as reading pair orbits, exactly `E3` and `E4` have a
reading here, and the one without is `E6`. The rule `E6` has no reading and no result in this
module. -/
theorem readings_cover_orbit_cells :
    (allStakeMenuRules.filter readsPairOrbit) = [.E3, .E4, .E6] ∧
    (allStakeMenuRules.filter (fun r => readsPairOrbit r && (ruleReading r).isSome)) =
      [.E3, .E4] ∧
    (allStakeMenuRules.filter (fun r => readsPairOrbit r && (ruleReading r).isNone)) =
      [.E6] := by
  decide

/-- The reading of a regime-independent stake. -/
def ofStake (S : Stake) : Reading :=
  ⟨fun _ i j => S i j = .apart, fun _ i j => S i j = .same⟩

/-- A demand of the reading of a declared stake, at an ordered pair of admitted data, is a
demand of that stake. The converse for a pair labelled `same` would need "not collapsed"
to give "separable", which is not derived constructively here, so only this direction is
stated. -/
theorem demand_of_readDemand (S : Stake) (r : RungRegime) {i j : Nat} (h1 : i < j)
    (h2 : j < r.data) (h : ReadDemand (ofStake S) r i j) : Demand S r i j := by
  refine ⟨h1, h2, ?_⟩
  rcases h with ⟨hc, ha⟩ | ⟨hp, hs⟩
  · have ha' : S i j = .apart := ha
    unfold honour
    rw [ha']
    exact (collapsed_iff_not_separable r i j).1 hc
  · have hs' : S i j = .same := hs
    unfold honour
    rw [hs']
    exact fun hc => (collapsed_iff_not_separable r i j).1 hc hp

/-! ## 5. Fixtures: the carrying hypotheses are needed -/

/-- A regime with two data and the single requirement `(0, 1)` is `baseR2L`; this isomorphism
with itself sends `0` to `0`, `1` to `1` and the outside datum `5` to `1`. -/
def foldReq : Iso baseR2L baseR2L :=
  ⟨fun d => if d = 5 then 1 else d, id, id, id, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- `ReqMember` is not carried at a datum outside the admitted range: `(0, 5)` is no
requirement of `baseR2L`, while its image under `foldReq` is the requirement `(0, 1)`. -/
theorem reqMember_iso_needs_admitted :
    ¬ ReqMember baseR2L 0 5 ∧ ReqMember baseR2L (foldReq.dmap 0) (foldReq.dmap 5) := by
  decide

/-- With only the first datum outside the admitted range: `(5, 0)` is no requirement of
`baseR2L`, while the image pair under `foldReq` is the requirement `(1, 0)` sorted. -/
theorem reqMember_iso_needs_admitted_first :
    ¬ ReqMember baseR2L 5 0 ∧ ReqMember baseR2L (foldReq.dmap 5) (foldReq.dmap 0) := by
  decide

/-- Three data and the requirement `(0, 1)`: no datum is exchanged with another. -/
def rig : RungRegime := ⟨3, [], [], [], [(0, 1)]⟩

/-- On `rig`, the datum `5` outside the admitted range is sent to `0`. -/
def rigFold : Iso rig rig :=
  ⟨fun d => if d = 5 then 0 else d, fun d => d, id, id, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- On `rig`, the datum `5` outside the admitted range is sent to `2`. -/
def rigTo2 : Iso rig rig :=
  ⟨fun d => if d = 5 then 2 else d, fun d => d, id, id, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- With only the first datum outside the admitted range, `OneOrbit` is not carried: `5` and
`2` are in one orbit of `rig` (through `rigTo2`), while the images `0` and `2` under `rigFold`
are not, since `0` is in a requirement and `2` is not. -/
theorem oneOrbit_iso_needs_admitted_first :
    OneOrbit rig 5 2 ∧ ¬ OneOrbit rig (rigFold.dmap 5) (rigFold.dmap 2) := by
  refine ⟨⟨rigTo2, by decide⟩, ?_⟩
  rintro ⟨α, hα⟩
  have h := α.reqs_fwd (0, 1) (by decide)
  have h1 := α.dmap_lt 1 (by decide)
  have h0 : α.dmap 0 = 2 := hα
  rw [h0] at h
  have h1' : α.dmap 1 < 3 := h1
  revert h
  generalize α.dmap 1 = y at h1'
  intro h
  revert h
  revert y
  decide

/-- The two-datum regime with nothing else. -/
def genL : RungRegime := ⟨2, [], [], [], []⟩

/-- The swap of the two data of `genL`. -/
def swapL : Iso genL genL :=
  ⟨fun d => 1 - d, fun d => 1 - d, id, id, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- Swap on the admitted data and `5 ↦ 0` outside them. -/
def swapFold : Iso genL genL :=
  ⟨fun d => if d = 5 then 0 else 1 - d, fun d => 1 - d, id, id, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- `OneOrbit` is not carried at a datum outside the admitted range. No automorphism of `genL`
sends `0` to `5` (the image must be admitted), while the images `1` and `0` under `swapFold`
are in one orbit. -/
theorem oneOrbit_iso_needs_admitted :
    ¬ OneOrbit genL 0 5 ∧ OneOrbit genL (swapFold.dmap 0) (swapFold.dmap 5) := by
  refine ⟨?_, ⟨swapL, by decide⟩⟩
  rintro ⟨α, hα⟩
  have h := α.dmap_lt 0 (by decide)
  rw [hα] at h
  exact absurd h (by decide)

/-! ## 6. The genesis of reading L -/

/-- Two `admitDatum` events from the genesis regime reach `genL`. -/
theorem genL_replays :
    replayRung [.admitDatum, .admitDatum] genesisRegime = some genL := by
  decide

/-- The two data of `genL` lie in one orbit: the swap. -/
theorem genL_one_orbit : OneOrbit genL 0 1 := ⟨swapL, by decide⟩

/-- The two data of `genL` are collapsed: no instance and no rule exists. -/
theorem genL_collapsed : collapsed genL 0 1 := by
  intro c _
  have h : ∀ x : Nat × List Nat, ¬ derivableRung genL x := by
    intro x hx
    cases hx with
    | inl h => cases h
    | inr h => cases h
  exact ⟨fun hx => absurd hx (h _), fun hx => absurd hx (h _)⟩

/-- `E4` has a demand at `genL`, pair `(0, 1)`. -/
theorem e4_demands_at_genL : ReadDemand E4 genL 0 1 :=
  (e3_e4_differ_on_collapsed_orbit genL_one_orbit genL_collapsed).1

/-- `E3` is quiet at `genL`, pair `(0, 1)`. -/
theorem e3_quiet_at_genL : ¬ ReadDemand E3 genL 0 1 :=
  (e3_e4_differ_on_collapsed_orbit genL_one_orbit genL_collapsed).2

/-- The flip of `E1` has a demand at `genL`, pair `(0, 1)`. -/
theorem e1_flip_demands_at_genL : ReadDemand E1.flip genL 0 1 :=
  (e1_flip_demands genL 0 1).2 (Or.inl genL_collapsed)

/-- At the one regime `genL`, `E4` has a demand at `(0, 1)` and `E1` has none; this is the
reading-level fact only, with no count and no engine. -/
theorem minima_differ_at_genL : ReadDemand E4 genL 0 1 ∧ ¬ ReadDemand E1 genL 0 1 :=
  ⟨e4_demands_at_genL, e1_never_demands genL 0 1⟩

/-- The declared stake `allApartStake` has a demand at the same pair. -/
theorem allApart_demand_at_genL : Demand allApartStake genL 0 1 := by
  exact demand_of_readDemand allApartStake genL (by decide) (by decide)
    (Or.inl ⟨genL_collapsed, (rfl : allApartStake 0 1 = .apart)⟩)

end WitnessedDifference.GenesisIsoTransport
