/-
  TwoRulesConsolidation.lean

  Consolidation glue for the 20-round Symbol Game experiment
  (`experiments/sg0/the_two_rules`, frozen at
  22e3409a931efa6075da462b3f92f74f60acf1c1; PR #1970).
  AuthorityEffect: None.

  Canonical owners NOT restated here:
  - The obstruction predicate `O`, its existence form `ExistsPair`,
    fiber constancy `FiberConstant`, and decoding `Factors`:
    `fm/lean/Aleph/0.0.0.0.4.FiberObstruction.lean`
    (`Aleph.Obstruction`). This file uses those predicates; it
    defines no parallel copy of them. Descent to the
    realized-report quotient is `realized_fiber_decode_iff` there;
    the classifier form of the descent/obstruction iff is
    `Aleph.Discovery.FiberDescent.descent_classifier`
    (`fm/lean/Aleph/0.2.3.1.10.FiberDescentClassifier.lean`).
  - Faithful repair `Joint p d = (p, d)` and
    `joint_kernel_iff_inter` (ker(p*) = ker(p) ∩ ker(d)), and
    decoder composition `factors_trans`:
    `fm/lean/Aleph/0.0.0.0.5.Refinement.lean` (`Aleph.Refinement`).
    The TR-007 scope fence is exactly `factors_trans`; no local
    composition theorem is kept here.
  - Bool demand-change countermodel (AB34):
    `fm/lean/Aleph/Core/0.4.RepairMinimality.lean`
    (`AlephCore.RepairMinimality.demand_change_ne_obstruction_removal`).
  - Executable finite obstruction search, sound and list-relative
    complete: `fm/lean/Aleph/Core/0.8.ExecutableObstructionSearch.lean`
    (`AlephCore.ExecutableObstructionSearch.findObstructionList`,
    `findObstructionList_some_sound`,
    `findObstructionList_none_complete`). The coverage status
    below is read off that search; no second search is built here.
  - Future faithfulness for partial tables with exact rational
    cost, including the enablement separation
    `enablement_not_faithful`:
    `fm/lean/Aleph/0.2.3.1.5.FutureFaithfulCompression.lean`
    (`Aleph.Discovery.Pfp`). Its vocabulary (`FutureTable`,
    `Stable`, `stable_successor`, `stable_enablement`) is used
    as-is; this file adds only the result-class countermodel in
    that vocabulary.

  This file adds only what those owners do not state:
  1. TR-017 mechanized on its checked two-state table, over the
     canonical predicates: the original pair is obstructed, the
     refined report repairs it, and a weakened demand also
     descends without discharging the original obstruction.
  2. The epistemic coverage status W / A / U (witnessed /
     certified-absent / unresolved), bound to the canonical
     executable search: `statusOfSearch` never certifies, and
     `certifiedAbsent` is produced only by
     `statusOfCoveringSearch`, whose inputs include a proof that
     the searched list covers the carrier. U is an epistemic
     reporting status, NOT a third primitive mathematical
     transformation, and NOT a third rule.
  3. The TR-016 hidden-obstruction finite example.
  4. The result-class (R) finite countermodel in
     `FutureFaithfulCompression` vocabulary: a three-state table
     whose label the quotient preserves and whose step is total,
     while the successor class is not preserved. (The enablement
     (E) separation is owned by
     `Aleph.Discovery.Pfp.enablement_not_faithful` and is not
     restated.)
  5. The Two Ships D1 finite instance, integrated 2027-01-01
     from the standalone experiment `experiments/sg0/two_ships_d1`
     (PR #1981; that directory is the evidence record and is
     unchanged): the declared leg-split class, its
     totals-and-reunion report and leg-1 demand, the checked
     witness splits, and the equal-split negative control, all
     stated over the canonical predicates above. The experiment's
     local `Obstructed` and `FactorsThrough` are subsumed by
     `Aleph.Obstruction.ExistsPair` and `Aleph.Obstruction.Factors`
     and are not restated; the general no-factorization step is
     `Aleph.Obstruction.O_blocks_factors`, and the refined report
     is the joint report of `Aleph.Refinement`.

  Pure Lean core plus the in-tree owners above. Zero `sorry`,
  zero `admit`, zero custom axioms, zero Mathlib. Exact finite
  carriers only.

  Repair note (2027-01-01, PR #1979 review): an earlier revision
  of this file defined local copies of the obstruction, descent
  and factoring predicates, a Boolean-flag status function whose
  `certifiedAbsent` output was bound to no evidence, local
  composition theorems duplicating `factors_trans`, and a
  four-state `Bool × Bool` result countermodel. Those are
  removed; the claim ledgers of ANA-000-ALEPH carry the
  corrected rows.
-/

import Aleph.«0.0.0.0.4.FiberObstruction»
import Aleph.Core.«0.8.ExecutableObstructionSearch»
import Aleph.«0.2.3.1.5.FutureFaithfulCompression»

namespace Aleph
namespace TwoRulesConsolidation

/-! ## TR-017: repair is not demand change

    Checked two-state table (states 0, 1):
    p = [0, 0], d = [0, 1], q = [0, 1], e = [0, 0].
    O(p, d) ≠ ∅, O(q, d) = ∅ (repair), O(p, e) = ∅ (demand change).
    The last two are different operations; the demand change does
    not discharge the original obstruction. -/

/-- Descent (fiber constancy) is exactly the absence of an
    obstruction pair, over the canonical predicates of
    `Aleph.Obstruction`. The classifier form of this iff, with
    realized/subtype/recoverable decoding, is
    `Aleph.Discovery.FiberDescent.descent_classifier`. -/
theorem descends_iff_not_obstructed {X R Q : Type} (p : X → R) (d : X → Q) :
    Aleph.Obstruction.FiberConstant p d ↔
      ¬ Aleph.Obstruction.ExistsPair p d := by
  constructor
  · intro h hobs
    obtain ⟨a, b, hp, hd⟩ := hobs
    exact hd (h a b hp)
  · intro h a b hp
    by_cases hd : d a = d b
    · exact hd
    · exact absurd ⟨a, b, hp, hd⟩ h

/-- Original report of TR-017: both states report `0`. -/
def tr017p : Fin 2 → Fin 2 := fun _ => 0

/-- Original demand of TR-017: the identity distinction. -/
def tr017d : Fin 2 → Fin 2 := fun x => x

/-- Repaired report of TR-017: the identity distinction acquired. -/
def tr017q : Fin 2 → Fin 2 := fun x => x

/-- Weakened demand of TR-017: the constant demand. -/
def tr017e : Fin 2 → Fin 2 := fun _ => 0

/-- TR-017, checked finite example: the original pair is
    obstructed. -/
theorem tr017_original_obstructed :
    Aleph.Obstruction.ExistsPair tr017p tr017d :=
  ⟨0, 1, rfl, by decide⟩

/-- TR-017, checked finite example: the original demand does not
    descend along the original report. -/
theorem tr017_original_not_descends :
    ¬ Aleph.Obstruction.FiberConstant tr017p tr017d := by
  intro h
  have h01 := h 0 1 rfl
  exact (by decide : (0 : Fin 2) ≠ 1) h01

/-- TR-017, checked finite example: the refined report genuinely
    repairs the original demand. -/
theorem tr017_repair_descends :
    Aleph.Obstruction.FiberConstant tr017q tr017d :=
  fun _a _b hab => hab

/-- TR-017, checked finite example: the weakened demand also
    "descends" along the original report — by changing the
    question, not by repairing the report. -/
theorem tr017_demand_change_descends :
    Aleph.Obstruction.FiberConstant tr017p tr017e :=
  fun _ _ _ => rfl

/-- TR-017, general separation: descent of a weakened demand along
    a report does not imply descent of the original demand along
    that report. Mechanized by the two-state instance above:
    there exist p, d, e with `FiberConstant p e` and
    `ExistsPair p d`. (The Bool instance is owned by
    `AlephCore.RepairMinimality.demand_change_ne_obstruction_removal`.) -/
theorem weakened_descent_does_not_discharge :
    ∃ p d e : Fin 2 → Fin 2,
      Aleph.Obstruction.FiberConstant p e ∧
        Aleph.Obstruction.ExistsPair p d :=
  ⟨tr017p, tr017d, tr017e, tr017_demand_change_descends,
    tr017_original_obstructed⟩

/-- Scope fence, retained as an explicit reminder and NOT a
    theorem with content: the conclusion below is the first
    hypothesis itself (`hobs`); the hypothesis about the changed
    demand is unused. It establishes no transport of evidence or
    of obstructions across carriers, demands, or legal-operation
    sets, and it must not be cited as a general demand-change
    theorem. The substantive separations are
    `weakened_descent_does_not_discharge` above and
    `AlephCore.RepairMinimality.demand_change_ne_obstruction_removal`. -/
theorem demand_change_keeps_original_obstruction {X R Q Q' : Type}
    {p : X → R} {d : X → Q} {e : X → Q'}
    (hobs : Aleph.Obstruction.ExistsPair p d)
    (_hweak : Aleph.Obstruction.FiberConstant p e) :
    Aleph.Obstruction.ExistsPair p d :=
  hobs

/-! ## Coverage status: W / A / U (TR-008, TR-016, TR-018)

    Epistemic reporting statuses for obstruction status under a
    declared observation coverage. These are host/epistemic
    dispositions, not mathematical moves and not a third rule.

    The statuses are computed from the canonical executable
    search `AlephCore.ExecutableObstructionSearch.findObstructionList`.
    Its soundness theorem turns a returned pair into an actual
    obstruction; its completeness theorem is relative to the two
    supplied lists. Certification of absence therefore requires,
    as data, a proof that the searched list covers the carrier.
    An unchecked Boolean flag certifies nothing and appears
    nowhere in this section. -/

/-- Epistemic obstruction status under partial observation. -/
inductive ObstructionStatus where
  /-- A same-report, different-demand pair has been witnessed. -/
  | witnessed
  /-- Absence of obstruction has been certified by a covering
      search (or an independent proof, supplied separately). -/
  | certifiedAbsent
  /-- Neither witnessed nor certified: coverage is incomplete and
      no independent certificate exists. -/
  | unresolved
  deriving DecidableEq, Repr

/-- Status read off an actual run of the canonical executable
    search over the supplied candidate and search lists. A
    found pair reports `witnessed`; a search that found nothing
    reports `unresolved`. This entry point has no path to
    `certifiedAbsent`: the search's completeness is
    list-relative, so a clear partial search certifies nothing. -/
def statusOfSearch {X R Q : Type} [DecidableEq R] [DecidableEq Q]
    (p : X → R) (d : X → Q) (candidates all : List X) :
    ObstructionStatus :=
  match AlephCore.ExecutableObstructionSearch.findObstructionList
      p d candidates all with
  | some _ => ObstructionStatus.witnessed
  | none => ObstructionStatus.unresolved

/-- A `witnessed` status from `statusOfSearch` is backed by an
    actual obstruction pair: the search's soundness theorem
    (`findObstructionList_some_sound`) applied to the run. -/
theorem statusOfSearch_witnessed {X R Q : Type}
    [DecidableEq R] [DecidableEq Q]
    {p : X → R} {d : X → Q} {candidates all : List X}
    (h : statusOfSearch p d candidates all =
      ObstructionStatus.witnessed) :
    Aleph.Obstruction.ExistsPair p d := by
  cases hres : AlephCore.ExecutableObstructionSearch.findObstructionList
      p d candidates all with
  | none =>
    have hcon : statusOfSearch p d candidates all =
        ObstructionStatus.unresolved := by
      simp only [statusOfSearch, hres]
    rw [hcon] at h
    cases h
  | some pr =>
    have hs := AlephCore.ExecutableObstructionSearch.findObstructionList_some_sound
      p d candidates all hres
    exact ⟨pr.1, pr.2, hs⟩

/-- TR-008 / TR-016 fence: a search that was not supplied with
    covering evidence never certifies absence, whatever it
    found. Absence of an observed witness is not a certification
    of absence. -/
theorem statusOfSearch_ne_certifiedAbsent {X R Q : Type}
    [DecidableEq R] [DecidableEq Q]
    (p : X → R) (d : X → Q) (candidates all : List X) :
    statusOfSearch p d candidates all ≠
      ObstructionStatus.certifiedAbsent := by
  cases hres : AlephCore.ExecutableObstructionSearch.findObstructionList
      p d candidates all <;>
    simp only [statusOfSearch, hres] <;> decide

/-- Status read off an actual run of the canonical executable
    search over a list supplied together with a proof that the
    list covers the whole carrier. Only this entry point can
    report `certifiedAbsent`, and only when the search found
    nothing: the certificate is the search's list-relative
    completeness theorem composed with the coverage proof. The
    coverage proof is an input, not a flag. -/
def statusOfCoveringSearch {X R Q : Type} [DecidableEq R] [DecidableEq Q]
    (p : X → R) (d : X → Q) (l : List X) (_hcover : ∀ x, x ∈ l) :
    ObstructionStatus :=
  match AlephCore.ExecutableObstructionSearch.findObstructionList
      p d l l with
  | some _ => ObstructionStatus.witnessed
  | none => ObstructionStatus.certifiedAbsent

/-- A `witnessed` status from `statusOfCoveringSearch` is backed
    by an actual obstruction pair (search soundness). -/
theorem statusOfCoveringSearch_witnessed {X R Q : Type}
    [DecidableEq R] [DecidableEq Q]
    {p : X → R} {d : X → Q} {l : List X} {hcover : ∀ x, x ∈ l}
    (h : statusOfCoveringSearch p d l hcover =
      ObstructionStatus.witnessed) :
    Aleph.Obstruction.ExistsPair p d := by
  cases hres : AlephCore.ExecutableObstructionSearch.findObstructionList
      p d l l with
  | none =>
    have hcon : statusOfCoveringSearch p d l hcover =
        ObstructionStatus.certifiedAbsent := by
      simp only [statusOfCoveringSearch, hres]
    rw [hcon] at h
    cases h
  | some pr =>
    have hs := AlephCore.ExecutableObstructionSearch.findObstructionList_some_sound
      p d l l hres
    exact ⟨pr.1, pr.2, hs⟩

/-- A `certifiedAbsent` status from `statusOfCoveringSearch` is
    backed by actual descent: the search's list-relative
    completeness theorem (`findObstructionList_none_complete`)
    composed with the coverage proof. No covering proof, no
    certificate: this theorem has no analogue for
    `statusOfSearch`. -/
theorem statusOfCoveringSearch_certified {X R Q : Type}
    [DecidableEq R] [DecidableEq Q]
    {p : X → R} {d : X → Q} {l : List X} {hcover : ∀ x, x ∈ l}
    (h : statusOfCoveringSearch p d l hcover =
      ObstructionStatus.certifiedAbsent) :
    Aleph.Obstruction.FiberConstant p d := by
  cases hres : AlephCore.ExecutableObstructionSearch.findObstructionList
      p d l l with
  | some pr =>
    have hcon : statusOfCoveringSearch p d l hcover =
        ObstructionStatus.witnessed := by
      simp only [statusOfCoveringSearch, hres]
    rw [hcon] at h
    cases h
  | none =>
    have hc := AlephCore.ExecutableObstructionSearch.findObstructionList_none_complete
      p d l l hres
    intro a b hab
    by_cases hd : d a = d b
    · exact hd
    · exact (hc a (hcover a) b (hcover b) ⟨hab, hd⟩).elim

/-- TR-018: a covering search never reports `unresolved`. On a
    complete table only W and A occur. -/
theorem covering_search_never_unresolved {X R Q : Type}
    [DecidableEq R] [DecidableEq Q]
    {p : X → R} {d : X → Q} {l : List X} (hcover : ∀ x, x ∈ l) :
    statusOfCoveringSearch p d l hcover ≠
      ObstructionStatus.unresolved := by
  cases hres : AlephCore.ExecutableObstructionSearch.findObstructionList
      p d l l <;>
    simp only [statusOfCoveringSearch, hres] <;> decide

/-- Checked: the search over the full two-state list witnesses
    the TR-017 obstruction. -/
theorem tr017_status_witnessed :
    statusOfSearch tr017p tr017d [0, 1] [0, 1] =
      ObstructionStatus.witnessed := by
  decide

/-- Checked: the covering search certifies the TR-017 repair —
    over the full two-state list the refined report has no
    obstruction pair. -/
theorem tr017_covering_status_certified :
    statusOfCoveringSearch tr017q tr017d [0, 1]
      (by
        intro x
        have h2 := x.2
        have hx : x.1 = 0 ∨ x.1 = 1 := by omega
        cases hx with
        | inl h0 =>
          have hxx : x = 0 := Fin.ext h0
          simp [hxx]
        | inr h1 =>
          have hxx : x = 1 := Fin.ext h1
          simp [hxx]) =
      ObstructionStatus.certifiedAbsent := by
  decide

/-! ## TR-016: the unobserved obstruction

    Three candidate comparisons (indices 0, 1, 2). Comparison 2 is
    observed and resolved; comparison 1 carries an obstruction
    but was not observed. An observed record over a partial
    coverage therefore cannot certify absence over the declared
    domain — the finite content behind
    `statusOfSearch_ne_certifiedAbsent`. -/

/-- Whether candidate comparison `i : Fin 3` was observed. -/
def tr016Observed : Fin 3 → Bool := fun i => i = 2

/-- Whether candidate comparison `i : Fin 3` carries the
    obstruction recorded in TR-016. -/
def tr016Obstructed : Fin 3 → Bool := fun i => i = 1

/-- TR-016, checked finite example: an obstruction exists at an
    unobserved comparison, so the observed record alone cannot
    certify absence over the declared domain. -/
theorem tr016_hidden_obstruction :
    (∃ i : Fin 3, tr016Obstructed i = true ∧ tr016Observed i = false) ∧
    ¬ (∀ i : Fin 3, tr016Observed i = true) := by
  constructor
  · exact ⟨1, rfl, rfl⟩
  · intro hall
    have h1 := hall 1
    exact (by decide : tr016Observed 1 ≠ true) h1

/-! ## Future faithfulness: the R separation in the owner's vocabulary

    `Aleph.Discovery.Pfp.Stable` bundles label preservation,
    successor-class preservation (which includes enablement,
    since `Option.map` preserves `none`/`some`) and enabled cost.
    The enablement separation is owned there
    (`enablement_not_faithful`). What that owner does not isolate
    is the successor-class (result) component on its own: a
    quotient that preserves the label and keeps every move
    enabled, yet sends two identified states to successors in
    different classes. -/

/-- The three-state result-class table: label `= currentReport`
    (`[0, 0, 1]`), one action with total step `m = [0, 2, 2]`,
    inert cost. This is the checked table
    q = d = [0,0,1], m = [0,2,2]. -/
def resultTable : Aleph.Discovery.Pfp.FutureTable (Fin 3) Unit Nat where
  label := Aleph.Discovery.Pfp.currentReport
  step := fun _ x => some (if x = 0 then 0 else 2)
  cost := fun _ _ => 0

/-- The quotient `currentReport` preserves the table's label
    (the demand): the label is `currentReport` itself. -/
theorem resultTable_label_preserved :
    ∀ x y, Aleph.Discovery.Pfp.currentReport x =
        Aleph.Discovery.Pfp.currentReport y →
      resultTable.label x = resultTable.label y :=
  fun _ _ h => h

/-- The table's step is total: enabledness is preserved
    trivially, since the move is enabled at every state. -/
theorem resultTable_step_total (a : Unit) (x : Fin 3) :
    (resultTable.step a x).isSome = true :=
  rfl

/-- R separation: `currentReport` is not `Stable` for
    `resultTable`, because the identified states `0` and `1`
    step to successors in different classes (`0 ↦ 0`, class `0`;
    `1 ↦ 2`, class `1`) — while the label is preserved
    (`resultTable_label_preserved`) and the step is total
    (`resultTable_step_total`). Three states are necessary for
    this separation: on two states a label-preserving quotient
    either identifies the two states — and then every total
    step's successor classes agree — or it does not, and the
    hypothesis is empty (exhaustive enumeration of the two-state
    tables, exact integer check). -/
theorem label_preserving_not_result_preserving :
    ¬ Aleph.Discovery.Pfp.Stable resultTable
      Aleph.Discovery.Pfp.currentReport := by
  intro h
  have hs := Aleph.Discovery.Pfp.stable_successor resultTable
    Aleph.Discovery.Pfp.currentReport h
    (x := (0 : Fin 3)) (y := (1 : Fin 3)) rfl ()
  have h0 : resultTable.step () (0 : Fin 3) = some 0 := rfl
  have h1 : resultTable.step () (1 : Fin 3) = some 2 := rfl
  rw [h0, h1] at hs
  exact absurd hs (by decide)

/-! ## Two Ships D1: totals and reunion do not determine the
    intermediate comparison

    Declared terms: a voyage with a common departure event D, a
    common reunion event R, and one pair of intermediate events
    linked by an explicitly witnessed correspondence E; the model
    uses that correspondence as a declared term. A reconstruction
    is a leg-split tick count `(a1, a2, b1, b2) : Nat^4`: ship A
    reads `a1` ticks on leg D->E and `a2` on leg E->R; ship B
    likewise. The declared class is ALL such splits (no
    constant-rate term). The report is the two totals and the
    reunion difference; the demand `δ1` is the leg-1 clock
    difference at E.

    Fence: this establishes underdetermination inside the declared
    class only. It establishes nothing about nature, curvature,
    GR or QM. The pattern follows the checked finite separations
    already established in ANA-200 at D2 by OP-07 and at the joint
    transport-and-phase level by OP-10; no novelty is claimed over
    OP-07 / OP-10, and their credit is unchanged.
    AuthorityEffect: None. -/

/-- A D1 reconstruction: leg-split tick counts for the two ships. -/
structure D1Split where
  a1 : Nat
  a2 : Nat
  b1 : Nat
  b2 : Nat
deriving DecidableEq, Repr

/-- Total ticks read by ship A over the whole voyage. -/
def d1TotA (s : D1Split) : Nat := s.a1 + s.a2

/-- Total ticks read by ship B over the whole voyage. -/
def d1TotB (s : D1Split) : Nat := s.b1 + s.b2

/-- The D1 report: both totals and the reunion difference. -/
def d1Report (s : D1Split) : Nat × Nat × Int :=
  (d1TotA s, d1TotB s, (d1TotA s : Int) - (d1TotB s : Int))

/-- The D1 demand: the leg-1 clock difference at the intermediate
    event E. -/
def d1Demand (s : D1Split) : Int := (s.a1 : Int) - (s.b1 : Int)

/-- The refined report adds the leg-1 difference: the joint report
    `(p, d)` of `Aleph.Refinement`. The two counts at E suffice to
    compute this difference. -/
def d1Refined (s : D1Split) : (Nat × Nat × Int) × Int :=
  (d1Report s, d1Demand s)

/-- Sign of an integer, as -1 / 0 / +1. -/
def d1Sign (n : Int) : Int := if 0 < n then 1 else if n < 0 then -1 else 0

/-- First witness: leg profiles (6,4) against (3,5). -/
def d1WitX : D1Split := ⟨6, 4, 3, 5⟩

/-- Second witness: leg profiles (4,6) against (5,3). -/
def d1WitY : D1Split := ⟨4, 6, 5, 3⟩

/-- Third split, used in the sign and one-bit insufficiency results:
    same totals as `d1WitX`, same sign of the leg-1 difference,
    different value. -/
def d1WitZ : D1Split := ⟨5, 5, 3, 5⟩

/-- The two witnesses have identical reports: totals (10, 8),
    reunion +2. -/
theorem d1_pair_report_eq : d1Report d1WitX = d1Report d1WitY := by decide

/-- Their leg-1 differences disagree: +3 against -1. -/
theorem d1_pair_demand_ne : d1Demand d1WitX ≠ d1Demand d1WitY := by decide

/-- The D1 obstruction, witnessed over the canonical predicate:
    totals and reunion difference do not determine the intermediate
    comparison at E. (The experiment's local `Obstructed` is this
    `Aleph.Obstruction.ExistsPair`.) -/
theorem d1_obstructed :
    Aleph.Obstruction.ExistsPair d1Report d1Demand :=
  ⟨d1WitX, d1WitY, d1_pair_report_eq, d1_pair_demand_ne⟩

/-- The demand does not factor through the report on the declared
    class. The general step is the owner's
    `Aleph.Obstruction.O_blocks_factors`; nothing is re-proved. -/
theorem d1_no_factorization :
    ¬ Aleph.Obstruction.Factors d1Report d1Demand :=
  Aleph.Obstruction.O_blocks_factors d1Report d1Demand
    ⟨d1_pair_report_eq, d1_pair_demand_ne⟩

/-- The separating lift works: the demand descends through the
    refined (joint) report, because it is a projection of it. -/
theorem d1_refined_descent :
    Aleph.Obstruction.Factors d1Refined d1Demand :=
  ⟨fun r => r.2, fun _ => rfl⟩

/-- The sign of the leg-1 difference distinguishes the two
    witnesses. -/
theorem d1_sign_separates_pair :
    d1Sign (d1Demand d1WitX) ≠ d1Sign (d1Demand d1WitY) := by
  decide

/-- The Boolean test for a positive difference distinguishes this
    pair. -/
theorem d1_positive_bit_separates_pair :
    decide (0 < d1Demand d1WitX) ≠ decide (0 < d1Demand d1WitY) := by
  decide

/-- The three-valued sign fails to determine the demand: `d1WitX`
    and `d1WitZ` share the report and the sign (+1) yet their leg-1
    differences are +3 and +2. Stated as an obstruction of the
    sign-augmented report. -/
theorem d1_sign_does_not_determine :
    Aleph.Obstruction.ExistsPair
      (fun s => (d1Report s, d1Sign (d1Demand s))) d1Demand :=
  ⟨d1WitX, d1WitZ, by decide, by decide⟩

/-- No Boolean supplement lets the report recover the demand on all
    splits. Three splits share a report and have pairwise distinct
    demands, so any single bit identifies two of them. -/
theorem d1_no_one_bit_factorization (bit : D1Split → Bool) :
    ¬ Aleph.Obstruction.Factors (fun s => (d1Report s, bit s)) d1Demand := by
  rintro ⟨decode, h⟩
  have separates (u v : D1Split) (same_report : d1Report u = d1Report v)
      (different_demand : d1Demand u ≠ d1Demand v) : bit u ≠ bit v := by
    intro same_bit
    apply different_demand
    have e : (d1Report u, bit u) = (d1Report v, bit v) := by
      rw [same_report, same_bit]
    rw [← h u, ← h v]
    exact congrArg decode e
  have xy := separates d1WitX d1WitY d1_pair_report_eq d1_pair_demand_ne
  have xz := separates d1WitX d1WitZ (by decide) (by decide)
  have yz := separates d1WitY d1WitZ (by decide) (by decide)
  cases hx : bit d1WitX <;> cases hy : bit d1WitY <;> cases hz : bit d1WitZ <;>
    first
    | exact xy (hx.trans hy.symm)
    | exact xz (hx.trans hz.symm)
    | exact yz (hy.trans hz.symm)

/-- Negative control: under the equal-split restriction (each ship
    splits its own total equally between the two legs), the leg-1
    difference IS determined by the report — indeed by the reunion
    difference alone, via `2 * δ1 = totA - totB`. The obstruction
    above therefore depends on the declared class being
    unrestricted; it is not an artifact that survives every
    restriction. -/
theorem d1_equal_split_determines (s : D1Split) (hA : s.a2 = s.a1)
    (hB : s.b2 = s.b1) :
    2 * d1Demand s = (d1TotA s : Int) - (d1TotB s : Int) := by
  unfold d1Demand d1TotA d1TotB
  omega

end TwoRulesConsolidation
end Aleph

#print axioms Aleph.TwoRulesConsolidation.descends_iff_not_obstructed
#print axioms Aleph.TwoRulesConsolidation.tr017_original_obstructed
#print axioms Aleph.TwoRulesConsolidation.weakened_descent_does_not_discharge
#print axioms Aleph.TwoRulesConsolidation.statusOfSearch_witnessed
#print axioms Aleph.TwoRulesConsolidation.statusOfSearch_ne_certifiedAbsent
#print axioms Aleph.TwoRulesConsolidation.statusOfCoveringSearch_certified
#print axioms Aleph.TwoRulesConsolidation.covering_search_never_unresolved
#print axioms Aleph.TwoRulesConsolidation.tr016_hidden_obstruction
#print axioms Aleph.TwoRulesConsolidation.label_preserving_not_result_preserving
#print axioms Aleph.TwoRulesConsolidation.d1_obstructed
#print axioms Aleph.TwoRulesConsolidation.d1_no_factorization
#print axioms Aleph.TwoRulesConsolidation.d1_refined_descent
#print axioms Aleph.TwoRulesConsolidation.d1_sign_separates_pair
#print axioms Aleph.TwoRulesConsolidation.d1_positive_bit_separates_pair
#print axioms Aleph.TwoRulesConsolidation.d1_sign_does_not_determine
#print axioms Aleph.TwoRulesConsolidation.d1_no_one_bit_factorization
#print axioms Aleph.TwoRulesConsolidation.d1_equal_split_determines
