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
