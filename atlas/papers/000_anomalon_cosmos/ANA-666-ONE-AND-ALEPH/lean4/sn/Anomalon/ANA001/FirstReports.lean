import Anomalon.ANA001.Prelude

/-!
# ANA-001 S(n): first reports under four explicit terms

Adapted from the supplied SnArithmetic.lean; source provenance is in provenance.json.
The host is Lean 4.33.0 with Init. See ANA-001_Sn.md for assumptions and scope.
-/

namespace Anomalon.ANA001

namespace FirstAdmission

/-! ## 1.1 Pre-Grammar First Admission (Zero `Tally`, Zero `Nat`) -/

/-- Starting with an empty expression space `Empty`, no report map can ever emit a report. -/
theorem no_report_in_empty_expr : ¬ ∃ (_rep : Unit → Empty), True := by
  rintro ⟨rep, _⟩
  exact nomatch (rep ())

/-- Pre-grammar transition record before `Tally := empty | extend` is accepted:
- `R`: arbitrary type of available reports,
- `M`: arbitrary type of count labels with two distinct labels `cZero ≠ cOne`,
- `val0`, `val1`: meaning maps at step 0 (empty repertoire) and step 1 (post-admission repertoire),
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

/-- **Main First-Admission Theorem (pre-grammar, zero `Tally`, zero `Nat`):**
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

end Anomalon.ANA001
