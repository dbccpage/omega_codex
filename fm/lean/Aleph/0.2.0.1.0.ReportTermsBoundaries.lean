import Aleph.«0.2.0.0.0.ReportTerms»

/-!
# Independence boundaries for the four report terms

Consolidates the five single-term independence witnesses formerly split across
`0.2.0.1.0.EmptyReportBoundary` through `0.2.0.1.4.InitialReportBoundary`
(fixing the `StableLabelBoundary` vs `drop_distinct_boundary` mismatch):

* `Aleph.EmptyReportBoundary.dropReportEmpty` — drops `T_report` and `T_renew` on `Empty`
* `Aleph.RetainBoundary.dropRetainExternal` — drops only `T_retain`
* `Aleph.DistinctLabelBoundary.dropDistinctRebind` — drops only `T_distinct`
* `Aleph.RenewBoundary.dropRenewOneShot` — drops only `T_renew`
* `Aleph.InitialReportBoundary.dropReportOnly` — drops only `T_report` on `Unit`

AuthorityEffect: None.

Terms: each boundary theorem holds on its concrete `ReportSystem` witness.

DAG section: `aleph:sec_3A`.
-/

set_option autoImplicit false

open Aleph.ReportTerms

namespace Aleph.EmptyReportBoundary

def dropReportEmpty : ReportSystem where
  R := Empty
  M := Bool
  cZero := false
  cOne := true
  lblNe := Bool.noConfusion
  val0 := Empty.elim
  val1 := Empty.elim
  count := fun _ => false
  countNil := rfl
  initRep := none
  rep1 := []

theorem drop_report_empty_boundary :
    ¬ T_report dropReportEmpty ∧
    T_retain dropReportEmpty ∧
    T_distinct dropReportEmpty ∧
    ¬ T_renew dropReportEmpty ∧
    (∀ x y : dropReportEmpty.R, x = y) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨r0, _⟩; exact nomatch r0
  · intro r0; exact nomatch r0
  · intro r0; exact nomatch r0
  · intro r0; exact nomatch r0
  · rintro ⟨r1, _⟩; exact nomatch r1
  · intro x; exact nomatch x

end Aleph.EmptyReportBoundary

namespace Aleph.RetainBoundary

def dropRetainExternal : ReportSystem where
  R := Unit
  M := Bool
  cZero := false
  cOne := true
  lblNe := Bool.noConfusion
  val0 := fun _ => false
  val1 := fun _ => false
  count := fun xs => match xs with | [] => false | _ :: _ => true
  countNil := rfl
  initRep := some ()
  rep1 := []

theorem drop_retain_boundary :
    T_report dropRetainExternal ∧
    ¬ T_retain dropRetainExternal ∧
    T_distinct dropRetainExternal ∧
    T_renew dropRetainExternal ∧
    (∀ x y : dropRetainExternal.R, x = y) := by
  refine ⟨⟨(), rfl, rfl⟩, ?_, ⟨fun _ _ => rfl, ?_⟩, ⟨(), rfl⟩, fun () () => rfl⟩
  · intro hRet
    exact nomatch (hRet () rfl)
  · intro _ hMem
    exact nomatch hMem

end Aleph.RetainBoundary

namespace Aleph.DistinctLabelBoundary

def dropDistinctRebind : ReportSystem where
  R := Unit
  M := Bool
  cZero := false
  cOne := true
  lblNe := Bool.noConfusion
  val0 := fun _ => false
  val1 := fun _ => true
  count := fun xs => match xs with | [] => false | _ :: _ => true
  countNil := rfl
  initRep := some ()
  rep1 := [()]

theorem drop_distinct_boundary :
    T_report dropDistinctRebind ∧
    T_retain dropDistinctRebind ∧
    ¬ T_distinct dropDistinctRebind ∧
    T_renew dropDistinctRebind ∧
    (∀ x y : dropDistinctRebind.R, x = y) := by
  refine ⟨⟨(), rfl, rfl⟩, fun () _ => List.Mem.head _, ?_, ⟨(), rfl⟩, fun () () => rfl⟩
  intro ⟨hPres, _⟩
  exact Bool.noConfusion (hPres () rfl)

end Aleph.DistinctLabelBoundary

namespace Aleph.RenewBoundary

def dropRenewOneShot : ReportSystem where
  R := Unit
  M := Bool
  cZero := false
  cOne := true
  lblNe := Bool.noConfusion
  val0 := fun _ => false
  val1 := fun _ => false
  count := fun xs => match xs with | [] => false | _ :: _ => true
  countNil := rfl
  initRep := some ()
  rep1 := [()]

theorem drop_renew_boundary :
    T_report dropRenewOneShot ∧
    T_retain dropRenewOneShot ∧
    T_distinct dropRenewOneShot ∧
    ¬ T_renew dropRenewOneShot ∧
    (∀ x y : dropRenewOneShot.R, x = y) := by
  refine ⟨⟨(), rfl, rfl⟩, fun () _ => List.Mem.head _, ⟨fun _ _ => rfl, ?_⟩, ?_, fun () () => rfl⟩
  · intro _ hMem
    cases hMem with
    | head => rfl
    | tail _ h => exact nomatch h
  · rintro ⟨_, hEq⟩
    exact Bool.noConfusion hEq

end Aleph.RenewBoundary

namespace Aleph.InitialReportBoundary

def dropReportOnly : ReportSystem where
  R := Unit
  M := Bool
  cZero := false
  cOne := true
  lblNe := Bool.noConfusion
  val0 := fun _ => false
  val1 := fun _ => false
  count := fun _ => false
  countNil := rfl
  initRep := none
  rep1 := []

theorem drop_report_only_boundary :
    ¬ T_report dropReportOnly ∧
    T_retain dropReportOnly ∧
    T_distinct dropReportOnly ∧
    T_renew dropReportOnly ∧
    (∀ x y : dropReportOnly.R, x = y) := by
  refine ⟨?_, ?_, ⟨fun _ _ => rfl, ?_⟩, ⟨(), rfl⟩, fun () () => rfl⟩
  · rintro ⟨r0, hInit, _⟩
    cases hInit
  · intro r0 hInit
    cases hInit
  · intro r0 hMem
    exact nomatch hMem

end Aleph.InitialReportBoundary

/-! ## Public theorem axiom census -/

#print axioms Aleph.EmptyReportBoundary.drop_report_empty_boundary
#print axioms Aleph.RetainBoundary.drop_retain_boundary
#print axioms Aleph.DistinctLabelBoundary.drop_distinct_boundary
#print axioms Aleph.RenewBoundary.drop_renew_boundary
#print axioms Aleph.InitialReportBoundary.drop_report_only_boundary
