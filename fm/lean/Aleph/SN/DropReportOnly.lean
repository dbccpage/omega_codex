import Aleph.SN.FourTerms

/-!
# Initial-report boundary

This file defines a one-point report system whose initial report term fails
while the renew term still holds for the empty count.

AuthorityEffect: None.

Terms: `drop_report_only_boundary` holds on `dropReportOnly`.

DAG section: `aleph:sec_3A`.

Restates `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` lines
1787-1814 (initial-report boundary in `namespace SN`).
-/

namespace Aleph.SN.DropReportOnly

open Aleph.SN.FourTerms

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

end Aleph.SN.DropReportOnly
