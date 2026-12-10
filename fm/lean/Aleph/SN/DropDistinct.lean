import Aleph.SN.FourTerms

/-!
# Distinct boundary

This file defines a one-point report system that rebinds the label of its
single report, so the distinct term fails and the other three terms hold.

AuthorityEffect: None.

Terms: `drop_distinct_boundary` holds on `dropDistinctRebind`.

DAG section: `aleph:sec_3A`.

Restates `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` lines
1732-1755 (distinct boundary in `namespace SN`).
-/

namespace Aleph.SN.DropDistinct

open Aleph.SN.FourTerms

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

end Aleph.SN.DropDistinct
