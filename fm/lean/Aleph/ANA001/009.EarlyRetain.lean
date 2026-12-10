import Aleph.ANA001.«007.FourTerms»

/-!
# Retain boundary

This file defines a report system whose initial report sits outside the counted
list, so the retain term fails and the other three terms hold.
Stem `Early`: the retain term is taken on before this counted list supports it.

AuthorityEffect: None.

Terms: `drop_retain_boundary` holds on `dropRetainExternal`.

DAG section: `aleph:sec_3A`.

Restates `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` lines
1705-1730 (retain boundary in `namespace SN`).
-/

namespace Aleph.ANA001.EarlyRetain

open Aleph.ANA001.FourTerms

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

end Aleph.ANA001.EarlyRetain
