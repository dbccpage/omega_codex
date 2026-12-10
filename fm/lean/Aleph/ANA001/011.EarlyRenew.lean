import Aleph.ANA001.«007.FourTerms»

/-!
# Renew boundary

This file defines a one-point report system that keeps its initial report and
has no element denoting the enlarged count, so the renew term fails.
Stem `Early`: the renew term is taken on before this one-shot carrier supports it.

AuthorityEffect: None.

Terms: `drop_renew_boundary` holds on `dropRenewOneShot`.

DAG section: `aleph:sec_3A`.

Restates `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` lines
1757-1785 (renew boundary in `namespace SN`).
-/

namespace Aleph.ANA001.EarlyRenew

open Aleph.ANA001.FourTerms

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

end Aleph.ANA001.EarlyRenew
