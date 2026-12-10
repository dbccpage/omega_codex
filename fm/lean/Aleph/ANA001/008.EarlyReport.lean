import Aleph.ANA001.«007.FourTerms»

/-!
# Empty carrier boundary

This file defines a report system on `Empty` where the initial report term and
the renew term both fail, and the retain and distinct terms hold.
Stem `Early`: the report term is taken on before this empty carrier supports it.

AuthorityEffect: None.

Terms: `drop_report_empty_boundary` holds on `dropReportEmpty`.

DAG section: `aleph:sec_3A`.

Restates `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` lines
1676-1703 (empty-carrier boundary in `namespace SN`).
-/

namespace Aleph.ANA001.EarlyReport

open Aleph.ANA001.FourTerms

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

end Aleph.ANA001.EarlyReport
