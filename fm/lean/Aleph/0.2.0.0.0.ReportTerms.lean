/-!
# Four report terms

This file defines a report system and four terms on it. On those four terms
the carrier holds two reports whose labels differ.

AuthorityEffect: None.

Terms: `four_terms_second_report` holds on `T_report`, `T_retain`, `T_distinct`,
and `T_renew`.

DAG section: `aleph:sec_3A`.

Restates `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` lines
1623-1671 (the four-term report system in `namespace SN`).
-/

set_option autoImplicit false

namespace Aleph.ReportTerms

structure ReportSystem where
  R : Type
  M : Type
  cZero : M
  cOne : M
  lblNe : cZero ≠ cOne
  val0 : R → M
  val1 : R → M
  count : List R → M
  countNil : count [] = cZero
  initRep : Option R
  rep1 : List R

def T_report (S : ReportSystem) : Prop :=
  ∃ r0 : S.R, S.initRep = some r0 ∧ S.val0 r0 = S.cZero

def T_retain (S : ReportSystem) : Prop :=
  ∀ r0 : S.R, S.initRep = some r0 → r0 ∈ S.rep1

def T_distinct (S : ReportSystem) : Prop :=
  (∀ r0 : S.R, S.initRep = some r0 → S.val1 r0 = S.val0 r0) ∧
  (∀ r0 : S.R, r0 ∈ S.rep1 → S.count S.rep1 = S.cOne)

def T_renew (S : ReportSystem) : Prop :=
  ∃ r1 : S.R, S.val1 r1 = S.count S.rep1

theorem four_terms_second_report (S : ReportSystem)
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

theorem second_report_labels_differ (S : ReportSystem)
    (hRep : T_report S) (hRet : T_retain S) (hDist : T_distinct S) (hRen : T_renew S) :
    ∃ r0 r1 : S.R, r1 ≠ r0 := by
  rcases four_terms_second_report S hRep hRet hDist hRen with ⟨r0, r1, hNe, _, _⟩
  exact ⟨r0, r1, hNe⟩

end Aleph.ReportTerms

/-! ## Public theorem axiom census -/

#print axioms Aleph.ReportTerms.four_terms_second_report
#print axioms Aleph.ReportTerms.second_report_labels_differ
