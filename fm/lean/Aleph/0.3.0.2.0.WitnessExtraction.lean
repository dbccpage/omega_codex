import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Witness extraction

This file defines consult, answer, and `extractWitness` on a report sheet.
`extractWitness` returns the input sheet on every branch. A wrong answer
supplies a mistake witness between the consulted occasion and the occasion
that was answered. The sheet is not updated.

AuthorityEffect: None.

Terms: `consult_some` holds on membership in the listed occasions.
`wrong_answer_is_mistake` holds on that consulted pair.

DAG section: `aleph:sec_7`.

Restates `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` lines
9174-9299.
-/

namespace Aleph.WitnessExtraction

structure Sheet (H : Type) where
  report : H → Nat

def consult {H : Type} (W : List H) (σ : Sheet H) (x : H) : Option H :=
  W.find? (fun y => decide (σ.report y = σ.report x))

theorem consult_some {H : Type} (W : List H) (σ : Sheet H) {x : H} (hx : x ∈ W) :
    ∃ h, consult W σ x = some h := by
  unfold consult
  cases hf : W.find? (fun y => decide (σ.report y = σ.report x)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (decide_eq_true rfl) (hf x hx)
  | some h => exact ⟨h, rfl⟩

theorem consult_spec {H : Type} {W : List H} {σ : Sheet H} {x h : H}
    (hc : consult W σ x = some h) : σ.report h = σ.report x ∧ h ∈ W :=
  ⟨of_decide_eq_true
      (List.find?_some (p := fun y => decide (σ.report y = σ.report x)) hc),
    List.mem_of_find?_eq_some hc⟩

def answer {H A : Type} (need : H → A) (W : List H) (σ : Sheet H) (x : H) : Option A :=
  (consult W σ x).map need

def Mistake {H A : Type} (need : H → A) (σ : Sheet H) (h x : H) : Prop :=
  σ.report h = σ.report x ∧ need h ≠ need x

theorem wrong_answer_is_mistake {H A : Type} (need : H → A) (W : List H) (σ : Sheet H)
    {x : H} (hx : x ∈ W) (hwrong : answer need W σ x ≠ some (need x)) :
    ∃ h, consult W σ x = some h ∧ Mistake need σ h x := by
  obtain ⟨h, hc⟩ := consult_some W σ hx
  refine ⟨h, hc, (consult_spec hc).1, ?_⟩
  intro hn
  apply hwrong
  unfold answer
  rw [hc]
  exact congrArg some hn

/-- Returns the input sheet. The mistake witness is `extract_witness_on_wrong`. -/
def extractWitness {H A : Type} [DecidableEq A] (need : H → A) (W : List H) (σ : Sheet H) (x : H) :
    Sheet H :=
  match consult W σ x with
  | some h => if need h = need x then σ else σ
  | none => σ

theorem right_answer_extract_witness_noop {H A : Type} [DecidableEq A] (need : H → A) (W : List H)
    (σ : Sheet H) {x : H} (hright : answer need W σ x = some (need x)) :
    extractWitness need W σ x = σ := by
  unfold extractWitness answer at *
  cases hc : consult W σ x with
  | none => rfl
  | some h =>
    rw [hc] at hright
    have hn : need h = need x := Option.some.inj hright
    simp [hn]

/-- The mistake witness is the consulted pair. The sheet is not an output. -/
theorem extract_witness_on_wrong {H A : Type} (need : H → A) (W : List H) (σ : Sheet H)
    {x : H} (hx : x ∈ W) (hwrong : answer need W σ x ≠ some (need x)) :
    ∃ h, consult W σ x = some h ∧ Mistake need σ h x :=
  wrong_answer_is_mistake need W σ hx hwrong

/-- `Mistake` is the same pair shape as `Aleph.Obstruction.O` at the sheet's report
(relocated from `0.2.3.1.10.FiberDescentClassifier` to eliminate upward-rung import). -/
theorem mistake_iff_O {H A : Type} (need : H → A) (σ : Sheet H) (h x : H) :
    Mistake need σ h x ↔ Aleph.Obstruction.O σ.report need h x :=
  Iff.rfl

#print axioms mistake_iff_O

end Aleph.WitnessExtraction
