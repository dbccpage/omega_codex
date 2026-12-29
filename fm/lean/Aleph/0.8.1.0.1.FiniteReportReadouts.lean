import Aleph.«0.8.1.0.0.FiniteReportIR»
import Aleph.«0.0.0.0.4.FiberObstruction»
import InformationTheory.RelativeCompression

/-! A finite canonical word preserves the report kernel on its supplied enumeration.
An exact-value readout can use a report-dependent decoder on that enumeration. -/

namespace Aleph.FiniteReport

open Reasoning.ObserverResolution (Presentation fiberIdx fiberIdx_eq_iff)
open OmegaCodexEschaton.RelativeCompression (Adequate FactorsOn factors_iff_fiberConstant)
open Aleph.Obstruction (O)

theorem canonical_obstruction_iff {A : Type u} {D : List Nat} (p : Presentation)
    (need : Nat → A) {x y : Nat} (hx : x ∈ D) (hy : y ∈ D) :
    O (fiberIdx D p) need x y ↔ O p need x y :=
  and_congr_left fun _ => fiberIdx_eq_iff D p hx hy

/-- Existence of an exact decoder for a specified demand on this domain is invariant. -/
theorem canonical_factors_iff (D : List Nat) (p need : Nat → Nat) :
    FactorsOn D (fiberIdx D p) need ↔ FactorsOn D p need := by
  rw [factors_iff_fiberConstant, factors_iff_fiberConstant]
  constructor
  · intro h x hx y hy eq
    exact h x hx y hy ((fiberIdx_eq_iff D p hx hy).mpr eq)
  · intro h x hx y hy eq
    exact h x hx y hy ((fiberIdx_eq_iff D p hx hy).mp eq)

/-- Total decoders for either numerical report compose with the finite translations
between the two reports. This also covers an arbitrary output type with no default. -/
theorem canonical_readout_iff {A : Type u} (D : List Nat) (p : Presentation) (need : Nat → A) :
    (∃ d : Nat → A, ∀ x ∈ D, d (fiberIdx D p x) = need x) ↔
      ∃ d : Nat → A, ∀ x ∈ D, d (p x) = need x := by
  obtain ⟨valueOfLabel, atLabel⟩ := (canonical_factors_iff D p p).mpr ⟨id, fun _ _ => rfl⟩
  obtain ⟨labelOfValue, atValue⟩ :=
    (canonical_factors_iff D p (fiberIdx D p)).mp ⟨id, fun _ _ => rfl⟩
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d ∘ labelOfValue, fun x hx => (congrArg d (atValue x hx)).trans (hd x hx)⟩
  · rintro ⟨d, hd⟩
    exact ⟨d ∘ valueOfLabel, fun x hx => (congrArg d (atLabel x hx)).trans (hd x hx)⟩

theorem canonical_adequate_iff (D : List Nat) (questions : List (Nat → Nat)) (p : Presentation) :
    Adequate D questions (fiberIdx D p) ↔ Adequate D questions p := by
  constructor
  · intro h x hx y hy eq
    exact h x hx y hy ((fiberIdx_eq_iff D p hx hy).mpr eq)
  · intro h x hx y hy eq
    exact h x hx y hy ((fiberIdx_eq_iff D p hx hy).mp eq)

/-- An accepted serialized word returns the same witness for any need on row positions. -/
theorem accepted_row_obstruction_iff {A : Type u} {rows : IR.Rows} {certificate : List Nat}
    (ok : IR.check rows certificate = true) (need : Fin rows.length → A) (i j : Fin rows.length) :
    O (fun k : Fin rows.length => certificate[k.val]?) need i j ↔
      O (fun k : Fin rows.length => rows[k].2) need i j :=
  and_congr_left fun _ => (IR.check_sound ok).2 i j

/-- On the two-point domain, the zero-status demand for the successor descends
through a constant report. Its two exact successor values give a witnessed obstruction. -/
theorem successor_zero_status_and_exact :
    FactorsOn [0, 1] (fun _ => 0) (fun x => if x + 1 = 0 then 0 else 1) ∧
      O (fun _ : Nat => 0) Nat.succ 0 1 ∧ ¬ FactorsOn [0, 1] (fun _ => 0) Nat.succ := by
  refine ⟨⟨fun _ => 1, fun x _ => by simp⟩, ⟨rfl, by decide⟩, ?_⟩
  intro factor
  have eq := (factors_iff_fiberConstant _ _ _).mp factor 0 (by simp) 1 (by simp) rfl
  exact (by decide : Nat.succ 0 ≠ Nat.succ 1) eq

/-- Both single-row reports have the same canonical word. A decoder shared
across these two value assignments cannot reconstruct the two source literals. -/
theorem same_word_has_no_shared_value_decoder :
    canonicalLabels [0] (fun _ => 7) = canonicalLabels [0] (fun _ => 8) ∧
      ¬ ∃ d : Nat → Nat, d (fiberIdx [0] (fun _ => 7) 0) = 7 ∧
        d (fiberIdx [0] (fun _ => 8) 0) = 8 := by
  refine ⟨rfl, ?_⟩
  rintro ⟨d, h₇, h₈⟩
  change d 0 = 7 at h₇
  change d 0 = 8 at h₈
  omega

#print axioms canonical_obstruction_iff
#print axioms canonical_factors_iff
#print axioms canonical_readout_iff
#print axioms canonical_adequate_iff
#print axioms accepted_row_obstruction_iff
#print axioms successor_zero_status_and_exact
#print axioms same_word_has_no_shared_value_decoder

end Aleph.FiniteReport
