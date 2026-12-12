import Aleph.«0.8.1.0.3.LastLiteralReportLaws»
import Aleph.«0.8.1.0.1.FiniteReportReadouts»
import Aleph.«0.4.4.0.17.Compression»

/-!
An accepted last-literal certificate is the canonical word of its rows, so the
existing obstruction, factoring, readout, and adequacy equivalences apply to it.

`IR.FactorsOn`, `Compression.FactorsOn`, and
`OmegaCodexEschaton.RelativeCompression.FactorsOn` are the same predicate.
Decoding the empty observed image is a different obligation from a total map
out of an empty carrier.
-/

namespace Aleph.FiniteReport

open Reasoning.ObserverResolution (fiberIdx)
open OmegaCodexEschaton.RelativeCompression (Adequate)

theorem ir_factorsOn_compression (D : List Nat) (p q : Nat → Nat) :
    IR.FactorsOn D p q ↔ Compression.FactorsOn D p q :=
  Iff.rfl

theorem ir_factorsOn_relative (D : List Nat) (p q : Nat → Nat) :
    IR.FactorsOn D p q ↔
      OmegaCodexEschaton.RelativeCompression.FactorsOn D p q :=
  Iff.rfl

theorem accepted_llr_obstruction_iff {A : Type u} {rows : IR.Rows} {cert : IR.LLR}
    (ok : IR.llrCheck rows cert = true) (need : Nat → A) {x y : Nat}
    (hx : x ∈ IR.domain rows) (hy : y ∈ IR.domain rows) :
    cert = IR.llrOfRows rows ∧
      (Aleph.Obstruction.O (fiberIdx (IR.domain rows) (IR.read rows)) need x y ↔
        Aleph.Obstruction.O (IR.read rows) need x y) := by
  obtain ⟨_, rfl⟩ := (IR.llrCheck_exact rows cert).mp ok
  exact ⟨rfl, canonical_obstruction_iff (IR.read rows) need hx hy⟩

theorem accepted_llr_factors_iff {rows : IR.Rows} {cert : IR.LLR}
    (ok : IR.llrCheck rows cert = true) (need : Nat → Nat) :
    cert.word = canonicalLabels (IR.domain rows) (IR.read rows) ∧
      (OmegaCodexEschaton.RelativeCompression.FactorsOn (IR.domain rows)
          (fiberIdx (IR.domain rows) (IR.read rows)) need ↔
        OmegaCodexEschaton.RelativeCompression.FactorsOn (IR.domain rows)
          (IR.read rows) need) := by
  obtain ⟨_, rfl⟩ := (IR.llrCheck_exact rows cert).mp ok
  exact ⟨rfl, canonical_factors_iff (IR.domain rows) (IR.read rows) need⟩

theorem accepted_llr_readout_iff {A : Type u} {rows : IR.Rows} {cert : IR.LLR}
    (ok : IR.llrCheck rows cert = true) (need : Nat → A) :
    cert = IR.llrOfRows rows ∧
      ((∃ d : Nat → A, ∀ x ∈ IR.domain rows,
          d (fiberIdx (IR.domain rows) (IR.read rows) x) = need x) ↔
        ∃ d : Nat → A, ∀ x ∈ IR.domain rows, d (IR.read rows x) = need x) := by
  obtain ⟨_, rfl⟩ := (IR.llrCheck_exact rows cert).mp ok
  exact ⟨rfl, canonical_readout_iff (IR.domain rows) (IR.read rows) need⟩

theorem accepted_llr_adequate_iff {rows : IR.Rows} {cert : IR.LLR}
    (ok : IR.llrCheck rows cert = true) (questions : List (Nat → Nat)) :
    cert = IR.llrOfRows rows ∧
      (Adequate (IR.domain rows) questions
          (fiberIdx (IR.domain rows) (IR.read rows)) ↔
        Adequate (IR.domain rows) questions (IR.read rows)) := by
  obtain ⟨_, rfl⟩ := (IR.llrCheck_exact rows cert).mp ok
  exact ⟨rfl, canonical_adequate_iff (IR.domain rows) questions (IR.read rows)⟩

theorem accepted_llr_row_obstruction_iff {A : Type u} {rows : IR.Rows} {cert : IR.LLR}
    (ok : IR.llrCheck rows cert = true) (need : Fin rows.length → A)
    (i j : Fin rows.length) :
    Aleph.Obstruction.O (fun k : Fin rows.length => cert.word[k.val]?) need i j ↔
      Aleph.Obstruction.O (fun k : Fin rows.length => rows[k].2) need i j :=
  accepted_row_obstruction_iff (IR.llrCheck_implies_check ok) need i j

/-- The empty table has an empty last-literal certificate and decodes to the
empty value column. That is not a total decoder `Unit → Empty`. -/
theorem empty_decode_is_not_total_empty_decoder :
    IR.llrCheck ([] : IR.Rows) ⟨[], []⟩ = true ∧
      IR.decode [] [] = some ([] : List Nat) ∧
      ¬ Aleph.Obstruction.Factors Aleph.Obstruction.emptyReport
          Aleph.Obstruction.emptyAnswer := by
  refine ⟨(IR.empty_certificate ⟨[], []⟩).mpr rfl, rfl,
    Aleph.Obstruction.empty_source_no_factors⟩

#print axioms ir_factorsOn_compression
#print axioms ir_factorsOn_relative
#print axioms accepted_llr_obstruction_iff
#print axioms accepted_llr_factors_iff
#print axioms accepted_llr_readout_iff
#print axioms accepted_llr_adequate_iff
#print axioms accepted_llr_row_obstruction_iff
#print axioms empty_decode_is_not_total_empty_decoder

end Aleph.FiniteReport
