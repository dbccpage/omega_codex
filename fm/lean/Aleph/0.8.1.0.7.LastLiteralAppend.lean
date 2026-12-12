import Aleph.«0.8.1.0.5.LastLiteralCanonical»

/-! Combine last-literal certificates for adjacent finite columns.
AuthorityEffect: None. -/

namespace Aleph.FiniteReport.IR

set_option autoImplicit false

private theorem lastOccurrences_append (u v : List Nat) :
    lastOccurrences (u ++ v) =
      (lastOccurrences u).filter (fun a => decide (a ∉ v)) ++ lastOccurrences v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    by_cases hu : a ∈ u <;> by_cases hv : a ∈ v <;>
      simp [lastOccurrences, List.mem_append, hu, hv, ih]

/-- Combine the dictionaries, then relabel each word through its dictionary's
translation table. The left dictionary contributes only literals absent from the
right. The laws below apply to structural certificates with in-bounds labels. -/
def combine (left right : LLR) : LLR :=
  let dict := left.dict.filter (fun a => decide (a ∉ right.dict)) ++ right.dict
  let relabel (cert : LLR) :=
    let table := cert.dict.map dict.idxOf
    cert.word.map (fun i => table.getD i 0)
  ⟨relabel left ++ relabel right, dict⟩

private theorem relabel_normalize (vals dict : List Nat) :
    let c := normalizeColumn vals
    c.word.map (fun i => (c.dict.map dict.idxOf).getD i 0) = vals.map dict.idxOf := by
  let c := normalizeColumn vals
  change c.word.map (fun i => (c.dict.map dict.idxOf).getD i 0) = _
  have read : c.word.map (fun i => c.dict.getD i 0) = vals := normalizeColumn_read vals
  rw [← read, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hb : i < c.dict.length := (normalize_structural vals).1 i hi
  have hm : i < (c.dict.map dict.idxOf).length := by simpa using hb
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
    List.getElem?_eq_getElem hb, List.getElem_map, Option.getD_some, Function.comp_apply]

/-- Direct combination agrees with normalization of the concatenated column. -/
theorem combine_normalizeColumn (u v : List Nat) :
    combine (normalizeColumn u) (normalizeColumn v) = normalizeColumn (u ++ v) := by
  let a := normalizeColumn u
  let b := normalizeColumn v
  let d := a.dict.filter (fun x => decide (x ∉ b.dict)) ++ b.dict
  have hd : d = (normalizeColumn (u ++ v)).dict := by
    simp only [d, a, b, normalizeColumn_dict, lastOccurrences_append, mem_lastOccurrences]
  change LLR.mk
    (a.word.map (fun i => (a.dict.map d.idxOf).getD i 0) ++
      b.word.map (fun i => (b.dict.map d.idxOf).getD i 0)) d = _
  rw [relabel_normalize, relabel_normalize, ← List.map_append, hd, ← normalizeColumn_word]

/-- Combining structural certificates preserves structural validity and
reconstructs the concatenation of their decoded columns. -/
theorem combine_reconstructs {a b : LLR} (ha : a.Structural) (hb : b.Structural) :
    (combine a b).Structural ∧
      decode (combine a b).word (combine a b).dict =
        (do
          let u ← decode a.word a.dict
          let v ← decode b.word b.dict
          pure (u ++ v)) := by
  obtain ⟨u, hu, rfl⟩ := (structural_iff_decode_normalize a).mp ha
  obtain ⟨v, hv, rfl⟩ := (structural_iff_decode_normalize b).mp hb
  rw [combine_normalizeColumn, column_domain_read, hu, hv]
  exact ⟨normalize_structural _, rfl⟩

@[simp] theorem combine_empty_left {c : LLR} (h : c.Structural) :
    combine (normalizeColumn []) c = c := by
  obtain ⟨v, _, rfl⟩ := (structural_iff_decode_normalize c).mp h
  rw [combine_normalizeColumn, List.nil_append]

@[simp] theorem combine_empty_right {c : LLR} (h : c.Structural) :
    combine c (normalizeColumn []) = c := by
  obtain ⟨v, _, rfl⟩ := (structural_iff_decode_normalize c).mp h
  rw [combine_normalizeColumn, List.append_nil]

theorem combine_assoc {a b c : LLR} (ha : a.Structural) (hb : b.Structural)
    (hc : c.Structural) : combine (combine a b) c = combine a (combine b c) := by
  obtain ⟨u, _, rfl⟩ := (structural_iff_decode_normalize a).mp ha
  obtain ⟨v, _, rfl⟩ := (structural_iff_decode_normalize b).mp hb
  obtain ⟨w, _, rfl⟩ := (structural_iff_decode_normalize c).mp hc
  simp only [combine_normalizeColumn, List.append_assoc]

/-- Validate both unbound certificates using the canonical owner before combining. -/
def combineChecked (left right : LLR) : Option LLR :=
  if structuralCheck left && structuralCheck right then some (combine left right) else none

theorem combineChecked_normalizeColumn (u v : List Nat) :
    combineChecked (normalizeColumn u) (normalizeColumn v) = some (normalizeColumn (u ++ v)) := by
  simp [combineChecked, (structuralCheck_exact _).mpr (normalize_structural u),
    (structuralCheck_exact _).mpr (normalize_structural v), combine_normalizeColumn]

theorem combineChecked_spec (left right out : LLR) :
    combineChecked left right = some out ↔
      left.Structural ∧ right.Structural ∧ combine left right = out := by
  by_cases hl : structuralCheck left = true <;> by_cases hr : structuralCheck right = true <;>
    simp [combineChecked, hl, hr, ← structuralCheck_exact]

theorem combineChecked_reject_duplicate :
    combineChecked ⟨[0, 1], [7, 7]⟩ (normalizeColumn [8]) = none := by decide

theorem combineChecked_reject_out_of_bounds :
    combineChecked ⟨[9], [7]⟩ (normalizeColumn [8]) = none := by decide

theorem combineChecked_reject_noncanonical_numbering :
    combineChecked (normalizeColumn []) ⟨[1, 0], [7, 8]⟩ = none := by decide

theorem combineChecked_accept_overlap :
    combineChecked (normalizeColumn [7, 8]) (normalizeColumn [7]) =
      some ⟨[1, 0, 1], [8, 7]⟩ := by decide

#print axioms combineChecked_spec
#print axioms combineChecked_normalizeColumn

end Aleph.FiniteReport.IR
