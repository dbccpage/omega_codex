/-!
# Aleph.Discovery.PartitionAppendObstruction

AuthorityEffect: None.

Formalizes the obstruction to appending or prepending partition-only words:
`K [7] = K [8]`, while `K [7, 7] ≠ K [7, 8]` (and `K [8, 7] ≠ K [7, 7]`).
Demonstrates that a partition-only kernel `K` cannot support an append/prepend
transition without carrying the ordered literal dictionary `(word, dict)` as in LLR.

Terms: finite `List Nat` columns and exact list equality.
-/

namespace Aleph.Discovery.PartitionAppendObstruction

/-- Witnessed functional obstruction matching `Aleph.Obstruction.O`. -/
def O {X R Q : Type} (pi : X → R) (need : X → Q) (a b : X) : Prop :=
  pi a = pi b ∧ need a ≠ need b

/-- Last-occurrence deduplicated dictionary, matching `lastOccurrences` in `0.8.1.0.5`. -/
def lastOccurrences : List Nat → List Nat
  | [] => []
  | a :: t => if a ∈ t then lastOccurrences t else a :: lastOccurrences t

/-- Partition-only last-literal index word `K(w)`, erasing the literal dictionary. -/
def K (w : List Nat) : List Nat :=
  let dict := lastOccurrences w
  w.map dict.idxOf

/-- Labeled LLR certificate `(word, dict)` preserving both the index word and dictionary. -/
structure LLRPair where
  word : List Nat
  dict : List Nat
  deriving DecidableEq

def normalizeLLR (w : List Nat) : LLRPair :=
  let dict := lastOccurrences w
  ⟨w.map dict.idxOf, dict⟩

def combineLLR (left right : LLRPair) : LLRPair :=
  let dict := left.dict.filter (fun a => decide (a ∉ right.dict)) ++ right.dict
  let relabel (cert : LLRPair) :=
    let table := cert.dict.map dict.idxOf
    cert.word.map (fun i => table.getD i 0)
  ⟨relabel left ++ relabel right, dict⟩

theorem K_singleton_eq : K [7] = K [8] := by
  decide

theorem K_prepend_ne : K [7, 7] ≠ K [7, 8] := by
  decide

theorem K_append_ne : K [7, 7] ≠ K [8, 7] := by
  decide

/-- Witnessed obstruction for left-prepend `w ↦ K (7 :: w)`. -/
theorem partition_prepend_obstruction :
    O K (fun w => K (7 :: w)) [7] [8] :=
  ⟨K_singleton_eq, K_prepend_ne⟩

/-- Witnessed obstruction for right-append `w ↦ K (w ++ [7])`. -/
theorem partition_append_obstruction :
    O K (fun w => K (w ++ [7])) [7] [8] :=
  ⟨K_singleton_eq, K_append_ne⟩

/-- No function `f : List Nat → List Nat` can compute `K (7 :: w)` from `K w` alone. -/
theorem no_partition_only_prepend_decoder :
    ¬ ∃ f : List Nat → List Nat, ∀ w, f (K w) = K (7 :: w) := by
  rintro ⟨f, hf⟩
  apply K_prepend_ne
  rw [← hf [7], ← hf [8], K_singleton_eq]

/-- No function `f : List Nat → List Nat` can compute `K (w ++ [7])` from `K w` alone. -/
theorem no_partition_only_append_decoder :
    ¬ ∃ f : List Nat → List Nat, ∀ w, f (K w) = K (w ++ [7]) := by
  rintro ⟨f, hf⟩
  apply K_append_ne
  change K ([7] ++ [7]) = K ([8] ++ [7])
  rw [← hf [7], ← hf [8], K_singleton_eq]

/-- Carrying the dictionary separates `[7]` and `[8]` and restores exact append compatibility. -/
theorem llr_separates_singletons :
    normalizeLLR [7] ≠ normalizeLLR [8] := by
  decide

theorem llr_combine_concrete :
    combineLLR (normalizeLLR [7]) (normalizeLLR [7]) = normalizeLLR [7, 7] ∧
    combineLLR (normalizeLLR [7]) (normalizeLLR [8]) = normalizeLLR [7, 8] ∧
    combineLLR (normalizeLLR [8]) (normalizeLLR [7]) = normalizeLLR [8, 7] := by
  decide

#print axioms K_singleton_eq
#print axioms K_prepend_ne
#print axioms K_append_ne
#print axioms partition_prepend_obstruction
#print axioms partition_append_obstruction
#print axioms no_partition_only_prepend_decoder
#print axioms no_partition_only_append_decoder
#print axioms llr_separates_singletons
#print axioms llr_combine_concrete

end Aleph.Discovery.PartitionAppendObstruction
