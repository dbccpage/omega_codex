/-!
# Aleph.Discovery.PartitionAppendObstruction

AuthorityEffect: None.

Formalizes the obstruction to appending or prepending partition-only words:
`K [7] = K [8]`, while `K [7, 7] ≠ K [7, 8]` (and `K [8, 7] ≠ K [7, 7]`).
Demonstrates that a partition-only kernel `K` cannot support an append/prepend
transition without carrying the ordered literal dictionary `(word, dict)` as in LLR.

Also replaces silent zero-fallback `table.getD i 0` with a checked `Option`
combination `combineLLROption`, and proves the general composition law
`combineLLROption (normalizeLLR u) (normalizeLLR v) = some (normalizeLLR (u ++ v))`.
Minimality of dictionary retention across arbitrary admissible demands remains
an open research obligation and is not claimed here.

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

theorem mem_lastOccurrences {a : Nat} (w : List Nat) : a ∈ lastOccurrences w ↔ a ∈ w := by
  induction w with
  | nil => simp [lastOccurrences]
  | cons b w ih =>
    by_cases hb : b ∈ w
    · simp only [lastOccurrences, if_pos hb, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ hb) id⟩
    · simp [lastOccurrences, hb, ih]

private theorem lastOccurrences_append (u v : List Nat) :
    lastOccurrences (u ++ v) =
      (lastOccurrences u).filter (fun a => decide (a ∉ v)) ++ lastOccurrences v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    by_cases hu : a ∈ u <;> by_cases hv : a ∈ v <;>
      simp [lastOccurrences, List.mem_append, hu, hv, ih]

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

/-- Checked total translation over a word using `List.mapM`; returns `none` on
any out-of-bounds index instead of silently coercing to `0`. -/
def relabelWordChecked (table word : List Nat) : Option (List Nat) :=
  word.mapM (fun i => table[i]?)

/-- Checked LLR certificate combination. Rejects malformed out-of-bounds indices with `none`. -/
def combineLLROption (left right : LLRPair) : Option LLRPair := do
  let dict := left.dict.filter (fun a => decide (a ∉ right.dict)) ++ right.dict
  let relLeft ← relabelWordChecked (left.dict.map dict.idxOf) left.word
  let relRight ← relabelWordChecked (right.dict.map dict.idxOf) right.word
  pure ⟨relLeft ++ relRight, dict⟩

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

/-- Carrying the dictionary separates `[7]` and `[8]`. -/
theorem llr_separates_singletons :
    normalizeLLR [7] ≠ normalizeLLR [8] := by
  decide

private theorem idxOf_lt_length {α : Type} [BEq α] [LawfulBEq α] {a : α} {l : List α}
    (ha : a ∈ l) : l.idxOf a < l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.idxOf_cons]
    by_cases hax : x == a
    · simp [hax]
    · have hne : a ≠ x := fun e => hax (by simp [e])
      have hxs : a ∈ xs := (List.mem_cons.mp ha).resolve_left hne
      simp [hax, ih hxs]

private theorem getElem_idxOf {α : Type} [BEq α] [LawfulBEq α] {a : α} {l : List α}
    (ha : a ∈ l) : l[l.idxOf a]'(idxOf_lt_length ha) = a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.idxOf_cons]
    by_cases hax : x == a
    · have heq : x = a := beq_iff_eq.mp hax
      simp [heq]
    · have hne : a ≠ x := fun e => hax (by simp [e])
      have hxs : a ∈ xs := (List.mem_cons.mp ha).resolve_left hne
      simp [hax, ih hxs]

private theorem relabel_map_checked (d dict xs : List Nat) (hsub : ∀ x ∈ xs, x ∈ d) :
    (xs.map d.idxOf).mapM (fun i => (d.map dict.idxOf)[i]?) = some (xs.map dict.idxOf) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hxd : x ∈ d := hsub x List.mem_cons_self
    have hlt : d.idxOf x < d.length := idxOf_lt_length hxd
    have hlt2 : d.idxOf x < (d.map dict.idxOf).length := by simpa using hlt
    have h1 : (d.map dict.idxOf)[d.idxOf x]? = some (dict.idxOf x) := by
      rw [List.getElem?_eq_getElem hlt2, List.getElem_map, getElem_idxOf hxd]
    have h2 := ih fun y hy => hsub y (List.mem_cons_of_mem x hy)
    rw [List.map_cons, List.mapM_cons, h1]
    dsimp only [bind, Option.bind]
    rw [h2]
    rfl

private theorem relabel_normalize_checked (vals dict : List Nat) :
    relabelWordChecked ((lastOccurrences vals).map dict.idxOf)
      (vals.map (lastOccurrences vals).idxOf) = some (vals.map dict.idxOf) :=
  relabel_map_checked (lastOccurrences vals) dict vals
    (fun _ hx => (mem_lastOccurrences vals).mpr hx)

/-- General checked composition law: combining normalized LLR certificates of `u`
and `v` succeeds (no out-of-bounds indices) and equals `normalizeLLR (u ++ v)`. -/
theorem combineLLROption_normalizeLLR (u v : List Nat) :
    combineLLROption (normalizeLLR u) (normalizeLLR v) = some (normalizeLLR (u ++ v)) := by
  unfold combineLLROption normalizeLLR
  dsimp only
  have hd :
      (lastOccurrences u).filter (fun a => decide (a ∉ lastOccurrences v)) ++ lastOccurrences v =
        lastOccurrences (u ++ v) := by
    simp only [lastOccurrences_append, mem_lastOccurrences]
  rw [hd, relabel_normalize_checked, relabel_normalize_checked]
  simp [List.map_append]

/-- Malformed certificates with out-of-bounds indices fail cleanly with `none`
instead of silently coercing to `0`. -/
theorem combineLLROption_rejects_oob :
    combineLLROption ⟨[9], [7]⟩ ⟨[0], [8]⟩ = none := by
  decide

#print axioms K_singleton_eq
#print axioms partition_append_obstruction
#print axioms no_partition_only_append_decoder
#print axioms llr_separates_singletons
#print axioms combineLLROption_normalizeLLR
#print axioms combineLLROption_rejects_oob

end Aleph.Discovery.PartitionAppendObstruction
