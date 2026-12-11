import Aleph.«0.8.1.0.3.LastLiteralReportLaws»

/-! Intrinsic canonicality of a last-literal certificate on an ordered finite column.
AuthorityEffect: None. -/

namespace Aleph.FiniteReport.IR

open Reasoning.ObserverResolution

set_option autoImplicit false

/-- Delete an occurrence exactly when a later occurrence has the same value.
The surviving subsequence lists its entries in order of their final positions. -/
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

/-- Four separately testable conditions on the stored word and dictionary. -/
def LLR.Structural (c : LLR) : Prop :=
  (∀ i ∈ c.word, i < c.dict.length) ∧ c.dict.Nodup ∧
  (∀ i < c.dict.length, i ∈ c.word) ∧ (lastOccurrences c.word).Pairwise (· < ·)

/-- Strictly increasing lists are determined by membership. Constructive head
comparison avoids the classical permutation-extensionality lemma. -/
private theorem sorted_ext {l r : List Nat} (hl : l.Pairwise (· < ·))
    (hr : r.Pairwise (· < ·)) (members : ∀ i, i ∈ l ↔ i ∈ r) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons y ys => cases (members y).mpr List.mem_cons_self
  | cons x xs ih =>
    cases r with
    | nil => cases (members x).mp List.mem_cons_self
    | cons y ys =>
      obtain ⟨xmin, hxs⟩ := List.pairwise_cons.mp hl
      obtain ⟨ymin, hys⟩ := List.pairwise_cons.mp hr
      have head : x = y := by
        by_cases eq : x = y
        · exact eq
        · have hy := (List.mem_cons.mp ((members y).mpr List.mem_cons_self)).resolve_left (Ne.symm eq)
          have hx := (List.mem_cons.mp ((members x).mp List.mem_cons_self)).resolve_left eq
          exact False.elim (Nat.lt_asymm (xmin y hy) (ymin x hx))
      subst y
      apply congrArg (List.cons x)
      apply ih hxs hys
      intro i
      by_cases eq : i = x
      · subst i
        exact ⟨fun h => False.elim (Nat.lt_irrefl x (xmin x h)),
          fun h => False.elim (Nat.lt_irrefl x (ymin x h))⟩
      · simpa [List.mem_cons, eq] using members i

private theorem range_ordered (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    exact ⟨ih, by simp, fun a ha b hb => by
      obtain rfl : b = n := by simpa using hb
      exact List.mem_range.mp ha⟩

private theorem structural_iff_range (c : LLR) :
    c.Structural ↔ c.dict.Nodup ∧ lastOccurrences c.word = List.range c.dict.length := by
  constructor
  · rintro ⟨bounds, distinct, used, ordered⟩
    refine ⟨distinct, sorted_ext ordered (range_ordered _) ?_⟩
    intro i
    simpa only [mem_lastOccurrences, List.mem_range] using (Iff.intro (bounds i) (used i))
  · rintro ⟨distinct, h⟩
    have hm (i : Nat) : i ∈ c.word ↔ i < c.dict.length := by
      rw [← mem_lastOccurrences, h, List.mem_range]
    exact ⟨fun i => (hm i).mp, distinct, fun i => (hm i).mpr, h ▸ range_ordered _⟩

private theorem last_map (f : Nat → Nat) (w : List Nat)
    (hinj : ∀ a ∈ w, ∀ b ∈ w, f a = f b → a = b) :
    lastOccurrences (w.map f) = (lastOccurrences w).map f := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have same : f a ∈ w.map f ↔ a ∈ w := by
      constructor
      · intro h
        obtain ⟨b, hb, eq⟩ := List.mem_map.mp h
        exact (hinj b (by simp [hb]) a (by simp) eq) ▸ hb
      · exact List.mem_map_of_mem
    have tail := ih fun b hb c hc => hinj b (by simp [hb]) c (by simp [hc])
    by_cases ha : a ∈ w <;> simp [lastOccurrences, same, ha, tail]

private theorem dedup_singletons (w : List Nat) :
    dedupL (w.map (fun x => [x])) = (lastOccurrences w).map (fun x => [x]) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hm : memB [a] (w.map (fun x => [x])) = true ↔ a ∈ w := by
      rw [memB_iff]
      simp
    by_cases ha : a ∈ w
    · simp [lastOccurrences, dedupL_cons, hm.mpr ha, ha, ih]
    · have hn : memB [a] (w.map (fun x => [x])) = false := by
        simpa using (fun h => ha (hm.mp h))
      simp [lastOccurrences, dedupL_cons, hn, ha, ih]

theorem normalizeColumn_dict (v : List Nat) : (normalizeColumn v).dict = lastOccurrences v := by
  let r := columnRows v
  change (dedupL ((domain r).map (sigList [read r]))).map payload = _
  have h : (domain r).map (read r) = v :=
    (domain_map_read (column_consistent v)).trans (column_values v)
  rw [show (domain r).map (sigList [read r]) = v.map (fun x => [x]) by
    rw [← h, List.map_map]; exact List.map_congr_left fun x _ => sigList_single _ x]
  simp [dedup_singletons, List.map_map, Function.comp_def, payload]

private theorem decode_spec (w d : List Nat) :
    ∀ v, decode w d = some v ↔
      (∀ i ∈ w, i < d.length) ∧ w.map (fun i => d.getD i 0) = v := by
  induction w with
  | nil => simp [decode]
  | cons a w ih =>
    intro v
    by_cases ha : a < d.length
    · cases ht : decode w d with
      | none =>
        have no : ¬ ∀ i ∈ w, i < d.length := by
          intro bounded
          have success := (ih _).mpr ⟨bounded, rfl⟩
          simp [ht] at success
        simp [decode, ht, List.mem_cons, ha]
        exact fun all _ => no all
      | some t =>
        obtain ⟨hw, rfl⟩ := (ih t).mp ht
        simp [decode, ht, List.mem_cons, ha, List.getD_eq_getElem?_getD]
        exact fun _ => hw
    · simp [decode, List.mem_cons, ha]

private theorem map_range_get (d : List Nat) :
    (List.range d.length).map (fun i => d.getD i 0) = d := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getD_eq_getElem?_getD, h₂]

private theorem recover_indices (d w : List Nat) (hd : d.Nodup)
    (hw : ∀ i ∈ w, i < d.length) :
    (w.map (fun i => d.getD i 0)).map d.idxOf = w := by
  rw [List.map_map]
  apply Eq.trans _ (List.map_id w)
  apply List.map_congr_left
  intro i hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hw i hi),
    hd.idxOf_getElem]

private theorem last_decoded {w d v : List Nat} (hd : d.Nodup) (h : decode w d = some v) :
    lastOccurrences v = (lastOccurrences w).map (fun i => d.getD i 0) := by
  obtain ⟨hw, rfl⟩ := (decode_spec w d v).mp h
  exact last_map _ _ fun i hi j hj => (List.getD_inj (hw i hi) (hw j hj) hd).mp

/-- Reading each normalized label through its dictionary recovers the input column. -/
theorem normalizeColumn_read (v : List Nat) :
    (normalizeColumn v).word.map (fun i => (normalizeColumn v).dict.getD i 0) = v :=
  ((decode_spec _ _ _).mp (column_domain_read v)).2

/-- The normalized word is obtained by indexing each literal in the normalized dictionary. -/
theorem normalizeColumn_word (v : List Nat) :
    (normalizeColumn v).word = v.map (normalizeColumn v).dict.idxOf := by
  obtain ⟨bounds, values⟩ := (decode_spec _ _ _).mp (column_domain_read v)
  have indexed := congrArg (List.map (normalizeColumn v).dict.idxOf) values
  rwa [recover_indices (normalizeColumn v).dict _ (dict_nodup _ _) bounds] at indexed

theorem normalize_structural (v : List Nat) : (normalizeColumn v).Structural := by
  let c := normalizeColumn v
  have hd : c.dict.Nodup := dict_nodup _ _
  have hdec : decode c.word c.dict = some v := column_domain_read v
  have bounds := ((decode_spec _ _ _).mp hdec).1
  have h : (lastOccurrences c.word).map (fun i => c.dict.getD i 0) =
      (List.range c.dict.length).map (fun i => c.dict.getD i 0) := by
    rw [← last_decoded hd hdec, map_range_get, ← normalizeColumn_dict]
  apply (structural_iff_range c).mpr
  refine ⟨hd, ?_⟩
  have he := congrArg (List.map c.dict.idxOf) h
  rwa [recover_indices _ _ hd (fun i hi => bounds i ((mem_lastOccurrences _).mp hi)),
    recover_indices _ _ hd (fun _ => List.mem_range.mp)] at he

/-- Exact image of column normalization. The structural side only inspects labels,
their final occurrences, and dictionary distinctness. -/
theorem structural_iff_decode_normalize (c : LLR) :
    c.Structural ↔ ∃ v, decode c.word c.dict = some v ∧ normalizeColumn v = c := by
  constructor
  · intro hc
    obtain ⟨hd, order⟩ := (structural_iff_range c).mp hc
    let v := c.word.map (fun i => c.dict.getD i 0)
    have dec : decode c.word c.dict = some v := (decode_spec _ _ _).mpr ⟨hc.1, rfl⟩
    have deq : (normalizeColumn v).dict = c.dict := by
      rw [normalizeColumn_dict, last_decoded hd dec, order, map_range_get]
    have norm := column_domain_read v
    rw [deq] at norm
    obtain ⟨bounded, same⟩ := (decode_spec _ _ _).mp norm
    have weq := congrArg (List.map c.dict.idxOf) same
    change _ = (c.word.map (fun i => c.dict.getD i 0)).map c.dict.idxOf at weq
    rw [recover_indices _ _ hd bounded, recover_indices _ _ hd hc.1] at weq
    refine ⟨v, dec, ?_⟩
    show LLR.mk (normalizeColumn v).word (normalizeColumn v).dict = LLR.mk c.word c.dict
    rw [weq, deq]
  · rintro ⟨v, _, rfl⟩
    exact normalize_structural v

/-- Acceptance reconstructs the entire ordered row list, including multiplicities.
The expected identity is supplied by the consumer. -/
theorem boundLLRCheck_reconstructs {Id : Type} [DecidableEq Id]
    {expected : Id} {rows : Rows} {b : BoundLLR Id} (h : boundLLRCheck expected rows b = true) :
    b.inputId = expected ∧
      (decode b.cert.word b.cert.dict).map (List.zip b.sources) = some rows := by
  obtain ⟨hid, hs, hc, he⟩ := (boundLLRCheck_exact _ _ _).mp h
  have dec := llr_decode_rows ((llrCheck_exact _ _).mpr ⟨hc, he⟩)
  refine ⟨hid, ?_⟩
  simp only [dec, hs, domain, Option.map_some, Option.some.injEq]
  exact (List.zip_of_prod rfl rfl).symm

/-- Intrinsic check on a free-standing certificate. It takes no report or source identity. -/
def structuralCheck (c : LLR) : Bool :=
  decide (c.dict.Nodup ∧ lastOccurrences c.word = List.range c.dict.length)

theorem structuralCheck_exact (c : LLR) : structuralCheck c = true ↔ c.Structural := by
  simp [structuralCheck, structural_iff_range]

/-- One unchanged bound certificate can be accepted only for the same expected
identity and exactly the same ordered rows. -/
theorem boundLLRCheck_unique_input {Id : Type} [DecidableEq Id] {b : BoundLLR Id}
    {i j : Id} {r s : Rows} (hr : boundLLRCheck i r b = true)
    (hs : boundLLRCheck j s b = true) : i = j ∧ r = s := by
  obtain ⟨ir, rr⟩ := boundLLRCheck_reconstructs hr
  obtain ⟨is, rs⟩ := boundLLRCheck_reconstructs hs
  exact ⟨ir.symm.trans is, Option.some.inj (rr.symm.trans rs)⟩

end Aleph.FiniteReport.IR
