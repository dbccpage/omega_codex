import Aleph.«0.8.1.0.2.LastLiteralReport»

/-!
# Last-literal certificate laws

`decode` reads `dict[word[i]]` and returns `none` when an index is missing.
No default literal is substituted.

Acceptance is exactly consistency of the rows together with equality to the
last-literal certificate. An accepted certificate reconstructs the stored
literals, uses every dictionary slot at least once, and is the only accepted certificate
for those rows.

`normalizedRows` can make a conflicting table consistent. Acceptance of that
new table is not acceptance of the original rows.

Equal certificates on two different source lists do not identify the
source-indexed report. Restriction and append renormalize the selected or
extended value column, so earlier class numbers may change.
-/

namespace Aleph.FiniteReport.IR

open Reasoning.ObserverResolution

set_option autoImplicit false

def decode : List Nat → List Nat → Option (List Nat)
  | [], _ => some []
  | i :: word, dict =>
    match dict[i]? with
    | none => none
    | some v => (decode word dict).map (fun tail => v :: tail)

theorem decode_eq_of_gets (word dict vals : List Nat)
    (hlen : word.length = vals.length)
    (hget : ∀ i, (hi : i < word.length) → dict[word[i]]? = some vals[i]) :
    decode word dict = some vals := by
  induction word generalizing vals with
  | nil =>
    cases vals with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons i word ih =>
    cases vals with
    | nil => cases hlen
    | cons v vals =>
      have h0 : dict[i]? = some v := hget 0 (Nat.zero_lt_succ _)
      have hlen' : word.length = vals.length := Nat.succ.inj hlen
      have htail : decode word dict = some vals :=
        ih vals hlen' fun j hj => hget (j + 1) (Nat.succ_lt_succ hj)
      simp only [decode, h0, htail, Option.map_some]

theorem labels_length (D : List Nat) (p : Presentation) :
    (canonicalLabels D p).length = D.length := by
  rw [canonicalLabels, List.length_map]

theorem word_get? (D : List Nat) (p : Presentation) (i : Nat) :
    (canonicalLabels D p)[i]? = (D[i]?).map (fiberIdx D p) := by
  rw [canonicalLabels, List.getElem?_map]

theorem word_at {D : List Nat} {p : Presentation} {i : Nat}
    (hi : i < (canonicalLabels D p).length) :
    (canonicalLabels D p)[i] =
      fiberIdx D p (D[i]'(labels_length D p ▸ hi)) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi, word_get? D p i,
    List.getElem?_eq_getElem (labels_length D p ▸ hi)]
  rfl

theorem decode_llrOfPresentation (D : List Nat) (p : Presentation) :
    decode (llrOfPresentation D p).word (llrOfPresentation D p).dict =
      some (D.map p) := by
  rw [show (llrOfPresentation D p).word = canonicalLabels D p from rfl,
    show (llrOfPresentation D p).dict = dictOfClasses D p from rfl]
  refine decode_eq_of_gets _ _ (D.map p)
    (by rw [labels_length, List.length_map]) ?_
  intro i hi
  have hiD : i < D.length := labels_length D p ▸ hi
  rw [word_at hi, List.getElem_map]
  exact dict_read (List.getElem_mem hiD)

theorem domain_length (rows : Rows) : (domain rows).length = rows.length := by
  unfold domain
  exact List.length_map _

theorem domain_map_read {rows : Rows} (h : consistent rows = true) :
    (domain rows).map (read rows) = rows.map Prod.snd := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < rows.length
  · have hread := read_row h (List.getElem_mem hi)
    simp only [domain, List.getElem?_map, List.getElem?_eq_getElem hi]
    rw [Option.map_some, Option.map_some, Option.map_some, hread]
  · rw [domain, List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.map_none, Option.map_none,
      List.getElem?_eq_none (l := rows.map Prod.snd)
        (by rw [List.length_map]; exact Nat.le_of_not_lt hi)]

theorem llrCheck_iff_canonical (rows : Rows) (cert : LLR) :
    llrCheck rows cert = true ↔
      consistent rows = true ∧ cert = llrOfRows rows :=
  llrCheck_exact rows cert

/-- An accepted certificate rebuilds the stored value column. A missing
dictionary entry would have made `decode` return `none`. -/
theorem llr_decode_rows {rows : Rows} {cert : LLR}
    (h : llrCheck rows cert = true) :
    decode cert.word cert.dict = some (rows.map Prod.snd) := by
  obtain ⟨hc, rfl⟩ := (llrCheck_exact rows cert).mp h
  have hdec := decode_llrOfPresentation (domain rows) (read rows)
  simpa [llrOfRows, domain_map_read hc] using hdec

theorem accepted_word_length {rows : Rows} {cert : LLR}
    (h : llrCheck rows cert = true) :
    cert.word.length = rows.length := by
  obtain ⟨_, rfl⟩ := (llrCheck_exact rows cert).mp h
  simp [llrOfRows, llrOfPresentation, canonicalLabels, domain]

theorem accepted_label_bounded {rows : Rows} {cert : LLR}
    (h : llrCheck rows cert = true) {i : Nat} (hi : i < cert.word.length) :
    cert.word[i] < cert.dict.length := by
  obtain ⟨_, he⟩ := (llrCheck_exact rows cert).mp h
  have hiW : i < (canonicalLabels (domain rows) (read rows)).length := by
    rw [he, llrOfRows, llrOfPresentation] at hi
    exact hi
  have hx : i < (domain rows).length := labels_length (domain rows) (read rows) ▸ hiW
  have hlt :=
    llr_bounded (domain rows) (read rows) (List.getElem_mem hx)
  have heq : cert.word[i] =
      fiberIdx (domain rows) (read rows) ((domain rows)[i]'hx) := by
    have hw : cert.word = canonicalLabels (domain rows) (read rows) := by
      rw [he, llrOfRows, llrOfPresentation]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi, hw, List.getElem?_eq_getElem hiW]
    exact congrArg some (word_at hiW)
  rw [heq, he, llrOfRows, llrOfPresentation]
  exact hlt

theorem dedup_nodup : ∀ l : List (List Nat), (dedupL l).Nodup
  | [] => List.nodup_nil
  | s :: t => by
    rw [dedupL_cons]
    cases hm : memB s t with
    | true =>
      simpa [hm] using dedup_nodup t
    | false =>
      have hnot : ¬ s ∈ dedupL t := by
        intro hin
        have hmem : s ∈ t := (mem_dedupL s t).mp hin
        have htrue : memB s t = true := (memB_iff s t).mpr hmem
        exact Bool.noConfusion (htrue.symm.trans hm)
      simpa [hm] using List.nodup_cons.mpr ⟨hnot, dedup_nodup t⟩

theorem posOf_getElem {l : List (List Nat)} (hl : l.Nodup) :
    ∀ c, (hc : c < l.length) → posOf l[c] l = c
  | 0, hc => by
    cases l with
    | nil => cases hc
    | cons a t =>
      simp [posOf_cons]
  | c + 1, hc => by
    cases l with
    | nil => cases hc
    | cons a t =>
      have hc' : c < t.length := Nat.lt_of_succ_lt_succ hc
      have hnodup := List.nodup_cons.mp hl
      have hne : t[c] ≠ a := by
        intro heq
        exact hnodup.1 (heq ▸ List.getElem_mem hc')
      have hget : (a :: t)[c + 1] = t[c] := rfl
      rw [posOf_cons, hget, if_neg hne]
      exact congrArg Nat.succ (posOf_getElem hnodup.2 c hc')

theorem class_singleton {D : List Nat} {p : Presentation} {s : List Nat}
    (hs : s ∈ classList D p) : ∃ n, s = [n] := by
  have hmem : s ∈ D.map (sigList [p]) := (mem_dedupL s _).mp (by simpa [classList] using hs)
  obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
  exact ⟨p x, hx.symm.trans (sigList_single p x).symm⟩

theorem payload_singleton (n : Nat) : payload [n] = n := rfl

theorem map_payload_nodup {l : List (List Nat)} (hl : l.Nodup)
    (hsing : ∀ s ∈ l, ∃ n, s = [n]) : (l.map payload).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    obtain ⟨n, hn⟩ := hsing a List.mem_cons_self
    have ht := ih (List.nodup_cons.mp hl).2 fun s hs => hsing s (List.mem_cons_of_mem _ hs)
    refine List.nodup_cons.mpr ⟨?_, ht⟩
    intro hmem
    obtain ⟨s, hs, hpay⟩ := List.mem_map.mp hmem
    obtain ⟨m, hm⟩ := hsing s (List.mem_cons_of_mem _ hs)
    have heq : n = m :=
      (by simpa [hn, hm, payload] using hpay : m = n).symm
    have : a = s := by rw [hn, hm, heq]
    exact (List.nodup_cons.mp hl).1 (this ▸ hs)

theorem dict_nodup (D : List Nat) (p : Presentation) :
    (dictOfClasses D p).Nodup := by
  rw [dictOfClasses]
  exact map_payload_nodup (by simpa [classList] using dedup_nodup (D.map (sigList [p])))
    fun s hs => class_singleton (by simpa [classList] using hs)

theorem class_index_in_word (D : List Nat) (p : Presentation) {c : Nat}
    (hc : c < (dictOfClasses D p).length) : c ∈ canonicalLabels D p := by
  have hlen : c < (classList D p).length := by
    simpa [dictOfClasses] using hc
  have hpos := posOf_getElem (by simpa [classList] using dedup_nodup _) c hlen
  have hs : (classList D p)[c] ∈ D.map (sigList [p]) :=
    (mem_dedupL _ _).mp (List.getElem_mem hlen)
  obtain ⟨x, hx, hxsig⟩ := List.mem_map.mp hs
  have hfib : fiberIdx D p x = c := by
    simpa [fiberIdx, hxsig] using hpos
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  refine List.mem_iff_getElem.mpr ⟨i, by simpa [canonicalLabels] using hi, ?_⟩
  simp [canonicalLabels, List.getElem_map, hxi, hfib]

theorem accepted_dict_distinct {rows : Rows} {cert : LLR}
    (h : llrCheck rows cert = true) : cert.dict.Nodup := by
  obtain ⟨_, rfl⟩ := (llrCheck_exact rows cert).mp h
  simpa [llrOfRows, llrOfPresentation] using dict_nodup (domain rows) (read rows)

theorem accepted_slots_used {rows : Rows} {cert : LLR}
    (h : llrCheck rows cert = true) {c : Nat} (hc : c < cert.dict.length) :
    c ∈ cert.word := by
  obtain ⟨_, rfl⟩ := (llrCheck_exact rows cert).mp h
  simpa [llrOfRows, llrOfPresentation] using
    class_index_in_word (domain rows) (read rows)
      (by simpa [llrOfRows, llrOfPresentation] using hc)

theorem accepted_unique {rows : Rows} {c₁ c₂ : LLR}
    (h₁ : llrCheck rows c₁ = true) (h₂ : llrCheck rows c₂ = true) : c₁ = c₂ := by
  obtain ⟨_, rfl⟩ := (llrCheck_exact rows c₁).mp h₁
  obtain ⟨_, rfl⟩ := (llrCheck_exact rows c₂).mp h₂
  rfl

def rows797 : Rows := [(0, 7), (1, 9), (2, 7)]

theorem reject_other_numbering :
    llrCheck rows797 ⟨[0, 1, 0], [7, 9]⟩ = false := by decide

theorem reject_swapped_literals :
    llrCheck rows797 ⟨[1, 0, 1], [7, 9]⟩ = false := by decide

theorem reject_padding :
    llrCheck rows797 ⟨[1, 0, 1], [9, 7, 42]⟩ = false := by decide

theorem reject_gap_class :
    llrCheck rows797 ⟨[2, 0, 2], [9, 42, 7]⟩ = false := by decide

theorem reject_out_of_range :
    llrCheck rows797 ⟨[2, 0, 2], [9, 7]⟩ = false := by decide

theorem reject_truncated_word :
    llrCheck rows797 ⟨[1, 0], [9, 7]⟩ = false := by decide

theorem reject_extra_occurrence :
    llrCheck rows797 ⟨[1, 0, 1, 0], [9, 7]⟩ = false := by decide

theorem empty_certificate (c : LLR) :
    llrCheck [] c = true ↔ c = ⟨[], []⟩ := by
  have hform : llrOfRows ([] : Rows) = ⟨[], []⟩ := by decide
  have hc : consistent ([] : Rows) = true := by decide
  constructor
  · intro h
    have he := (llrCheck_exact [] c).mp h
    simpa [hform] using he.2
  · intro h
    rw [h, llrCheck_exact]
    exact ⟨hc, hform.symm⟩

theorem missing_entry_does_not_default :
    decode [0] ([] : List Nat) = none ∧
      llrCheck [(0, 0)] ⟨[0], []⟩ = false := by
  exact ⟨rfl, by decide⟩

theorem consistent_duplicate_accepted :
    llrCheck [(0, 7), (0, 7)] ⟨[0, 0], [7]⟩ = true := by decide

/-- Normalization of a conflicting table builds a new consistent table.
Passing the checker on that table does not accept the original rows. -/
theorem normalization_does_not_validate_conflict (cert : LLR) :
    llrCheck [(0, 7), (0, 9)] cert = false ∧
      normalizedRows [(0, 7), (0, 9)] = [(0, 0), (0, 0)] ∧
      consistent (normalizedRows [(0, 7), (0, 9)]) = true ∧
      llrCheck [(0, 0), (0, 0)] (llrOfRows [(0, 0), (0, 0)]) = true ∧
      (llrCheck (normalizedRows [(0, 7), (0, 9)]) cert = true →
        llrCheck [(0, 7), (0, 9)] cert = false) := by
  refine ⟨(holdout_duplicate_rejected cert).2.1, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro _
    exact (holdout_duplicate_rejected cert).2.1

theorem same_column_different_sources :
    llrOfRows [(0, 7), (1, 9)] = ⟨[0, 1], [7, 9]⟩ ∧
      llrOfRows [(1, 7), (0, 9)] = ⟨[0, 1], [7, 9]⟩ ∧
      read [(0, 7), (1, 9)] 0 = 7 ∧
      read [(1, 7), (0, 9)] 0 = 9 := by
  decide

def agreeExceptTwo (extra : Nat) : Nat → Nat :=
  fun x => if x = 2 then extra else 1

theorem outside_enumeration_is_invisible :
    llrOfPresentation [0, 1] (agreeExceptTwo 0) =
        llrOfPresentation [0, 1] (agreeExceptTwo 5) ∧
      agreeExceptTwo 0 2 ≠ agreeExceptTwo 5 2 := by
  decide

def columnRows : List Nat → Rows
  | [] => []
  | v :: vs => (0, v) :: (columnRows vs).map (fun p => (p.fst.succ, p.snd))

theorem lookup_shift (rows : Rows) (k : Nat) :
    ((rows.map fun p => (p.fst.succ, p.snd)).lookup k.succ) = rows.lookup k := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    cases r with
    | mk a b =>
      rw [List.map_cons, List.lookup_cons, List.lookup_cons]
      cases hcmp : (k == a) with
      | true =>
        have hk : k = a := of_decide_eq_true hcmp
        rw [hk, nat_bbq_self a.succ]
      | false =>
        have hne : (k.succ == a.succ) = false :=
          decide_eq_false fun hs => of_decide_eq_false hcmp (Nat.succ.inj hs)
        rw [hne]
        exact ih

def normalizeColumn (vals : List Nat) : LLR :=
  llrOfRows (columnRows vals)

def selectOccs : List Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | vals, i :: ixs =>
    match vals[i]? with
    | none => none
    | some v => (selectOccs vals ixs).map (fun tail => v :: tail)

def restrictColumn (vals ixs : List Nat) : Option LLR :=
  (selectOccs vals ixs).map normalizeColumn

def restrictCert (cert : LLR) (ixs : List Nat) : Option LLR :=
  match decode cert.word cert.dict with
  | none => none
  | some vals => restrictColumn vals ixs

theorem column_lookup : ∀ (vals : List Nat) (i : Nat), i < vals.length →
    (columnRows vals).lookup i = vals[i]?
  | [], _, hi => by cases hi
  | v :: vs, 0, _ => by
    rw [columnRows, List.lookup_cons, nat_bbq_self 0]
    rfl
  | v :: vs, i + 1, hi => by
    have hi' : i < vs.length := Nat.lt_of_succ_lt_succ hi
    rw [columnRows, List.lookup_cons]
    have hne : (i + 1 == 0) = false := by
      show ((Nat.succ i) == 0) = false
      rfl
    rw [hne, lookup_shift (columnRows vs) i, column_lookup vs i hi',
      List.getElem?_cons_succ]

theorem column_mem_bound : ∀ {vals : List Nat} {r : Nat × Nat},
    r ∈ columnRows vals → r.fst < vals.length ∧ vals[r.fst]? = some r.snd
  | [], r, hr => by simp [columnRows] at hr
  | v :: vs, r, hr => by
    have hr' : r = (0, v) ∨ ∃ a b, (a, b) ∈ columnRows vs ∧ (a + 1, b) = r := by
      simpa [columnRows, List.mem_map] using hr
    cases hr' with
    | inl heq =>
      cases heq
      exact ⟨Nat.zero_lt_succ _, by simp⟩
    | inr hex =>
      obtain ⟨a, b, hp, heq⟩ := hex
      cases heq
      have ih := column_mem_bound hp
      exact ⟨Nat.succ_lt_succ ih.1, by simpa [List.getElem?_cons_succ] using ih.2⟩

theorem column_consistent (vals : List Nat) : consistent (columnRows vals) = true := by
  rw [consistent]
  apply List.all_eq_true.mpr
  intro r hr
  cases r with
  | mk x value =>
    have hb := column_mem_bound hr
    change (List.lookup x (columnRows vals) == some value) = true
    rw [column_lookup vals x hb.1, hb.2]
    exact nat_bbq_self value

theorem column_values (vals : List Nat) :
    (columnRows vals).map Prod.snd = vals := by
  induction vals with
  | nil => rfl
  | cons v vs ih =>
    simp [columnRows, ih, List.map_map, Function.comp_def]

theorem column_domain_read (vals : List Nat) :
    decode (normalizeColumn vals).word (normalizeColumn vals).dict = some vals := by
  have hdec := llr_decode_rows (rows := columnRows vals) (cert := normalizeColumn vals)
    (by
      rw [llrCheck_exact]
      exact ⟨column_consistent vals, rfl⟩)
  rw [column_values vals] at hdec
  exact hdec

theorem select_shift (v : Nat) (vs ixs : List Nat) :
    selectOccs (v :: vs) (ixs.map Nat.succ) = selectOccs vs ixs := by
  induction ixs with
  | nil => rfl
  | cons i ixs ih =>
    simp [selectOccs, List.map_cons, List.getElem?_cons_succ, ih]

theorem select_range : ∀ vals, selectOccs vals (List.range vals.length) = some vals
  | [] => rfl
  | v :: vs => by
    have hrange : List.range (v :: vs).length =
        0 :: (List.range vs.length).map Nat.succ := by
      simpa using List.range_succ_eq_map (n := vs.length)
    rw [hrange]
    simp [selectOccs, select_shift, select_range vs]

theorem restrict_agrees (vals ixs : List Nat) :
    restrictCert (normalizeColumn vals) ixs = restrictColumn vals ixs := by
  simp [restrictCert, restrictColumn, column_domain_read vals]

theorem restrict_identity (vals : List Nat) :
    restrictColumn vals (List.range vals.length) = some (normalizeColumn vals) := by
  simp [restrictColumn, select_range vals]

theorem restrict_then_restrict (vals ixs js : List Nat) :
    (restrictColumn vals ixs >>= fun cert => restrictCert cert js) =
      (selectOccs vals ixs >>= fun mid => restrictColumn mid js) := by
  cases h : selectOccs vals ixs with
  | none =>
    simp [restrictColumn, restrictCert, h]
  | some mid =>
    simp [restrictColumn, restrictCert, h, column_domain_read mid]

/-- Lookup in a selected column is lookup through its occurrence indices. -/
theorem selectOccs_getElem? {vals ixs mid : List Nat}
    (h : selectOccs vals ixs = some mid) (j : Nat) :
    mid[j]? = ixs[j]?.bind (fun i => vals[i]?) := by
  induction ixs generalizing mid j with
  | nil =>
    simp [selectOccs] at h
    subst mid
    rfl
  | cons i ixs ih =>
    cases hi : vals[i]? with
    | none => simp [selectOccs, hi] at h
    | some v =>
      cases ht : selectOccs vals ixs with
      | none => simp [selectOccs, hi, ht] at h
      | some tail =>
        simp [selectOccs, hi, ht] at h
        subst mid
        cases j with
        | zero => simpa using hi.symm
        | succ j => simpa using ih ht j

/-- After a successful first selection, the second selection can use the
flattened indices in the original column. Invalid second indices fail in both routes. -/
theorem selectOccs_flatten {vals ixs mid : List Nat}
    (h : selectOccs vals ixs = some mid) (js : List Nat) :
    selectOccs mid js = selectOccs ixs js >>= selectOccs vals := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have hj := selectOccs_getElem? h j
    cases hij : ixs[j]? with
    | none => simp [selectOccs, hij, hj]
    | some i =>
      cases hvi : vals[i]? with
      | none =>
        simp only [hij, Option.bind_some, hvi] at hj
        cases hs : selectOccs ixs js <;> simp [selectOccs, hij, hj, hvi, hs]
      | some v =>
        simp only [hij, Option.bind_some, hvi] at hj
        cases hs : selectOccs ixs js <;> simp [selectOccs, hij, hj, hvi, hs, ih]

/-- Compose restrictions by selecting the second indices from the first list
before renormalizing the original column once. Both stages retain failure
on out-of-bounds indices, even when the second index list is empty. -/
theorem restrict_flatten (vals ixs js : List Nat) :
    (restrictColumn vals ixs >>= fun cert => restrictCert cert js) =
      (selectOccs vals ixs >>= fun _ =>
        selectOccs ixs js >>= restrictColumn vals) := by
  rw [restrict_then_restrict]
  cases h : selectOccs vals ixs with
  | none => rfl
  | some mid =>
    change restrictColumn mid js = selectOccs ixs js >>= restrictColumn vals
    unfold restrictColumn
    rw [selectOccs_flatten h js]
    cases selectOccs ixs js <;> rfl

def incrementalNormalize (u v : List Nat) : LLR :=
  normalizeColumn (u ++ v)

theorem incremental_is_batch (u v : List Nat) :
    incrementalNormalize u v = normalizeColumn (u ++ v) := rfl

theorem restrict_797 :
    normalizeColumn [7, 9, 7] = ⟨[1, 0, 1], [9, 7]⟩ ∧
      restrictColumn [7, 9, 7] [0, 2] = some ⟨[0, 0], [7]⟩ ∧
      decode [1, 1] [9, 7] = some [7, 7] ∧
      ⟨[1, 1], [9, 7]⟩ ≠ normalizeColumn [7, 7] := by
  decide

theorem append_renumbers :
    normalizeColumn [7, 9] = ⟨[0, 1], [7, 9]⟩ ∧
      normalizeColumn [7, 9, 7] = ⟨[1, 0, 1], [9, 7]⟩ ∧
      ¬ List.isPrefixOf [0, 1] [1, 0, 1] := by
  decide

theorem reversal_renumbers :
    normalizeColumn [7, 9] = ⟨[0, 1], [7, 9]⟩ ∧
      normalizeColumn [9, 7] = ⟨[0, 1], [9, 7]⟩ ∧
      decode (normalizeColumn [9, 7]).word (normalizeColumn [9, 7]).dict = some [9, 7] := by
  decide

theorem injective_literal_example :
    normalizeColumn [7, 9, 7] = ⟨[1, 0, 1], [9, 7]⟩ ∧
      normalizeColumn [8, 10, 8] = ⟨[1, 0, 1], [10, 8]⟩ := by
  decide

theorem merge_renormalizes :
    normalizeColumn [0, 0, 0] = ⟨[0, 0, 0], [0]⟩ ∧
      decode [1, 0, 1] [0, 0] = some [0, 0, 0] ∧
      ⟨[1, 0, 1], [0, 0]⟩ ≠ normalizeColumn [0, 0, 0] := by
  decide

theorem row_order_changes_classes :
    llrOfRows [(0, 7), (1, 9), (2, 7)] = ⟨[1, 0, 1], [9, 7]⟩ ∧
      llrOfRows [(1, 9), (0, 7), (2, 7)] = ⟨[0, 1, 1], [9, 7]⟩ ∧
      decode [0, 1, 1] [9, 7] = some [9, 7, 7] := by
  decide

theorem map_singleton (f : Nat → Nat) (n : Nat) : List.map f [n] = [f n] := by
  rw [List.map_cons, List.map_nil]

theorem sigs_mapped (D : List Nat) (p : Presentation) (f : Nat → Nat) :
    D.map (sigList [fun x => f (p x)]) = (D.map (sigList [p])).map (List.map f) := by
  induction D with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, sigList_single, sigList_single, ih,
      map_singleton f (p x)]

theorem memB_map_inj (f : Nat → Nat) :
    ∀ (l : List (List Nat)) (n : Nat),
      (∀ m, [m] ∈ l → f n = f m → n = m) →
      (∀ s, s ∈ l → ∃ m, s = [m]) →
      memB [f n] (l.map (List.map f)) = memB [n] l
  | [], _, _, _ => rfl
  | a :: t, n, hf, hs => by
    obtain ⟨m, hm⟩ := hs a List.mem_cons_self
    rw [List.map_cons, memB_cons, memB_cons, hm, map_singleton f m]
    have htail :=
      memB_map_inj f t n
        (fun k hk heq => hf k (List.mem_cons_of_mem _ hk) heq)
        (fun s hs' => hs s (List.mem_cons_of_mem _ hs'))
    by_cases hnm : n = m
    · rw [hnm, if_pos rfl, if_pos rfl]
    · have hlist : ¬ [f n] = [f m] := by
        intro heq
        have hpay : f n = f m := by
          have := congrArg payload heq
          rw [payload_singleton, payload_singleton] at this
          exact this
        have hm_mem : [m] ∈ a :: t := by
          rw [← hm]
          exact List.mem_cons_self
        exact hnm (hf m hm_mem hpay)
      rw [if_neg hlist, if_neg (fun h => hnm (List.cons.inj h).1)]
      exact htail

theorem dedup_map_inj (f : Nat → Nat) :
    ∀ l : List (List Nat),
      (∀ s, s ∈ l → ∃ n, s = [n]) →
      (∀ n m, [n] ∈ l → [m] ∈ l → f n = f m → n = m) →
      dedupL (l.map (List.map f)) = (dedupL l).map (List.map f)
  | [], _, _ => rfl
  | a :: t, hs, hf => by
    obtain ⟨n, hn⟩ := hs a List.mem_cons_self
    have hsing : ∀ s, s ∈ t → ∃ k, s = [k] :=
      fun s hs' => hs s (List.mem_cons_of_mem _ hs')
    have hinj : ∀ n' m, [n'] ∈ t → [m] ∈ t → f n' = f m → n' = m :=
      fun n' m hn' hm heq =>
        hf n' m (List.mem_cons_of_mem _ hn') (List.mem_cons_of_mem _ hm) heq
    have hmem :=
      memB_map_inj f t n
        (fun m hm heq =>
          hf n m (by rw [hn]; exact List.mem_cons_self) (List.mem_cons_of_mem _ hm) heq)
        hsing
    rw [List.map_cons, dedupL_cons, dedupL_cons, hn, map_singleton f n, hmem]
    cases hm : memB [n] t with
    | true =>
      exact dedup_map_inj f t hsing hinj
    | false =>
      rw [dedup_map_inj f t hsing hinj, Bool.cond_false, Bool.cond_false,
        List.map_cons, map_singleton f n]

theorem map_payload_of_singletons (f : Nat → Nat) :
    ∀ l : List (List Nat), (∀ s, s ∈ l → ∃ n, s = [n]) →
      (l.map (List.map f)).map payload = (l.map payload).map f
  | [], _ => rfl
  | a :: t, hs => by
    obtain ⟨n, hn⟩ := hs a List.mem_cons_self
    have htail :=
      map_payload_of_singletons f t fun s hs' => hs s (List.mem_cons_of_mem _ hs')
    rw [List.map_cons, List.map_cons, List.map_cons, hn, htail, map_singleton f n,
      payload_singleton, payload_singleton, List.map_cons]

/-- Injectivity on values that actually occur keeps the class word and maps
each dictionary entry. Global injectivity is not required. -/
theorem observed_image_injective (D : List Nat) (p : Presentation) (f : Nat → Nat)
    (hf : ∀ x, x ∈ D → ∀ y, y ∈ D → f (p x) = f (p y) → p x = p y) :
    (llrOfPresentation D (fun x => f (p x))).word = (llrOfPresentation D p).word ∧
      (llrOfPresentation D (fun x => f (p x))).dict =
        (llrOfPresentation D p).dict.map f := by
  let q : Presentation := fun x => f (p x)
  have hker : SameKernelOn D p q := by
    intro x hx y hy
    constructor
    · intro h
      exact congrArg f h
    · intro h
      exact hf x hx y hy h
  have hword : canonicalLabels D p = canonicalLabels D q :=
    (canonicalLabels_eq_iff D p q).mpr hker
  refine ⟨?_, ?_⟩
  · rw [llrOfPresentation, llrOfPresentation]
    exact hword.symm
  · have hsig := sigs_mapped D p f
    have hsing : ∀ s, s ∈ D.map (sigList [p]) → ∃ n, s = [n] := by
      intro s hs
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hs
      exact ⟨p x, hx.symm.trans (sigList_single p x).symm⟩
    have hinj : ∀ n m, [n] ∈ D.map (sigList [p]) → [m] ∈ D.map (sigList [p]) →
        f n = f m → n = m := by
      intro n m hn hm heq
      obtain ⟨x, hx, hxsig⟩ := List.mem_map.mp hn
      obtain ⟨y, hy, hysig⟩ := List.mem_map.mp hm
      rw [sigList_single] at hxsig hysig
      have hn' : n = p x := by
        have := congrArg payload hxsig
        rw [payload_singleton, payload_singleton] at this
        exact this.symm
      have hm' : m = p y := by
        have := congrArg payload hysig
        rw [payload_singleton, payload_singleton] at this
        exact this.symm
      rw [hn', hm']
      exact hf x hx y hy (by rw [← hn', ← hm']; exact heq)
    have hdedup := dedup_map_inj f (D.map (sigList [p])) hsing hinj
    rw [llrOfPresentation, llrOfPresentation]
    show dictOfClasses D q = (dictOfClasses D p).map f
    rw [dictOfClasses, dictOfClasses, classList, classList, hsig, hdedup]
    have hsdedup : ∀ s, s ∈ dedupL (D.map (sigList [p])) → ∃ n, s = [n] := by
      intro s hs
      exact hsing s ((mem_dedupL s _).mp hs)
    exact map_payload_of_singletons f _ hsdedup

#print axioms observed_image_injective

#print axioms word_at
#print axioms decode_llrOfPresentation
#print axioms domain_map_read
#print axioms column_consistent
#print axioms llr_decode_rows
#print axioms accepted_dict_distinct
#print axioms accepted_slots_used
#print axioms normalization_does_not_validate_conflict
#print axioms restrict_agrees
#print axioms restrict_identity
#print axioms column_domain_read

end Aleph.FiniteReport.IR

