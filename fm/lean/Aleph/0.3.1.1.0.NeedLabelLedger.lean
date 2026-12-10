/-!
# Aleph.«0.3.1.1.0.NeedLabelLedger» — ledger length against need classes

This file defines a class ledger for an oracle lesson. A duplicate-free ledger
of left-end need classes, kept inside a listing, is at most as long as the need
classes of that listing. A non-empty ledger leaves one listed class outside.

AuthorityEffect: None.

Terms: the results hold on types `H` and `A`, a need map `need : H → A`, a
listing `W`, and a ledger of witnessed pairs, with decidable equality on `A`.

DAG section: aleph:sec_10.

Restates `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` lines 9714-9831.
-/

namespace Aleph.NeedLabelLedger

variable {H A : Type}

/-- Need classes of a listing, in listing order. -/
def needClasses (need : H → A) (W : List H) : List A :=
  W.map need

/-- The ledger before any pair is retained. -/
def bare : List (H × H) := []
section Length

variable {α : Type} [DecidableEq α]

private theorem filter_miss_length (p : α → Bool) :
    ∀ {l : List α} {a : α}, a ∈ l → p a = false → (l.filter p).length + 1 ≤ l.length
  | [], _, hm, _ => nomatch hm
  | x :: xs, _, hm, hp => by
    cases hm with
    | head =>
      have ile := List.length_filter_le p xs
      simp only [List.filter_cons, hp, List.length_cons]; simp; omega
    | tail _ hm' =>
      have ih := filter_miss_length p hm' hp
      cases hpx : p x with
      | false => simp only [List.filter_cons, hpx]; simp; omega
      | true => simp only [List.filter_cons, hpx, List.length_cons]; simp; omega

theorem nodup_length_le_of_subset :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₁ ⊆ l₂ → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, l₂, hn, hs => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    have hsub : l ⊆ l₂.filter (fun b => b != a) := fun b hb =>
      List.mem_filter.mpr ⟨hs (List.mem_cons_of_mem a hb),
        bne_iff_ne.mpr (fun h => ha (h ▸ hb))⟩
    have ih := nodup_length_le_of_subset hl hsub
    have hlt := filter_miss_length (fun b => b != a) (hs (List.Mem.head l))
      (bne_self_eq_false a)
    simp only [List.length_cons]
    omega

end Length
section NeedClasses

variable [DecidableEq A]

/-- Distinct left-end classes, left ends on `W`, and one outside class if non-empty. -/
def ClassInv (need : H → A) (W : List H) (ledger : List (H × H)) : Prop :=
  (ledger.map (fun e => need e.1)).Nodup ∧
    (∀ e ∈ ledger, e.1 ∈ W) ∧
    (ledger = [] ∨ ∃ y ∈ W, ∀ e ∈ ledger, need y ≠ need e.1)

theorem classInv_bare (need : H → A) (W : List H) : ClassInv need W bare :=
  ⟨List.nodup_nil, (fun _ h => nomatch h), Or.inl rfl⟩

abbrev freshPair (need : H → A) (ledger : List (H × H)) (e : H × H) : Prop :=
  need e.1 ≠ need e.2 ∧
    need e.1 ∉ ledger.map (fun d => need d.1) ∧
    need e.2 ∉ ledger.map (fun d => need d.1)

def learnByNeed (need : H → A) (ledger : List (H × H)) (e : H × H) :
    List (H × H) :=
  if freshPair need ledger e then e :: ledger else ledger

theorem classInv_learn (need : H → A) (W : List H) {ledger : List (H × H)}
    (h : ClassInv need W ledger) (e : H × H) (h1 : e.1 ∈ W) (h2 : e.2 ∈ W) :
    ClassInv need W (learnByNeed need ledger e) := by
  obtain ⟨hn, hw, hy⟩ := h
  unfold learnByNeed
  split
  · rename_i hm
    refine ⟨?_, ?_, Or.inr ⟨e.2, h2, ?_⟩⟩
    · rw [List.map_cons, List.nodup_cons]; exact ⟨hm.2.1, hn⟩
    · intro d hd
      cases hd with
      | head => exact h1
      | tail _ hd => exact hw d hd
    · intro d hd heq
      cases hd with
      | head => exact hm.1 heq.symm
      | tail _ hd => exact hm.2.2 (List.mem_map.mpr ⟨d, hd, heq.symm⟩)
  · exact ⟨hn, hw, hy⟩

def liveByNeed (need : H → A) : List (H × H) → List (H × H) → List (H × H)
  | ledger, [] => ledger
  | ledger, e :: es => liveByNeed need (learnByNeed need ledger e) es

theorem live_classInv (need : H → A) (W : List H) (es : List (H × H))
    (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) : ∀ ledger, ClassInv need W ledger →
    ClassInv need W (liveByNeed need ledger es) := by
  induction es with
  | nil => intro _ h; exact h
  | cons e es ih =>
    intro ledger h
    have he := hes e (List.Mem.head es)
    exact ih (fun d hd => hes d (List.mem_cons_of_mem e hd)) _
      (classInv_learn need W h e he.1 he.2)

/-- A non-empty ledger is one shorter than a list `C` covering `need` on `W`. -/
theorem classInv_ledger_bound (need : H → A) (W : List H) {ledger : List (H × H)}
    (h : ClassInv need W ledger) (C : List A) (hC : ∀ x ∈ W, need x ∈ C) :
    ledger = [] ∨ ledger.length + 1 ≤ C.length := by
  obtain ⟨hn, hw, hy⟩ := h
  rcases hy with h0 | ⟨y, hyW, hy⟩
  · exact Or.inl h0
  · right
    have hnd : (need y :: ledger.map (fun e => need e.1)).Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, hn⟩
      obtain ⟨d, hd, heq⟩ := List.mem_map.mp hmem
      exact hy d hd heq.symm
    have hsub : (need y :: ledger.map (fun e => need e.1)) ⊆ C := by
      intro a ha
      cases ha with
      | head => exact hC y hyW
      | tail _ h' =>
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h'
        exact hC d.1 (hw d hd)
    simpa [List.length_cons, List.length_map] using nodup_length_le_of_subset hnd hsub

/-- From `bare`, the ledger is empty or its length plus one fits in `needClasses`. -/
theorem byNeed_ledger_le_classes (need : H → A) (W : List H) (es : List (H × H))
    (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    liveByNeed need bare es = [] ∨
      (liveByNeed need bare es).length + 1 ≤ (needClasses need W).length :=
  classInv_ledger_bound need W
    (live_classInv need W es hes bare (classInv_bare need W)) (needClasses need W)
    (fun x hx => List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- Count each required answer once, even if the input listing repeats it. -/
def distinctNeedClasses (need : H → A) (W : List H) : List A :=
  (needClasses need W).eraseDups

theorem byNeed_ledger_le_distinct_classes (need : H → A) (W : List H) (es : List (H × H))
    (hes : ∀ e ∈ es, e.1 ∈ W ∧ e.2 ∈ W) :
    liveByNeed need bare es = [] ∨
      (liveByNeed need bare es).length + 1 ≤ (distinctNeedClasses need W).length :=
  classInv_ledger_bound need W
    (live_classInv need W es hes bare (classInv_bare need W)) (distinctNeedClasses need W)
    (fun x hx => List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))

example : (needClasses (fun x : Nat => x % 2) [0, 1, 2, 1]).length = 4 ∧
    (distinctNeedClasses (fun x : Nat => x % 2) [0, 1, 2, 1]).length = 2 := by decide

#print axioms byNeed_ledger_le_distinct_classes

end NeedClasses

end Aleph.NeedLabelLedger
