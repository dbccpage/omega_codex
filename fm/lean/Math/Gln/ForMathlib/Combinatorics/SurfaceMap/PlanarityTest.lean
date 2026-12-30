import Gln.ForMathlib.Combinatorics.SurfaceMap.SpanningTreeWalk

open Finset Classical

namespace PlaneNet

variable {E V G : Type} [Group G]

abbrev TourMark := Option (ℕ × ℕ) × Option (ℕ × ℕ)

def TourMark.IsEntry (m : TourMark) : Prop := ∃ p p', m = (some p, some p') ∧ p'.1 ≤ p.1

def markOf (ν : Dart E → Option (ℕ × ℕ)) (d : Dart E) : TourMark := (ν d, ν d.flip)

variable (skip : Prop)

@[mk_iff] inductive IsStep : ℕ × ℕ → TourMark → ℕ × ℕ → Prop
  | opens {s g : ℕ} : IsStep (s, g) (some (s, g), none) (s + 1, s + 1)
  | closes {s t g : ℕ} : t < s → IsStep (s, t + 1) (none, some (t, g)) (s + 1, g)
  | along {s g t f : ℕ} : (skip → t ≤ s) → IsStep (s, g) (some (s, g), some (t, f)) (s + 1, g)
  | skips {s g t f : ℕ} : skip → s < t → IsStep (s, g) (some (s, g), some (t, f)) (t + 1, f)

@[simp] def IsRun : ℕ × ℕ → List TourMark → ℕ × ℕ → Prop
  | q, [], r => q = r
  | q, m :: l, r => ∃ p, IsStep skip q m p ∧ IsRun p l r

def TourMark.Encloses (m : TourMark) (l : List TourMark) : Prop :=
  ∃ s g p, m = (some p, some (s, g)) ∧ IsRun True (s + 1, g) l p

variable {skip} {q r : ℕ × ℕ} {l l' : List TourMark} {ν ν' : Dart E → Option (ℕ × ℕ)}
  {w : List (Dart E)} {F F' : ℕ → ℕ} {i j : ℕ} {d : Dart E}

theorem isRun_append : IsRun skip q (l ++ l') r ↔ ∃ p, IsRun skip q l p ∧ IsRun skip p l' r := by
  induction l generalizing q <;> grind [IsRun]

theorem isRun_opens {n : ℕ} {p : Fin n → Option (ℕ × ℕ)} :
    IsRun skip (0, 0) (List.ofFn fun i => (p i, none)).reverse r ↔
      r = (n, n) ∧ ∀ i, p i = some (n - i.succ, n - i.succ) := by
  induction n generalizing r with
  | zero => simp [eq_comm]
  | succ n ih =>
    have last : IsRun skip (n, n) [(p 0, none)] r ↔ p 0 = some (n, n) ∧ r = (n + 1, n + 1) := by
      simp [isStep_iff, and_assoc, eq_comm (a := r)]
    simp [isRun_append, ih, last, Fin.forall_fin_succ, and_assoc, and_comm, and_left_comm, -IsRun,
      -Prod.exists]

theorem IsRun.le (h : IsRun skip q l r) : q.1 ≤ r.1 ∧ ∀ p o, (some p, o) ∈ l → q.1 ≤ p.1 := by
  induction l generalizing q <;> grind [IsRun, cases IsStep]

theorem TourMark.Encloses.isEntry {m : TourMark} : m.Encloses l → m.IsEntry :=
  fun ⟨_, _, _, eq, run⟩ => ⟨_, _, eq, Nat.le_of_succ_le run.le.1⟩

theorem IsTour.isRun_iff {rest : V → List (Dart E)} {ent K l} (h : IsTour rest ent K l w)
    (marked : ∀ d ∈ w, (markOf ν d.flip).IsEntry ↔ d.flip ∈ Set.range ent) :
    IsRun False q (w.map (markOf ν)) r ↔ IsRun True q (l.map (markOf ν)) r ∧
      ∀ v ∈ K, (markOf ν (ent v)).Encloses ((rest v).map (markOf ν)) := by
  induction h generalizing q with
  | nil => simp
  | @pass K d l w h _ ih =>
    have same (p) : IsStep False q (markOf ν d) p ↔ IsStep True q (markOf ν d) p := by
      grind [TourMark.IsEntry, markOf, Dart.flip_flip, cases IsStep, intro IsStep]
    simp [ih (by grind), same, ← and_assoc, -Prod.exists]
  | @enter K v l w h _ ih =>
    obtain ⟨⟨t, f⟩, ⟨s, g⟩, up, le⟩ : (markOf ν (ent v)).IsEntry := by
      simpa [Dart.flip_flip] using marked _ (.head _)
    have down : markOf ν (ent v).flip = (some (s, g), some (t, f)) := by
      grind [markOf, Dart.flip_flip]
    let inside := IsRun True (s + 1, g) ((rest v).map (markOf ν)) (t, f)
    let after := IsRun True (t + 1, f) (l.map (markOf ν)) r
    have encloses : (markOf ν (ent v)).Encloses ((rest v).map (markOf ν)) ↔ inside := by
      simp [TourMark.Encloses, up, inside, and_assoc]
    have round : IsRun True (s + 1, g) ((rest v ++ ent v :: l).map (markOf ν)) r ↔
        inside ∧ after := by
      simp [isRun_append, up, isStep_iff, inside, after, le, le.not_gt, and_assoc, -Prod.exists]
    have skips (run : inside) : IsRun True q (((ent v).flip :: l).map (markOf ν)) r ↔
        q = (s, g) ∧ after := by
      have forwards : s < t := run.le.1
      simp [down, isStep_iff, after, forwards, forwards.not_ge, and_assoc, -Prod.exists]
    calc _ ↔ q = (s, g) ∧ IsRun False (s + 1, g) (w.map (markOf ν)) r := by
          simp [down, isStep_iff, and_assoc, -Prod.exists]
      _ ↔ _ := by
          rw [ih (by grind), round, forall_mem_cons, encloses]
          tauto

variable (ν w F) in
structure HasFaces : Prop where
  zero : F 0 = 0
  step : ∀ i d, w[i]? = some d → IsStep False (i, F i) (markOf ν d) (i + 1, F (i + 1))

theorem isRun_iff_hasFaces : IsRun False (0, 0) (w.map (markOf ν)) r ↔
    ∃ F, HasFaces ν w F ∧ r = (w.length, F w.length) := by
  induction w using List.reverseRecOn generalizing r with
  | nil => exact ⟨fun h => ⟨0, ⟨rfl, by simp⟩, h.symm⟩, fun ⟨F, h, eq⟩ => by simp [eq, h.zero]⟩
  | append_singleton w d ih =>
    simp only [List.map_append, isRun_append, ih, List.map_singleton, IsRun, exists_eq_right]
    constructor
    · rintro ⟨_, ⟨F, ⟨zero, step⟩, rfl⟩, last⟩
      obtain ⟨g, rfl⟩ : ∃ g, r = (w.length + 1, g) := by grind [cases IsStep]
      exact ⟨Function.update F (w.length + 1) g, ⟨by simpa, by grind⟩, by simp⟩
    · rintro ⟨F, ⟨zero, step⟩, rfl⟩
      have earlier : HasFaces ν w F := ⟨zero, fun i a ha => step i a (by grind)⟩
      exact ⟨_, ⟨F, earlier, rfl⟩, by simpa using step w.length d (by simp)⟩

namespace HasFaces
variable (h : HasFaces ν w F)
include h

theorem eq_of_some (hd : w[i]? = some d) {p} (claim : ν d = some p) : p = (i, F i) := by
  grind [h.step i d hd, markOf, cases IsStep]

theorem eq_none_iff (hd : w[i]? = some d) (hj : w[j]? = some d.flip) :
    ν d = none ↔ j < i ∧ ¬(markOf ν d).IsEntry ∧ ¬(markOf ν d.flip).IsEntry := by
  grind [h.step i d hd, h.step j _ hj, markOf, d.flip_flip, TourMark.IsEntry, cases IsStep]

theorem succ_eq (hd : w[i]? = some d) (hj : w[j]? = some d.flip) :
    F (i + 1) = if ν d = none then F j else if ν d.flip = none then i + 1 else F i := by
  grind [h.step i d hd, h.eq_of_some hj, markOf, cases IsStep]

theorem nodup_of_excess_eq_zero (pairs : excess Dart.flip (.ofList w) = 0) : w.Nodup := by
  have once (a) (claim : ν a ≠ none) : (Multiset.ofList w).count a < 2 := by
    obtain ⟨p, claim⟩ := Option.ne_none_iff_exists'.1 claim
    rw [Multiset.coe_count, ← not_le, ← List.duplicate_iff_two_le_count,
      List.duplicate_iff_exists_distinct_get]
    rintro ⟨i, j, lt, hi, hj⟩
    grind [h.eq_of_some (i := i) (d := a), h.eq_of_some (i := j) (d := a)]
  refine Multiset.coe_nodup.1 (Multiset.nodup_iff_count_eq_one.2 fun d mem => ?_)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
  have state : ν d ≠ none ∨ ν d.flip ≠ none := by grind [h.step i d hi, markOf, cases IsStep]
  have few : (Multiset.ofList w).count d < 2 :=
    state.elim (once d) fun claim => excess_flip_eq_zero.1 (congrFun pairs d) ▸ once _ claim
  have := Multiset.count_pos.2 mem
  lia

theorem wordValue_take {θ : E → G} (pair : ∀ d ∈ w, ν d = none → d.flip ∈ w) (le : i ≤ w.length)
    (kill : ∀ d, d ∈ w ∨ d.flip ∈ w → (markOf ν d).IsEntry → θ d.1 = 1) :
    wordValue θ (w.take i) = wordValue θ (w.take (F i)) := by
  induction i using Nat.strong_induction_on with | _ i ih
  obtain _ | i := i
  · simp [h.zero]
  obtain ⟨d, hd⟩ : ∃ d, w[i]? = some d := ⟨w[i], by simp⟩
  have mem := List.mem_of_getElem? hd
  have value := ih i (by lia) (by lia)
  obtain opens | ⟨tree, same⟩ | ⟨t, lt, closes, opened, before⟩ :
      F (i + 1) = i + 1 ∨ θ d.1 = 1 ∧ F (i + 1) = F i ∨
        ∃ t < i, ν d = none ∧ ν d.flip = some (t, F (i + 1)) ∧ F i = t + 1 := by
    have partner : (markOf ν d.flip).IsEntry → θ d.1 = 1 := kill d.flip (by simp [d.flip_flip, mem])
    grind [h.step i d hd, cases IsStep, markOf, d.flip_flip, TourMark.IsEntry]
  · rw [opens]
  · simp [List.take_add_one, hd, same, tree, ← value]
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (pair d mem closes)
  obtain ⟨rfl, after⟩ := Prod.mk.inj (h.eq_of_some hj opened)
  calc wordValue θ (w.take (i + 1)) = wordValue θ (w.take (t + 1)) * wordValue θ [d] := by
        rw [← before, ← value, List.take_add_one, hd, wordValue_append, Option.toList_some]
    _ = wordValue θ (w.take t) := by cases hb : d.2 <;> simp [List.take_add_one, hj, Dart.flip, hb]
    _ = _ := after ▸ ih t (by lia) (by lia)

theorem unique (h' : HasFaces ν' w F') (paired : ∀ d ∈ w, d.flip ∈ w)
    (entries : ∀ d ∈ w, (markOf ν d).IsEntry ↔ (markOf ν' d).IsEntry) : ∀ d ∈ w, ν d = ν' d := by
  have closers (d) (mem : d ∈ w) : ν d = none ↔ ν' d = none := by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (paired d mem)
    rw [h.eq_none_iff hi hj, h'.eq_none_iff hi hj, entries d mem, entries _ (paired d mem)]
  have faces (i) (le : i ≤ w.length) : F i = F' i := by
    induction i using Nat.strong_induction_on with | _ i ih
    obtain _ | i := i
    · rw [h.zero, h'.zero]
    obtain ⟨d, hd⟩ : ∃ d, w[i]? = some d := ⟨w[i], by simp⟩
    have mem := List.mem_of_getElem? hd
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (paired d mem)
    have earlier (closes : ν d = none) : j < i := ((h.eq_none_iff hd hj).1 closes).1
    rw [h.succ_eq hd hj, h'.succ_eq hd hj]
    grind only [closers d mem, closers _ (paired d mem), ih i, ih j]
  intro d mem
  obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
  rcases claim : ν d with _ | p <;> rcases claim' : ν' d with _ | p' <;>
    grind [closers d mem, h.eq_of_some hi, h'.eq_of_some hi, faces i]

end HasFaces

theorem wordValue_take_ne_of_opens {g : G} (ne : g ≠ 1) (mem : d ∈ w)
    (opens : w.idxOf d < w.idxOf d.flip) (le : j ≤ w.idxOf d) :
    wordValue (Pi.mulSingle d.1 g) (w.take j) ≠
      wordValue (Pi.mulSingle d.1 g) (w.take (w.idxOf d + 1)) := by
  have before (j) (le : j ≤ w.idxOf d) : wordValue (Pi.mulSingle d.1 g) (w.take j) = 1 :=
    wordValue_eq_one fun a ha =>
      Pi.mulSingle_eq_of_ne (by grind [List.mem_take_iff_idxOf_lt, Dart.eq_or_eq_flip]) _
  cases hb : d.2 <;> simp [List.take_add_one, List.getElem?_idxOf mem, before, le, hb, ne, ne.symm]

theorem wordValue_take_eq_of_closes {ψ : E → G} (centre : Subgroup.center G = ⊥) (nodup : w.Nodup)
    (mem : d ∈ w) (closes : w.idxOf d.flip < w.idxOf d)
    (one : ∀ g, wordValue (Function.update ψ d.1 g) w = 1) :
    wordValue ψ (w.take (w.idxOf d)) = wordValue ψ (w.take (w.idxOf d.flip + 1)) ∧
      wordValue ψ (w.take (w.idxOf d + 1)) = wordValue ψ (w.take (w.idxOf d.flip)) := by
  obtain ⟨X, C, rfl⟩ := List.append_of_mem mem
  obtain ⟨A, B, rfl⟩ : ∃ A B, X = A ++ d.flip :: B := List.append_of_mem (by grind)
  have unchanged (g) : ∀ Z ∈ [A, B, C], wordValue (Function.update ψ d.1 g) Z = wordValue ψ Z :=
    fun Z hZ => wordValue_update (by grind) (by grind)
  have conj (g) : wordValue ψ A * (g * wordValue ψ B * g⁻¹) * wordValue ψ C = 1 := by
    have := one (bif d.2 then g⁻¹ else g)
    cases hb : d.2 <;> simpa [unchanged, Dart.flip, hb, mul_assoc] using this
  have trivial : wordValue ψ B = 1 := centre.le <| Subgroup.mem_center_iff.2 fun g => by
    simpa [mul_inv_eq_iff_eq_mul] using (conj g).trans (conj 1).symm
  have late : (A ++ d.flip :: B ++ d :: C).idxOf d = (A ++ d.flip :: B).length := by grind
  have early : (A ++ d.flip :: B ++ d :: C).idxOf d.flip = A.length := by grind
  rw [late, early, List.take_length_add_append, List.take_left]
  cases hb : d.2 <;> simp [trivial, List.take_length_add_append, Dart.flip, hb]

theorem exists_hasFaces (nodup : w.Nodup) (paired : ∀ d ∈ w, d.flip ∈ w) {Entry : Set (Dart E)}
    (later : ∀ d ∈ Entry, [d.flip, d].Sublist w)
    (one : ∀ ψ : E → FreeGroup Bool, (∀ d ∈ Entry, ψ d.1 = 1) → wordValue ψ w = 1) {n}
    (short : w.length < n) :
    ∃ ν F, HasFaces ν w F ∧ F w.length = 0 ∧ (∀ d, (markOf ν d).IsEntry ↔ d ∈ Entry) ∧
      ∀ d, ν d ∈ insertNone (range n ×ˢ range n) := by
  let t (d) := w.idxOf d
  let value (i) (ψ : {ψ : E → FreeGroup Bool // ∀ d ∈ Entry, ψ d.1 = 1}) := wordValue ψ.1 (w.take i)
  let F (i) := Nat.find (p := (value · = value i)) ⟨i, rfl⟩
  have le (i) : F i ≤ i := Nat.find_le rfl
  have same {i j} (eq : ∀ ψ, value i ψ = value j ψ) : F i = F j := by simp only [F, funext eq]
  have last : F w.length = 0 := (Nat.find_eq_zero _).2 (funext fun ψ => by simp [value, one _ ψ.2])
  let Chord (a : E) := ∀ d ∈ Entry, d.1 ≠ a
  have stays (d) (mem : d ∈ w) (tree : ¬Chord d.1) : F (t d + 1) = F (t d) := same fun ψ => by
    have trivial : ψ.1 d.1 = 1 := by grind only [ψ.2]
    simp [value, t, List.take_add_one, List.getElem?_idxOf mem, trivial]
  have opened (d) (mem : d ∈ w) (chord : Chord d.1) (opens : t d < t d.flip) :
      F (t d + 1) = t d + 1 := by
    refine (Nat.find_eq_iff _).2 ⟨rfl, fun j lt eq => ?_⟩
    apply wordValue_take_ne_of_opens (FreeGroup.of_ne_one true) mem opens (Nat.le_of_lt_succ lt)
    exact congrFun eq ⟨_, fun a ha => Pi.mulSingle_eq_of_ne (chord a ha) _⟩
  have closed (d) (mem : d ∈ w) (chord : Chord d.1) (closes : t d.flip < t d) :
      F (t d) = F (t d.flip + 1) ∧ F (t d + 1) = F (t d.flip) := by
    have values (ψ : {ψ // ∀ d ∈ Entry, ψ d.1 = (1 : FreeGroup Bool)}) :=
      wordValue_take_eq_of_closes (ψ := ψ.1) FreeGroup.center_eq_bot_of_nontrivial nodup mem closes
        fun g => one _ (by grind only [ψ.2, Function.update_of_ne])
    exact ⟨same (values · |>.1), same (values · |>.2)⟩
  let ν (d) := if Chord d.1 ∧ t d.flip ≤ t d then none else some (t d, F (t d))
  have partner (a : Dart E) : a.flip.1 = a.1 ∧ a.flip.flip = a := ⟨rfl, a.flip_flip⟩
  have entries (d) : (markOf ν d).IsEntry ↔ d ∈ Entry := by
    have sorted : w.Pairwise (t · < t ·) :=
      List.pairwise_iff_getElem.2 (by simp [t, nodup.idxOf_getElem])
    have order (d) (hd : d ∈ Entry) : t d.flip < t d := by simpa using sorted.sublist (later d hd)
    have tree : Chord d.1 ↔ d ∉ Entry ∧ d.flip ∉ Entry := by
      grind only [Dart.eq_or_eq_flip (d := d)]
    grind only [markOf, TourMark.IsEntry, partner d, order d, order d.flip]
  have small (d) : ν d ∈ insertNone (range n ×ˢ range n) := by
    have low : F (t d) ≤ t d ∧ t d ≤ w.length := ⟨le _, List.idxOf_le_length⟩
    grind only [some_mem_insertNone, none_mem_insertNone, mem_product, mem_range]
  refine ⟨ν, F, ⟨Nat.le_zero.1 (le 0), fun i d hi => ?_⟩, last, entries, small⟩
  have mem := List.mem_of_getElem? hi
  obtain rfl : t d = i := by grind
  obtain tree | ⟨chord, opens | closes⟩ :
      ¬Chord d.1 ∨ Chord d.1 ∧ (t d < t d.flip ∨ t d.flip < t d) := by
    grind [List.idxOf_inj mem, Dart.flip]
  · simpa [markOf, ν, partner, tree, stays d mem tree] using .along False.elim
  · simpa [markOf, ν, partner, eq_true chord, opens.le, opens.not_ge, opened d mem chord opens]
      using .opens
  · simpa [markOf, ν, partner, eq_true chord, closes.le, closes.not_ge, closed d mem chord closes,
      opened _ (paired d mem) chord (by simpa [partner])] using .closes closes

end PlaneNet
