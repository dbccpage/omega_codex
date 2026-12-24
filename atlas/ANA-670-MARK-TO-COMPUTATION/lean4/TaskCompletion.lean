import FromU0ToComputation.CombinatorAndReversibleBasis

namespace TaskCompletion

open FromU0ToComputation.CombinatorAndReversibleBasis

-- The table lists precisely the allowed states. Repeated entries do not change capacity.
variable {E B A : Type} [DecidableEq B] [DecidableEq A]

private def distinct [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let tail := distinct xs
    if x ∈ tail then tail else x :: tail

private theorem mem_distinct [DecidableEq α] (y : α) (xs : List α) :
    y ∈ distinct xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    simp only [distinct, List.mem_cons]
    split <;> rename_i h
    · constructor
      · intro hy; exact Or.inr (ih.mp hy)
      · rintro (rfl | hy)
        · exact h
        · exact ih.mpr hy
    · simp [ih]

private theorem distinct_nodup [DecidableEq α] (xs : List α) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [distinct]
    split <;> rename_i h
    · exact ih
    · exact List.nodup_cons.mpr ⟨h, ih⟩

def answers (states : List E) (q : E → B) (a : E → A) (b : B) : List A :=
  distinct ((states.filter (fun e => decide (q e = b))).map a)

theorem mem_answers {states : List E} {q : E → B} {a : E → A} {b : B} {y : A} :
    y ∈ answers states q a b ↔ ∃ e ∈ states, q e = b ∧ a e = y := by
  simp [answers, mem_distinct, List.mem_map, List.mem_filter, and_assoc]

def capacity (states : List E) (q : E → B) (a : E → A) : Nat :=
  maxNatList (states.map fun e => (answers states q a (q e)).length)

-- Subtyping the encoder domain also covers an empty table and a zero-size alphabet.
def Decodable (states : List E) (q : E → B) (a : E → A) (s : Nat) : Prop :=
  ∃ encode : {e // e ∈ states} → Fin s, ∃ decode : B → Fin s → Option A,
    ∀ e, decode (q e.val) (encode e) = some (a e.val)

theorem capacity_iff {states : List E} {q : E → B} {a : E → A} {s : Nat} :
    Decodable states q a s ↔ capacity states q a ≤ s := by
  constructor
  · rintro ⟨enc, dec, ok⟩
    apply maxNatList_le
    intro m hm
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hm
    let ys := answers states q a (q e)
    have le : ys.length ≤ ((finList s).filterMap (dec (q e))).length := by
      apply nodup_length_le_of_subset _ _ (distinct_nodup _)
      intro y hy
      obtain ⟨x, hx, hq, ha⟩ := mem_answers.mp hy
      let z : {t // t ∈ states} := ⟨x, hx⟩
      exact List.mem_filterMap.mpr ⟨enc z, mem_finList _ _, by simpa [z, hq, ha] using ok z⟩
    exact Nat.le_trans le (Nat.le_trans (List.length_filterMap_le _ _) (by simp only [finList_length, Nat.le_refl]))
  · intro bound
    let words := answers states q a
    have rank_lt (e : {x // x ∈ states}) :
        (words (q e.val)).idxOf (a e.val) < (words (q e.val)).length :=
      List.idxOf_lt_length_of_mem (mem_answers.mpr ⟨e.val, e.property, rfl, rfl⟩)
    have width (e : {x // x ∈ states}) : (words (q e.val)).length ≤ s :=
      Nat.le_trans (le_maxNatList _ _ (List.mem_map.mpr ⟨e.val, e.property, rfl⟩)) bound
    refine ⟨fun e => ⟨_, Nat.lt_of_lt_of_le (rank_lt e) (width e)⟩,
      fun b i => (words b)[i.val]?, ?_⟩
    intro e
    exact List.getElem?_eq_some_iff.mpr ⟨rank_lt e, List.getElem_idxOf (rank_lt e)⟩

theorem coarsening (states : List E) (q : E → B) (a : E → A) {C : Type}
    [DecidableEq C] (forget : B → C) :
    capacity states q a ≤ capacity states (forget ∘ q) a := by
  let s := capacity states (forget ∘ q) a
  obtain ⟨enc, dec, ok⟩ := (capacity_iff (states := states) (q := forget ∘ q)
    (a := a) (s := s)).mpr (Nat.le_refl _)
  exact capacity_iff.mp ⟨enc, fun b => dec (forget b), ok⟩

-- A single code attached to each answer has to separate every pair of answers that
-- coexist under any report. Here the decoder is built by searching the allowed table.
omit [DecidableEq A] in
theorem common_code_iff {C : Type} [DecidableEq C] (states : List E) (q : E → B)
    (a : E → A) (code : A → C) :
    (∃ decode : B → C → Option A, ∀ e ∈ states, decode (q e) (code (a e)) = some (a e)) ↔
    (∀ x ∈ states, ∀ y ∈ states, q x = q y → code (a x) = code (a y) → a x = a y) := by
  constructor
  · rintro ⟨d, ok⟩ x hx y hy hq hc
    have h := ok x hx
    rw [hq, hc, ok y hy] at h
    exact (Option.some.inj h).symm
  · intro separates
    let candidates := fun b c => states.filter (fun e => decide (q e = b ∧ code (a e) = c))
    refine ⟨fun b c => ((candidates b c).head?).map a, ?_⟩
    intro e he
    have mem : e ∈ candidates (q e) (code (a e)) := List.mem_filter.mpr ⟨he, by simp⟩
    generalize h : candidates (q e) (code (a e)) = xs at *
    cases xs with
    | nil => simp_all
    | cons x xs =>
      have member : x ∈ candidates (q e) (code (a e)) := h ▸ List.mem_cons_self ..
      have hit := List.mem_filter.mp member
      obtain ⟨hq,hc⟩ := of_decide_eq_true hit.2
      simp [h, separates x hit.1 e he hq hc]


theorem one_symbol_iff (states : List E) (q : E → B) (a : E → A) :
    capacity states q a ≤ 1 ↔ ∀ x ∈ states, ∀ y ∈ states, q x = q y → a x = a y := by
  constructor
  · intro h x hx y hy hq
    obtain ⟨enc, dec, ok⟩ := capacity_iff.mpr h
    have hi : enc ⟨x,hx⟩ = enc ⟨y,hy⟩ := Subsingleton.elim _ _
    have h1 := ok ⟨x,hx⟩
    have h2 := ok ⟨y,hy⟩
    change dec (q x) _ = some (a x) at h1
    change dec (q y) _ = some (a y) at h2
    rw [hq, hi, h2] at h1
    exact (Option.some.inj h1).symm
  · intro h
    obtain ⟨d,ok⟩ := (common_code_iff states q a (fun _ => ())).mpr
      (fun x hx y hy hq _ => h x hx y hy hq)
    exact capacity_iff.mp ⟨fun _ => 0, fun b _ => d b (), fun e => ok e.val e.property⟩

-- For full-state recovery, the decoder condition is precisely injectivity on a report fiber.
theorem full_state_iff (states : List E) (q : E → B) {C : Type}
    [DecidableEq C] (code : E → C) :
    (∃ d : B → C → Option E, ∀ e ∈ states, d (q e) (code e) = some e) ↔
      (∀ x ∈ states, ∀ y ∈ states, q x = q y → code x = code y → x = y) :=
  common_code_iff states q id code

def triangle : List (Nat × Nat) := [(0,0),(0,1),(1,1),(1,2),(2,2),(2,0)]

theorem triangle_two_local : capacity triangle Prod.fst Prod.snd = 2 := by decide

theorem triangle_no_common_bit (code : Nat → Bool) :
    ¬ ∃ d : Nat → Bool → Option Nat, ∀ e ∈ triangle, d e.1 (code e.2) = some e.2 := by
  intro h
  have sep := (common_code_iff triangle Prod.fst Prod.snd code).mp h
  have ne01 : code 0 ≠ code 1 := fun h => (by decide : (0 : Nat) ≠ 1)
    (sep (0,0) (by decide) (0,1) (by decide) rfl h)
  have ne12 : code 1 ≠ code 2 := fun h => (by decide : (1 : Nat) ≠ 2)
    (sep (1,1) (by decide) (1,2) (by decide) rfl h)
  have ne20 : code 2 ≠ code 0 := fun h => (by decide : (2 : Nat) ≠ 0)
    (sep (2,2) (by decide) (2,0) (by decide) rfl h)
  cases h0 : code 0 <;> cases h1 : code 1 <;> cases h2 : code 2 <;> simp_all

theorem swap_invariant_tag_fails {C : Type} (code : Bool → C)
    (invariant : ∀ b, code (!b) = code b) :
    ¬ ∃ d : C → Option Bool, ∀ b, d (code b) = some b := by
  rintro ⟨d, ok⟩
  have he : code true = code false := invariant false
  have h := ok true
  rw [he, ok false] at h
  contradiction


theorem identity_capacity_eq_maxFiber (n m : Nat) (q : Fin n → Fin m) :
    capacity (finList n) q id = maxFiber n m q := by
  let states := finList n
  have exactMin := general_reversible_sink_exact_min n m q
  apply Nat.le_antisymm
  · obtain ⟨u, inj, first⟩ := exactMin.2
    have separates : ∀ x ∈ states, ∀ y ∈ states, q x = q y → (u x).2 = (u y).2 → x = y := by
      intro x _ y _ same tag
      exact inj x y (Prod.ext ((first x).trans (same.trans (first y).symm)) tag)
    obtain ⟨d, ok⟩ := (full_state_iff states q (fun x => (u x).2)).mpr separates
    exact capacity_iff.mp ⟨fun e => (u e.val).2, d, fun e => ok e.val e.property⟩
  · let s := capacity states q id
    obtain ⟨enc, dec, ok⟩ := (capacity_iff (states := states) (q := q) (a := id) (s := s)).mpr (Nat.le_refl _)
    let e := fun x : Fin n => (⟨x, mem_finList n x⟩ : {x // x ∈ states})
    apply exactMin.1 s (fun x => (q x, enc (e x))) _ (fun _ => rfl)
    intro x y h
    have hq := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    change q x = q y at hq
    change enc (e x) = enc (e y) at hr
    have h1 := ok (e x)
    have h2 := ok (e y)
    change dec (q x) (enc (e x)) = some x at h1
    change dec (q y) (enc (e y)) = some y at h2
    rw [hq, hr, h2] at h1
    exact (Option.some.inj h1).symm

-- Labels may name complete future behavior on the reachable carrier. Their construction
-- and the cost of running a decoder remain separate from this equivalence.
theorem completion_for_equivalence (states : List E) (q : E → B) (label : E → A)
    (equiv : E → E → Prop) (correct : ∀ x ∈ states, ∀ y ∈ states,
      label x = label y ↔ equiv x y) (s : Nat) :
    (∃ tag : {e // e ∈ states} → Fin s, ∀ x y, q x.val = q y.val →
      tag x = tag y → equiv x.val y.val) ↔ capacity states q label ≤ s := by
  constructor
  · rintro ⟨tag, sep⟩
    -- Enumerate the subtype so that even an empty domain needs no fallback tag.
    let tagged := states.attach
    let report := fun e : {x // x ∈ states} => q e.val
    let answer := fun e : {x // x ∈ states} => label e.val
    let candidates := fun b (i : Fin s) => tagged.filter (fun e => decide (report e = b ∧ tag e = i))
    refine capacity_iff.mp ⟨tag, fun b i => ((candidates b i).head?).map answer, ?_⟩
    intro x
    have mem : x ∈ candidates (q x.val) (tag x) := List.mem_filter.mpr ⟨List.mem_attach .., by simp [report]⟩
    cases h : candidates (q x.val) (tag x) with
    | nil => rw [h] at mem; contradiction
    | cons y ys =>
      have hit : y ∈ candidates (q x.val) (tag x) := h ▸ List.mem_cons_self ..
      obtain ⟨hy, hi⟩ := of_decide_eq_true (List.mem_filter.mp hit).2
      have eq := (correct y.val y.property x.val x.property).mpr (sep y x hy hi)
      simp [h, answer, eq]
  · intro h
    obtain ⟨tag,d,ok⟩ := capacity_iff.mpr h
    refine ⟨tag, ?_⟩
    intro x y hq hc
    apply (correct x.val x.property y.val y.property).mp
    have hx := ok x
    rw [hq, hc, ok y] at hx
    exact (Option.some.inj hx).symm



-- A consistency task may accept several different outputs for the same state.
-- For each report a menu of s proposals must hit the acceptable set of every state in its fiber.
omit [DecidableEq B] [DecidableEq A] in
theorem acceptable_menu_iff (states : List E) (q : E → B) (ok : E → A → Bool) (s : Nat) :
    (∃ enc : {e // e ∈ states} → Fin s, ∃ dec : B → Fin s → Option A,
      ∀ e, (dec (q e.val) (enc e)).any (ok e.val) = true) ↔
    (∃ menu : B → Fin s → Option A, ∀ e ∈ states, ∃ i, (menu (q e) i).any (ok e) = true) := by
  constructor
  · rintro ⟨enc, dec, valid⟩
    exact ⟨dec, fun e he => ⟨enc ⟨e, he⟩, valid ⟨e, he⟩⟩⟩
  · rintro ⟨menu, hits⟩
    let accepts := fun (e : E) (i : Fin s) => (menu (q e) i).any (ok e)
    let first := fun e => (finList s).find? (accepts e)
    have found (e : {e // e ∈ states}) : (first e.val).isSome = true := by
      obtain ⟨i, hi⟩ := hits e.val e.property
      exact List.find?_isSome.mpr ⟨i, mem_finList s i, hi⟩
    refine ⟨fun e => (first e.val).get (found e), menu, ?_⟩
    intro e
    exact List.find?_some (p := accepts e.val) (l := finList s) (Option.some_get (found e)).symm

-- Each state excludes one of three possible answers. Every pair shares a solution.
theorem pairwise_acceptance_can_fail_globally :
    (∀ x y : Fin 3, ∃ z : Fin 3, z ≠ x ∧ z ≠ y) ∧
    (¬ ∃ z : Fin 3, ∀ x : Fin 3, z ≠ x) := by decide

namespace Packet

inductive State | runningBlank | runningMarked | haltedBlank | haltedMarked deriving DecidableEq
inductive Outcome | halt | advance | stay deriving DecidableEq

def outcome : State → Outcome
  | .runningBlank => .halt
  | .runningMarked => .advance
  | .haltedBlank | .haltedMarked => .stay

def successor : State → State
  | .runningMarked => .runningBlank
  | _ => .haltedBlank

def marked : State → Bool
  | .runningMarked | .haltedMarked => true
  | _ => false

def states : List State := [.runningBlank, .runningMarked, .haltedBlank, .haltedMarked]

end Packet

-- The same control outcome answers the next-state question but loses the old tape mark.
theorem packet_task_capacities :
    capacity Packet.states Packet.outcome Packet.successor = 1 ∧
    capacity Packet.states Packet.outcome Packet.marked = 2 ∧
    capacity [.runningBlank, .haltedBlank] Packet.outcome Packet.marked = 1 := by decide

end TaskCompletion
