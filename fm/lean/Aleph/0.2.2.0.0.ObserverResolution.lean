import Aleph.«0.1.5.0.0.ReportCapacity»

/-!
# Finite observer resolution calculus

AuthorityEffect: None.

Source slices and target mappings are recorded in the companion proof table.
Delegates `pigeonhole` to `Aleph.ReportCapacity.fin_pigeonhole`.
-/

set_option autoImplicit false

namespace Reasoning.ObserverResolution

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

abbrev View := List Nat

def sepB (c : View) (i j : Nat) : Bool :=
  (decide (i ∈ c)) != (decide (j ∈ c))

abbrev Evaluator := List View

def verdictB (E : Evaluator) (i j : Nat) : Bool :=
  E.any (fun c => sepB c i j)

def sigList (Q : List (Nat → Nat)) (x : Nat) : List Nat :=
  Q.map (fun q => q x)

def SigEq (Q : List (Nat → Nat)) (x x' : Nat) : Prop :=
  ∀ q, q ∈ Q → q x = q x'

theorem sigEq_iff_sigList (Q : List (Nat → Nat)) (x x' : Nat) :
    SigEq Q x x' ↔ sigList Q x = sigList Q x' := by
  induction Q with
  | nil => exact ⟨fun _ => rfl, fun _ q hq => by cases hq⟩
  | cons q T ih =>
    constructor
    · intro h
      show q x :: sigList T x = q x' :: sigList T x'
      rw [h q List.mem_cons_self,
        ih.mp (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    · intro h q' hq'
      have hh : q x :: sigList T x = q x' :: sigList T x' := h
      injection hh with h1 h2
      cases hq' with
      | head => exact h1
      | tail _ hm => exact ih.mpr h2 q' hm

def pick (D : List Nat) (P : Nat → Bool) : Option Nat :=
  match D with
  | [] => none
  | a :: t => if P a then some a else pick t P

theorem pick_cons (a : Nat) (t : List Nat) (P : Nat → Bool) :
    pick (a :: t) P = if P a then some a else pick t P := rfl

theorem pick_mem (D : List Nat) (P : Nat → Bool) :
    ∀ r, pick D P = some r → r ∈ D := by
  induction D with
  | nil =>
    intro r h
    have h' : (none : Option Nat) = some r := h
    cases h'
  | cons a t ih =>
    intro r h
    rw [pick_cons] at h
    split at h
    · injection h with h1
      subst h1
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih r h)

theorem pick_holds (D : List Nat) (P : Nat → Bool) :
    ∀ r, pick D P = some r → P r = true := by
  induction D with
  | nil =>
    intro r h
    have h' : (none : Option Nat) = some r := h
    cases h'
  | cons a t ih =>
    intro r h
    rw [pick_cons] at h
    split at h
    · rename_i hp
      injection h with h1
      subst h1
      exact hp
    · exact ih r h

theorem pick_some_of_mem (D : List Nat) (P : Nat → Bool) :
    ∀ x, x ∈ D → P x = true → ∃ r, pick D P = some r := by
  induction D with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx hP
    rw [pick_cons]
    split
    · exact ⟨a, rfl⟩
    · rename_i hpa
      cases hx with
      | head => exact absurd hP hpa
      | tail _ hm => exact ih x hm hP

def pQ (D : List Nat) (Q : List (Nat → Nat)) : Nat → Nat :=
  fun x =>
    (pick D (fun z => decide (sigList Q z = sigList Q x))).getD 0

theorem pQ_spec (D : List Nat) (Q : List (Nat → Nat)) (x : Nat)
    (hx : x ∈ D) :
    pQ D Q x ∈ D ∧ sigList Q (pQ D Q x) = sigList Q x := by
  obtain ⟨r, hr⟩ :=
    pick_some_of_mem D
      (fun z => decide (sigList Q z = sigList Q x)) x hx
      (decide_eq_true rfl)
  have hval : pQ D Q x = r := by
    show (pick D
      (fun z => decide (sigList Q z = sigList Q x))).getD 0 = r
    rw [hr]
    rfl
  constructor
  · rw [hval]
    exact pick_mem D _ r hr
  · rw [hval]
    exact of_decide_eq_true (pick_holds D _ r hr)

theorem pQ_exact (D : List Nat) (Q : List (Nat → Nat)) :
    ∀ x, x ∈ D → ∀ x', x' ∈ D →
      (pQ D Q x = pQ D Q x' ↔ SigEq Q x x') := by
  intro x hx x' hx'
  constructor
  · intro h
    apply (sigEq_iff_sigList Q x x').mpr
    have s1 := (pQ_spec D Q x hx).2
    have s2 := (pQ_spec D Q x' hx').2
    rw [← s1, ← s2, h]
  · intro h
    have hs := (sigEq_iff_sigList Q x x').mp h
    show (pick D
        (fun z => decide (sigList Q z = sigList Q x))).getD 0 =
      (pick D
        (fun z => decide (sigList Q z = sigList Q x'))).getD 0
    rw [hs]

def memB (s : List Nat) : List (List Nat) → Bool
  | [] => false
  | a :: t => if s = a then true else memB s t

theorem memB_cons (s a : List Nat) (t : List (List Nat)) :
    memB s (a :: t) = if s = a then true else memB s t := rfl

theorem memB_iff (s : List Nat) (l : List (List Nat)) :
    memB s l = true ↔ s ∈ l := by
  induction l with
  | nil =>
    constructor
    · intro h; exact Bool.noConfusion h
    · intro h; cases h
  | cons a t ih =>
    rw [memB_cons]
    split
    · rename_i hsa
      subst hsa
      exact ⟨fun _ => List.mem_cons_self, fun _ => rfl⟩
    · rename_i hsa
      constructor
      · intro h
        exact List.mem_cons_of_mem _ (ih.mp h)
      · intro h
        cases h with
        | head => exact absurd rfl hsa
        | tail _ hm => exact ih.mpr hm

def dedupL : List (List Nat) → List (List Nat)
  | [] => []
  | s :: t => bif memB s t then dedupL t else s :: dedupL t

theorem dedupL_cons (s : List Nat) (t : List (List Nat)) :
    dedupL (s :: t) =
      bif memB s t then dedupL t else s :: dedupL t := rfl

def classCount (D : List Nat) (Q : List (Nat → Nat)) : Nat :=
  (dedupL (D.map (sigList Q))).length

def encode (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: t => x + k * encode k t

theorem encode_lt (k : Nat) :
    ∀ l : List Nat, (∀ x ∈ l, x < k) → encode k l < k ^ l.length
  | [], _ => by
      show 0 < k ^ 0
      exact Nat.zero_lt_one
  | x :: t, h => by
      have hx : x < k := h x (List.mem_cons_self ..)
      have ht : encode k t < k ^ t.length :=
        encode_lt k t (fun y hy => h y (List.mem_cons_of_mem x hy))
      have hstep : k * (encode k t + 1) ≤ k * k ^ t.length :=
        Nat.mul_le_mul_left k ht
      have hmul : k * (encode k t + 1) = k * encode k t + k := Nat.mul_succ k _
      show x + k * encode k t < k ^ (t.length + 1)
      have hpow : k ^ (t.length + 1) = k * k ^ t.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      omega

theorem encode_inj (k : Nat) :
    ∀ l m : List Nat, l.length = m.length →
      (∀ x ∈ l, x < k) → (∀ x ∈ m, x < k) →
      encode k l = encode k m → l = m
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hlen, _, _, _ => Nat.noConfusion hlen
  | _ :: _, [], hlen, _, _, _ => Nat.noConfusion hlen
  | x :: t, y :: u, hlen, hx, hy, henc => by
      have hxk : x < k := hx x (List.mem_cons_self ..)
      have hyk : y < k := hy y (List.mem_cons_self ..)
      have ht : ∀ z ∈ t, z < k := fun z hz => hx z (List.mem_cons_of_mem x hz)
      have hu : ∀ z ∈ u, z < k := fun z hz => hy z (List.mem_cons_of_mem y hz)
      have hlen' : t.length = u.length := by
        simp only [List.length_cons] at hlen
        omega
      have henc' : x + k * encode k t = y + k * encode k u := henc

      have hkey : encode k t = encode k u := by
        rcases Nat.lt_trichotomy (encode k t) (encode k u) with hlt | heq | hgt
        · exfalso
          have : k * (encode k t + 1) ≤ k * encode k u :=
            Nat.mul_le_mul_left k hlt
          have hm : k * (encode k t + 1) = k * encode k t + k :=
            Nat.mul_succ k _
          omega
        · exact heq
        · exfalso
          have : k * (encode k u + 1) ≤ k * encode k t :=
            Nat.mul_le_mul_left k hgt
          have hm : k * (encode k u + 1) = k * encode k u + k :=
            Nat.mul_succ k _
          omega
      have hhead : x = y := by
        rw [hkey] at henc'
        omega
      have htail : t = u := encode_inj k t u hlen' ht hu hkey
      rw [hhead, htail]

abbrev Presentation := Nat → Nat

def viewQ (c : View) : Nat → Nat := fun x => if x ∈ c then 1 else 0

def questions (E : Evaluator) : List (Nat → Nat) := E.map viewQ

theorem viewQ_eq_iff (c : View) (x y : Nat) :
    viewQ c x = viewQ c y ↔ ((x ∈ c) ↔ (y ∈ c)) := by
  unfold viewQ
  by_cases hx : x ∈ c <;> by_cases hy : y ∈ c <;> simp [hx, hy]

theorem sepB_eq_false_iff (c : View) (x y : Nat) :
    sepB c x y = false ↔ ((x ∈ c) ↔ (y ∈ c)) := by
  unfold sepB
  by_cases hx : x ∈ c <;> by_cases hy : y ∈ c <;> simp [hx, hy]

theorem verdictB_eq_false_iff (E : Evaluator) (x y : Nat) :
    verdictB E x y = false ↔ ∀ c, c ∈ E → sepB c x y = false := by
  unfold verdictB
  rw [List.any_eq_false]
  constructor
  · intro h c hc
    have := h c hc
    cases hs : sepB c x y with
    | false => rfl
    | true => exact absurd hs this
  · intro h c hc
    rw [h c hc]
    exact Bool.false_ne_true

theorem verdictB_false_iff_sigEq (E : Evaluator) (x y : Nat) :
    verdictB E x y = false ↔ SigEq (questions E) x y := by
  rw [verdictB_eq_false_iff]
  constructor
  · intro h q hq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
    exact (viewQ_eq_iff c x y).mpr ((sepB_eq_false_iff c x y).mp (h c hc))
  · intro h c hc
    exact (sepB_eq_false_iff c x y).mpr
      ((viewQ_eq_iff c x y).mp (h (viewQ c) (List.mem_map.mpr ⟨c, hc, rfl⟩)))

def Sharp (D : List Nat) (E : Evaluator) (p : Presentation) : Prop :=
  ∀ x, x ∈ D → ∀ y, y ∈ D → (verdictB E x y = false ↔ p x = p y)

theorem sigList_questions_length (E : Evaluator) (x : Nat) :
    (sigList (questions E) x).length = E.length := by
  unfold sigList questions
  rw [List.length_map, List.length_map]

theorem sigList_questions_bounded (E : Evaluator) (x : Nat) :
    ∀ z ∈ sigList (questions E) x, z < 2 := by
  intro z hz
  unfold sigList questions at hz
  rw [List.map_map] at hz
  obtain ⟨c, _, hc⟩ := List.mem_map.mp hz
  rw [← hc]
  show (if x ∈ c then (1 : Nat) else 0) < 2
  split <;> decide

def sigCode (E : Evaluator) (x : Nat) : Nat :=
  encode 2 (sigList (questions E) x)

theorem sigCode_lt (E : Evaluator) (x : Nat) : sigCode E x < 2 ^ E.length := by
  have h := encode_lt 2 _ (sigList_questions_bounded E x)
  rw [sigList_questions_length] at h
  exact h

theorem verdict_false_of_sigCode_eq (E : Evaluator) {x y : Nat}
    (h : sigCode E x = sigCode E y) : verdictB E x y = false := by
  apply (verdictB_false_iff_sigEq E x y).mpr
  apply (sigEq_iff_sigList _ x y).mpr
  exact encode_inj 2 _ _
    (by rw [sigList_questions_length, sigList_questions_length])
    (sigList_questions_bounded E x) (sigList_questions_bounded E y) h

theorem nodup_head {α : Type} {x : α} {t : List α}
    (h : List.Nodup (x :: t)) : ∀ a ∈ t, x ≠ a := by
  cases h with
  | cons h1 _ => exact h1

theorem nodup_tail {α : Type} {x : α} {t : List α}
    (h : List.Nodup (x :: t)) : List.Nodup t := by
  cases h with
  | cons _ h2 => exact h2

theorem length_filter_split {α : Type} (p : α → Bool) :
    ∀ l : List α,
      (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: t => by
      have ih := length_filter_split p t
      rw [List.filter_cons, List.filter_cons]
      cases hp : p x with
      | true =>
          show (t.filter p).length + 1 + (t.filter (fun x => !p x)).length
            = t.length + 1
          omega
      | false =>
          show (t.filter p).length + ((t.filter (fun x => !p x)).length + 1)
            = t.length + 1
          omega

theorem filter_eq_nil_of_none {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ y ∈ l, p y = false) → l.filter p = []
  | [], _ => rfl
  | x :: t, h => by
      have hx : p x = false := h x (List.mem_cons_self ..)
      rw [List.filter_cons, hx]
      show t.filter p = []
      exact filter_eq_nil_of_none p t
        (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem filter_nodup {α : Type} (p : α → Bool) :
    ∀ l : List α, List.Nodup l → List.Nodup (l.filter p)
  | [], _ => List.Pairwise.nil
  | x :: t, hnd => by
      rw [List.filter_cons]
      have iht := filter_nodup p t (nodup_tail hnd)
      cases hp : p x with
      | true =>
          show List.Nodup (x :: t.filter p)
          refine List.Pairwise.cons ?_ iht
          intro a ha
          exact nodup_head hnd a (List.mem_filter.mp ha).1
      | false =>
          show List.Nodup (t.filter p)
          exact iht

theorem nodup_filter_eq_le_one (B : Nat) :
    ∀ l : List Nat, List.Nodup l →
      (l.filter (fun x => decide (x = B))).length ≤ 1
  | [], _ => Nat.zero_le 1
  | x :: t, hnd => by
      rw [List.filter_cons]
      cases hp : (decide (x = B)) with
      | true =>
          show (x :: t.filter (fun y => decide (y = B))).length ≤ 1
          have hxB : x = B := of_decide_eq_true hp
          have hnone : ∀ y ∈ t, (decide (y = B)) = false := by
            intro y hy
            refine decide_eq_false ?_
            intro hyB
            exact nodup_head hnd y hy (hxB.trans hyB.symm)
          rw [filter_eq_nil_of_none _ t hnone]
          exact Nat.le_refl 1
      | false =>
          show (t.filter (fun y => decide (y = B))).length ≤ 1
          exact nodup_filter_eq_le_one B t (nodup_tail hnd)

theorem nodup_length_le :
    ∀ (B : Nat) (l : List Nat), List.Nodup l → (∀ x ∈ l, x < B) →
      l.length ≤ B
  | 0, l, _, hb => by
      cases l with
      | nil => exact Nat.le_refl 0
      | cons x t =>
          exact absurd (hb x (List.mem_cons_self ..)) (Nat.not_lt_zero x)
  | B + 1, l, hnd, hb => by
      have hsplit := length_filter_split (fun x => decide (x = B)) l
      have h1 : (l.filter (fun x => decide (x = B))).length ≤ 1 :=
        nodup_filter_eq_le_one B l hnd
      have h2 : (l.filter (fun x => !(decide (x = B)))).length ≤ B := by
        refine nodup_length_le B _ (filter_nodup _ l hnd) ?_
        intro x hx
        have hm := List.mem_filter.mp hx
        have hlt : x < B + 1 := hb x hm.1
        have hne : x ≠ B := by
          have hb2 : ((!(decide (x = B))) = true) := hm.2
          cases hd : (decide (x = B)) with
          | false => exact of_decide_eq_false hd
          | true =>
              rw [hd] at hb2
              exact Bool.noConfusion hb2
        omega
      omega

def upto : Nat → List Nat
  | 0 => []
  | n + 1 => n :: upto n

theorem upto_length : ∀ n, (upto n).length = n
  | 0 => rfl
  | n + 1 => by
      show (upto n).length + 1 = n + 1
      rw [upto_length n]

theorem upto_mem : ∀ (n x : Nat), x ∈ upto n → x < n
  | 0, x, hx => absurd hx (List.not_mem_nil)
  | n + 1, x, hx => by
      rcases List.mem_cons.mp hx with h | h
      · omega
      · have := upto_mem n x h
        omega

theorem map_nodup_of_inj (f : Nat → Nat) :
    ∀ n : Nat, (∀ p, p < n → ∀ q, q < n → p ≠ q → f p ≠ f q) →
      List.Nodup ((upto n).map f)
  | 0, _ => List.Pairwise.nil
  | n + 1, hinj => by
      show List.Nodup (f n :: (upto n).map f)
      refine List.Pairwise.cons ?_ ?_
      · intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have hxn : x < n := upto_mem n x hx
        exact hinj n (by omega) x (by omega) (by omega)
      · exact map_nodup_of_inj f n
          (fun p hp q hq hpq => hinj p (by omega) q (by omega) hpq)

theorem pigeonhole (B : Nat) (f : Nat → Nat)
    (hf : ∀ p, p < B + 1 → f p < B) :
    ∃ p, p < B + 1 ∧ ∃ q, q < B + 1 ∧ p ≠ q ∧ f p = f q := by
  let g : Fin (B + 1) → Fin B := fun i => ⟨f i.val, hf i.val i.isLt⟩
  obtain ⟨a, b, hne, heq⟩ := Aleph.ReportCapacity.fin_pigeonhole g
  exact ⟨a.val, a.isLt, b.val, b.isLt, fun hv => hne (Fin.ext hv), congrArg Fin.val heq⟩

theorem resolution_ceiling (E : Evaluator) (f : Nat → Nat) :
    ∃ s t, s < 2 ^ E.length + 1 ∧ t < 2 ^ E.length + 1 ∧ s ≠ t ∧
      verdictB E (f s) (f t) = false := by
  obtain ⟨s, hs, t, ht, hst, heq⟩ :=
    pigeonhole (2 ^ E.length) (fun t => sigCode E (f t))
      (fun p _ => sigCode_lt E (f p))
  exact ⟨s, t, hs, ht, hst, verdict_false_of_sigCode_eq E heq⟩

theorem not_sharp_of_many_fibers (D : List Nat) (E : Evaluator)
    (p : Presentation) (f : Nat → Nat)
    (hf : ∀ t, t < 2 ^ E.length + 1 → f t ∈ D)
    (hsep : ∀ s t, s < 2 ^ E.length + 1 → t < 2 ^ E.length + 1 → s ≠ t →
      p (f s) ≠ p (f t)) :
    ¬ Sharp D E p := by
  intro hS
  obtain ⟨s, t, hs, ht, hst, hv⟩ := resolution_ceiling E f
  exact hsep s t hs ht hst ((hS (f s) (hf s hs) (f t) (hf t ht)).mp hv)

def bitView (D : List Nat) (idx : Nat → Nat) (b : Nat) : View :=
  D.filter (fun x => (idx x).testBit b)

def bitObserver (D : List Nat) (idx : Nat → Nat) (m : Nat) : Evaluator :=
  (List.range m).map (bitView D idx)

theorem mem_bitView {D : List Nat} {idx : Nat → Nat} {b x : Nat}
    (hx : x ∈ D) : x ∈ bitView D idx b ↔ (idx x).testBit b = true := by
  unfold bitView
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem bitObserver_kernel (D : List Nat) (idx : Nat → Nat) (m : Nat)
    (hidx : ∀ x, x ∈ D → idx x < 2 ^ m) {x y : Nat} (hx : x ∈ D) (hy : y ∈ D) :
    verdictB (bitObserver D idx m) x y = false ↔ idx x = idx y := by
  rw [verdictB_eq_false_iff]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < m
    · have hmem : bitView D idx b ∈ bitObserver D idx m :=
        List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩
      have := (sepB_eq_false_iff _ x y).mp (h _ hmem)
      rw [mem_bitView hx, mem_bitView hy] at this
      exact bool_eq_of_iff this
    · have hb' : m ≤ b := Nat.le_of_not_lt hb
      have hpow : 2 ^ m ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb'
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hidx x hx) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hidx y hy) hpow)]
  · intro h c hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
    apply (sepB_eq_false_iff _ x y).mpr
    rw [mem_bitView hx, mem_bitView hy, h]

theorem bitObserver_sharp (D : List Nat) (idx : Nat → Nat) (m : Nat)
    (hidx : ∀ x, x ∈ D → idx x < 2 ^ m) (p : Presentation)
    (hp : ∀ x, x ∈ D → ∀ y, y ∈ D → (idx x = idx y ↔ p x = p y)) :
    Sharp D (bitObserver D idx m) p := by
  intro x hx y hy
  rw [bitObserver_kernel D idx m hidx hx hy]
  exact hp x hx y hy

def posOf (s : List Nat) : List (List Nat) → Nat
  | [] => 0
  | a :: t => if s = a then 0 else posOf s t + 1

theorem posOf_cons (s a : List Nat) (t : List (List Nat)) :
    posOf s (a :: t) = if s = a then 0 else posOf s t + 1 := rfl

theorem posOf_lt {s : List Nat} :
    ∀ {l : List (List Nat)}, s ∈ l → posOf s l < l.length := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons a t ih =>
    intro h
    rw [posOf_cons]
    split
    · exact Nat.succ_pos _
    · rename_i hne
      have hs : s ∈ t := by
        cases h with
        | head => exact absurd rfl hne
        | tail _ hm => exact hm
      exact Nat.succ_lt_succ (ih hs)

theorem posOf_inj {s s' : List Nat} :
    ∀ {l : List (List Nat)}, s ∈ l → s' ∈ l → posOf s l = posOf s' l → s = s' := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons a t ih =>
    intro hs hs' heq
    rw [posOf_cons, posOf_cons] at heq
    by_cases h1 : s = a
    · by_cases h2 : s' = a
      · exact h1.trans h2.symm
      · rw [if_pos h1, if_neg h2] at heq
        exact absurd heq (Nat.noConfusion)
    · by_cases h2 : s' = a
      · rw [if_neg h1, if_pos h2] at heq
        exact absurd heq.symm (Nat.noConfusion)
      · rw [if_neg h1, if_neg h2] at heq
        have hst : s ∈ t := by
          cases hs with
          | head => exact absurd rfl h1
          | tail _ hm => exact hm
        have hst' : s' ∈ t := by
          cases hs' with
          | head => exact absurd rfl h2
          | tail _ hm => exact hm
        exact ih hst hst' (Nat.succ.inj heq)

theorem mem_dedupL (s : List Nat) :
    ∀ l : List (List Nat), s ∈ dedupL l ↔ s ∈ l := by
  intro l
  induction l with
  | nil => exact Iff.rfl
  | cons a t ih =>
    rw [dedupL_cons]
    cases hm : memB a t with
    | true =>
      have ha : a ∈ t := (memB_iff a t).mp hm
      show s ∈ dedupL t ↔ s ∈ a :: t
      rw [ih]
      constructor
      · exact fun h => List.mem_cons_of_mem a h
      · intro h
        cases h with
        | head => exact ha
        | tail _ hm' => exact hm'
    | false =>
      show s ∈ a :: dedupL t ↔ s ∈ a :: t
      rw [List.mem_cons, List.mem_cons, ih]

def classList (D : List Nat) (p : Presentation) : List (List Nat) :=
  dedupL (D.map (sigList [p]))

theorem sigList_single (p : Presentation) (x : Nat) :
    sigList [p] x = [p x] := rfl

def fiberIdx (D : List Nat) (p : Presentation) (x : Nat) : Nat :=
  posOf (sigList [p] x) (classList D p)

theorem mem_classList_of_mem (D : List Nat) (p : Presentation) {x : Nat}
    (hx : x ∈ D) : sigList [p] x ∈ classList D p :=
  (mem_dedupL _ _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem fiberIdx_lt (D : List Nat) (p : Presentation) {x : Nat} (hx : x ∈ D) :
    fiberIdx D p x < classCount D [p] :=
  posOf_lt (mem_classList_of_mem D p hx)

theorem fiberIdx_eq_iff (D : List Nat) (p : Presentation) {x y : Nat}
    (hx : x ∈ D) (hy : y ∈ D) :
    fiberIdx D p x = fiberIdx D p y ↔ p x = p y := by
  constructor
  · intro h
    have h' : sigList [p] x = sigList [p] y :=
      posOf_inj (mem_classList_of_mem D p hx) (mem_classList_of_mem D p hy) h
    rw [sigList_single, sigList_single] at h'
    injection h'
  · intro h
    unfold fiberIdx
    rw [sigList_single, sigList_single, h]

def Consistent (D : List Nat) (E : Evaluator) (p : Nat → Nat) : Prop :=
  ∀ x, x ∈ D → ∀ y, y ∈ D → verdictB E x y = true → p x ≠ p y

theorem actor_consistent (D : List Nat) (E : Evaluator) :
    Consistent D E (pQ D (questions E)) := by
  intro x hx y hy hv hp
  have hs := (pQ_exact D (questions E) x hx y hy).mp hp
  have hf := (verdictB_false_iff_sigEq E x y).mpr hs
  rw [hf] at hv
  exact Bool.noConfusion hv

def markOne (p : Nat → Nat) (x : Nat) : Nat → Nat :=
  fun z => 2 * p z + (if z = x then 1 else 0)

theorem markOne_eq {p : Nat → Nat} {x a b : Nat}
    (h : markOne p x a = markOne p x b) : p a = p b := by
  unfold markOne at h
  by_cases ha : a = x <;> by_cases hb : b = x
  · rw [if_pos ha, if_pos hb] at h; omega
  · rw [if_pos ha, if_neg hb] at h; omega
  · rw [if_neg ha, if_pos hb] at h; omega
  · rw [if_neg ha, if_neg hb] at h; omega

theorem markOne_separates {p : Nat → Nat} {x y : Nat} (hxy : x ≠ y)
    (hp : p x = p y) : markOne p x x ≠ markOne p x y := by
  unfold markOne
  rw [if_pos rfl, if_neg (Ne.symm hxy)]
  omega

theorem markOne_consistent (D : List Nat) (E : Evaluator) (x : Nat) :
    Consistent D E (markOne (pQ D (questions E)) x) :=
  fun a ha b hb hv h => actor_consistent D E a ha b hb hv (markOne_eq h)

theorem observer_cannot_read_resolution (D : List Nat) (E : Evaluator)
    {x y : Nat} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y)
    (hv : verdictB E x y = false) :
    ∃ p₀ p₁ : Nat → Nat, Consistent D E p₀ ∧ Consistent D E p₁ ∧
      p₀ x = p₀ y ∧ p₁ x ≠ p₁ y := by
  have hm : pQ D (questions E) x = pQ D (questions E) y :=
    (pQ_exact D (questions E) x hx y hy).mpr
      ((verdictB_false_iff_sigEq E x y).mp hv)
  exact ⟨pQ D (questions E), markOne (pQ D (questions E)) x,
    actor_consistent D E, markOne_consistent D E x, hm, markOne_separates hxy hm⟩

theorem sharp_fixes_partition {D : List Nat} {E : Evaluator} {p p' : Presentation}
    (h : Sharp D E p) (h' : Sharp D E p') :
    ∀ x, x ∈ D → ∀ y, y ∈ D → (p x = p y ↔ p' x = p' y) := by
  intro x hx y hy
  rw [← h x hx y hy, ← h' x hx y hy]

def sharpObserver (D : List Nat) (p : Presentation) (m : Nat) : Evaluator :=
  bitObserver D (fiberIdx D p) m

theorem sharpObserver_sharp (D : List Nat) (p : Presentation) (m : Nat)
    (h : classCount D [p] ≤ 2 ^ m) : Sharp D (sharpObserver D p m) p :=
  bitObserver_sharp D _ m
    (fun _ hx => Nat.lt_of_lt_of_le (fiberIdx_lt D p hx) h) p
    (fun _ hx _ hy => fiberIdx_eq_iff D p hx hy)

theorem posOf_dedupL_congr (D : List Nat) (f g : Nat → List Nat)
    (h : ∀ a, a ∈ D → ∀ b, b ∈ D → (f a = f b ↔ g a = g b)) :
    ∀ x, x ∈ D →
      posOf (f x) (dedupL (D.map f)) = posOf (g x) (dedupL (D.map g)) := by
  induction D with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    have ih' := ih (fun b hb c hc =>
      h b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))
    have hmem : memB (f a) (t.map f) = memB (g a) (t.map g) := by
      cases hf : memB (f a) (t.map f) with
      | true =>
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp ((memB_iff _ _).mp hf)
        have hgb : g b = g a :=
          (h b (List.mem_cons_of_mem _ hb) a List.mem_cons_self).mp hfb
        exact ((memB_iff _ _).mpr (List.mem_map.mpr ⟨b, hb, hgb⟩)).symm
      | false =>
        cases hg : memB (g a) (t.map g) with
        | false => rfl
        | true =>
          obtain ⟨b, hb, hgb⟩ := List.mem_map.mp ((memB_iff _ _).mp hg)
          have hfb : f b = f a :=
            (h b (List.mem_cons_of_mem _ hb) a List.mem_cons_self).mpr hgb
          have := (memB_iff _ _).mpr (List.mem_map.mpr ⟨b, hb, hfb⟩)
          rw [hf] at this
          exact Bool.noConfusion this
    intro x hx
    simp only [List.map_cons, dedupL_cons]
    cases hf : memB (f a) (t.map f) with
    | true =>
      rw [← hmem, hf]
      simp only [cond_true]
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp ((memB_iff _ _).mp hf)
      cases hx with
      | head =>
        have hgb : g b = g a :=
          (h b (List.mem_cons_of_mem _ hb) a List.mem_cons_self).mp hfb
        rw [← hfb, ← hgb]
        exact ih' b hb
      | tail _ hm => exact ih' x hm
    | false =>
      rw [← hmem, hf]
      simp only [cond_false, posOf_cons]
      cases hx with
      | head =>
        rw [if_pos rfl, if_pos rfl]
      | tail _ hm =>
        have hfx : f x ≠ f a := by
          intro he
          have := (memB_iff _ _).mpr (List.mem_map.mpr ⟨x, hm, he⟩)
          rw [hf] at this
          exact Bool.noConfusion this
        have hgx : g x ≠ g a := fun he => hfx
          ((h x (List.mem_cons_of_mem _ hm) a List.mem_cons_self).mpr he)
        rw [if_neg hfx, if_neg hgx, ih' x hm]

theorem fiberIdx_congr (D : List Nat) (p p' : Presentation)
    (h : ∀ x, x ∈ D → ∀ y, y ∈ D → (p x = p y ↔ p' x = p' y)) :
    ∀ x, x ∈ D → fiberIdx D p x = fiberIdx D p' x := by
  intro x hx
  unfold fiberIdx classList
  apply posOf_dedupL_congr D (sigList [p]) (sigList [p'])
  · intro a _ b _
    rw [sigList_single, sigList_single, sigList_single, sigList_single]
    constructor
    · intro he; injection he with he; rw [(h a ‹_› b ‹_›).mp he]
    · intro he; injection he with he; rw [(h a ‹_› b ‹_›).mpr he]
  · exact hx

theorem sharpObserver_congr (D : List Nat) (p p' : Presentation) (m : Nat)
    (h : ∀ x, x ∈ D → ∀ y, y ∈ D → (p x = p y ↔ p' x = p' y)) :
    sharpObserver D p m = sharpObserver D p' m := by
  unfold sharpObserver bitObserver bitView
  apply List.map_congr_left
  intro b _
  apply List.filter_congr
  intro x hx
  rw [fiberIdx_congr D p p' h x hx]

end Reasoning.ObserverResolution

/-! ## Public theorem axiom census -/

#print axioms Reasoning.ObserverResolution.actor_consistent
#print axioms Reasoning.ObserverResolution.bitObserver_kernel
#print axioms Reasoning.ObserverResolution.bitObserver_sharp
#print axioms Reasoning.ObserverResolution.bool_eq_of_iff
#print axioms Reasoning.ObserverResolution.dedupL_cons
#print axioms Reasoning.ObserverResolution.encode_inj
#print axioms Reasoning.ObserverResolution.encode_lt
#print axioms Reasoning.ObserverResolution.fiberIdx_congr
#print axioms Reasoning.ObserverResolution.fiberIdx_eq_iff
#print axioms Reasoning.ObserverResolution.fiberIdx_lt
#print axioms Reasoning.ObserverResolution.filter_eq_nil_of_none
#print axioms Reasoning.ObserverResolution.filter_nodup
#print axioms Reasoning.ObserverResolution.length_filter_split
#print axioms Reasoning.ObserverResolution.map_nodup_of_inj
#print axioms Reasoning.ObserverResolution.markOne_consistent
#print axioms Reasoning.ObserverResolution.markOne_eq
#print axioms Reasoning.ObserverResolution.markOne_separates
#print axioms Reasoning.ObserverResolution.memB_cons
#print axioms Reasoning.ObserverResolution.memB_iff
#print axioms Reasoning.ObserverResolution.mem_bitView
#print axioms Reasoning.ObserverResolution.mem_classList_of_mem
#print axioms Reasoning.ObserverResolution.mem_dedupL
#print axioms Reasoning.ObserverResolution.nodup_filter_eq_le_one
#print axioms Reasoning.ObserverResolution.nodup_head
#print axioms Reasoning.ObserverResolution.nodup_length_le
#print axioms Reasoning.ObserverResolution.nodup_tail
#print axioms Reasoning.ObserverResolution.not_sharp_of_many_fibers
#print axioms Reasoning.ObserverResolution.observer_cannot_read_resolution
#print axioms Reasoning.ObserverResolution.pQ_exact
#print axioms Reasoning.ObserverResolution.pQ_spec
#print axioms Reasoning.ObserverResolution.pick_cons
#print axioms Reasoning.ObserverResolution.pick_holds
#print axioms Reasoning.ObserverResolution.pick_mem
#print axioms Reasoning.ObserverResolution.pick_some_of_mem
#print axioms Reasoning.ObserverResolution.pigeonhole
#print axioms Reasoning.ObserverResolution.posOf_cons
#print axioms Reasoning.ObserverResolution.posOf_dedupL_congr
#print axioms Reasoning.ObserverResolution.posOf_inj
#print axioms Reasoning.ObserverResolution.posOf_lt
#print axioms Reasoning.ObserverResolution.resolution_ceiling
#print axioms Reasoning.ObserverResolution.sepB_eq_false_iff
#print axioms Reasoning.ObserverResolution.sharpObserver_congr
#print axioms Reasoning.ObserverResolution.sharpObserver_sharp
#print axioms Reasoning.ObserverResolution.sharp_fixes_partition
#print axioms Reasoning.ObserverResolution.sigCode_lt
#print axioms Reasoning.ObserverResolution.sigEq_iff_sigList
#print axioms Reasoning.ObserverResolution.sigList_questions_bounded
#print axioms Reasoning.ObserverResolution.sigList_questions_length
#print axioms Reasoning.ObserverResolution.sigList_single
#print axioms Reasoning.ObserverResolution.upto_length
#print axioms Reasoning.ObserverResolution.upto_mem
#print axioms Reasoning.ObserverResolution.verdictB_eq_false_iff
#print axioms Reasoning.ObserverResolution.verdictB_false_iff_sigEq
#print axioms Reasoning.ObserverResolution.verdict_false_of_sigCode_eq
#print axioms Reasoning.ObserverResolution.viewQ_eq_iff
