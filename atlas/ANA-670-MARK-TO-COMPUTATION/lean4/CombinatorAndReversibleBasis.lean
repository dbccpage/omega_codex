/-
Copyright (c) 2026 Omega Codex. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omega Codex Contributors
-/

set_option autoImplicit false

/-!
# SKI Combinators, Reversible Gate Basis, and Finite Landauer Erasure Bounds

Mechanizes two complementary parts of the computation bridge:
1. `SKI` combinator reduction (`skk_identity`, `sk_composition_B`,
   `mockingbird_replicates`, `omega_self_replicates`, constructive failure of
   strong normalization `omega_not_terminating` via a 5-state `Acc` cycle, and
   explicit argument erasure `k_erases_distinct_arguments`).
2. Reversible Boolean gate basis (`toffoli`, `fredkin`), involutivity,
   injectivity, Hamming-weight conservation, ancilla-based `NAND` / `NOT` / `AND`
   simulation, non-bijectivity of 2-bit `NAND` (`nand_no_two_bit_bijection`),
   choice-free finite `2^k` Landauer fiber-size and sink-cardinality bounds
   (`prod_erasure_uniform_fiber`, `fin_erasure_uniform_fiber`,
   `landauer_k_bit_erasure_not_injective`, `reversible_sink_cardinality_lower_bound`),
   and the exact general characterization `general_reversible_sink_exact_min`
   (minimum sink cardinality for an injective dilation of any finite report
   map `f : Fin n → Fin m` equals `max_b |f⁻¹(b)|`), seeding `IMG-09` on
   declared finite state spaces without physical entropy claims.

Anchors in the root estate: `Computation.BooleFromDifference` (`DER-183`),
`Computation.Rewriting` (`DER-182`), `Computation.CircuitCounting` (`DER-185`),
`IrreversibleFork`, and `IMG-09`.

Core Lean 4.33.0 only; zero Mathlib; axioms subset of `[propext, Quot.sound]`.
-/

namespace FromU0ToComputation.CombinatorAndReversibleBasis

/-! ## Part A: SKI Combinator Algebra and Non-Terminating Self-Replication -/

/-- Combinator terms built from `S`, `K`, and application. -/
inductive SKI : Type where
  | S : SKI
  | K : SKI
  | app : SKI → SKI → SKI
  deriving DecidableEq, Repr

/-- Standard `I := S K K` combinator. -/
def skI : SKI := .app (.app .S .K) .K

/-- Composition combinator `B := S (K S) K`. -/
def skB : SKI := .app (.app .S (.app .K .S)) .K

/-- Mockingbird self-applicator `M := S I I`. -/
def skM : SKI := .app (.app .S skI) skI

/-- Single-step weak/full reduction on `SKI` terms. -/
inductive SKIStep : SKI → SKI → Prop where
  | k_rule (x y : SKI) : SKIStep (.app (.app .K x) y) x
  | s_rule (x y z : SKI) :
      SKIStep (.app (.app (.app .S x) y) z) (.app (.app x z) (.app y z))
  | cong_left {f f' a : SKI} : SKIStep f f' → SKIStep (.app f a) (.app f' a)
  | cong_right {f a a' : SKI} : SKIStep a a' → SKIStep (.app f a) (.app f a')

/-- Zero-or-more-step reduction. -/
inductive SKIReach : SKI → SKI → Prop where
  | refl (t : SKI) : SKIReach t t
  | tail {a b c : SKI} : SKIReach a b → SKIStep b c → SKIReach a c

/-- One-or-more-step reduction. -/
inductive SKIPlus : SKI → SKI → Prop where
  | single {a b : SKI} : SKIStep a b → SKIPlus a b
  | tail {a b c : SKI} : SKIPlus a b → SKIStep b c → SKIPlus a c

namespace SKIReach

theorem trans {a b c : SKI} (h₁ : SKIReach a b) (h₂ : SKIReach b c) :
    SKIReach a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hstep ih => exact .tail ih hstep

theorem of_plus {a b : SKI} (h : SKIPlus a b) : SKIReach a b := by
  induction h with
  | single hs => exact .tail (.refl _) hs
  | tail _ hs ih => exact .tail ih hs

theorem cong_left {f f' a : SKI} (h : SKIReach f f') :
    SKIReach (.app f a) (.app f' a) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (.cong_left hs)

theorem cong_right {f a a' : SKI} (h : SKIReach a a') :
    SKIReach (.app f a) (.app f a') := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (.cong_right hs)

end SKIReach

namespace SKIPlus

theorem trans_reach {a b c : SKI} (h₁ : SKIPlus a b) (h₂ : SKIReach b c) :
    SKIPlus a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hstep ih => exact .tail ih hstep

theorem trans {a b c : SKI} (h₁ : SKIPlus a b) (h₂ : SKIPlus b c) :
    SKIPlus a c :=
  h₁.trans_reach (SKIReach.of_plus h₂)

theorem cong_left {f f' a : SKI} (h : SKIPlus f f') :
    SKIPlus (.app f a) (.app f' a) := by
  induction h with
  | single hs => exact .single (.cong_left hs)
  | tail _ hs ih => exact .tail ih (.cong_left hs)

theorem cong_right {f a a' : SKI} (h : SKIPlus a a') :
    SKIPlus (.app f a) (.app f a') := by
  induction h with
  | single hs => exact .single (.cong_right hs)
  | tail _ hs ih => exact .tail ih (.cong_right hs)

end SKIPlus

/-- `I x ->+ x` for `I := S K K`. -/
theorem skk_identity (x : SKI) : SKIPlus (.app skI x) x :=
  .tail (.single (.s_rule .K .K x)) (.k_rule x (.app .K x))

/-- `B f g x ->+ f (g x)` for `B := S (K S) K`. -/
theorem sk_composition_B (f g x : SKI) :
    SKIPlus (.app (.app (.app skB f) g) x) (.app f (.app g x)) := by
  have h1 : SKIStep (.app (.app (.app skB f) g) x)
      (.app (.app (.app (.app (.app .K .S) f) (.app .K f)) g) x) :=
    .cong_left (.cong_left (.s_rule (.app .K .S) .K f))
  have h2 : SKIStep (.app (.app (.app (.app (.app .K .S) f) (.app .K f)) g) x)
      (.app (.app (.app .S (.app .K f)) g) x) :=
    .cong_left (.cong_left (.cong_left (.k_rule .S f)))
  have h3 : SKIStep (.app (.app (.app .S (.app .K f)) g) x)
      (.app (.app (.app .K f) x) (.app g x)) :=
    .s_rule (.app .K f) g x
  have h4 : SKIStep (.app (.app (.app .K f) x) (.app g x))
      (.app f (.app g x)) :=
    .cong_left (.k_rule f x)
  exact .tail (.tail (.tail (SKIPlus.single h1) h2) h3) h4

/-- `M x ->+ x x` for the Mockingbird `M := S I I`. -/
theorem mockingbird_replicates (x : SKI) : SKIPlus (.app skM x) (.app x x) := by
  have h1 : SKIStep (.app skM x) (.app (.app skI x) (.app skI x)) :=
    .s_rule skI skI x
  have h2 : SKIPlus (.app (.app skI x) (.app skI x)) (.app x (.app skI x)) :=
    (skk_identity x).cong_left
  have h3 : SKIPlus (.app x (.app skI x)) (.app x x) :=
    (skk_identity x).cong_right
  exact (SKIPlus.single h1).trans (h2.trans h3)

/-- `Omega := M M` self-replicates in `SKIPlus`. -/
theorem omega_self_replicates : SKIPlus (.app skM skM) (.app skM skM) :=
  mockingbird_replicates skM

/-- Explicit 5-step cycle witnessing failure of strong normalization of `M M`
    via `Acc` induction with zero classical choice (does not itself assert that
    every reduction strategy diverges or that no normal form is reachable). -/
theorem omega_not_terminating : ¬ Acc (fun y x => SKIStep x y) (.app skM skM) := by
  let t0 : SKI := .app skM skM
  let t1 : SKI := .app (.app skI skM) (.app skI skM)
  let t2 : SKI := .app (.app (.app .K skM) (.app .K skM)) (.app skI skM)
  let t3 : SKI := .app skM (.app skI skM)
  let t4 : SKI := .app skM (.app (.app .K skM) (.app .K skM))
  have s01 : SKIStep t0 t1 := .s_rule skI skI skM
  have s12 : SKIStep t1 t2 := .cong_left (.s_rule .K .K skM)
  have s23 : SKIStep t2 t3 := .cong_left (.k_rule skM (.app .K skM))
  have s34 : SKIStep t3 t4 := .cong_right (.s_rule .K .K skM)
  have s40 : SKIStep t4 t0 := .cong_right (.k_rule skM (.app .K skM))
  have hloop : ∀ t : SKI, Acc (fun y x => SKIStep x y) t →
      t = t0 ∨ t = t1 ∨ t = t2 ∨ t = t3 ∨ t = t4 → False := by
    intro t hacc
    induction hacc with
    | intro t _ ih =>
      intro hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact ih t1 s01 (Or.inr (Or.inl rfl))
      · exact ih t2 s12 (Or.inr (Or.inr (Or.inl rfl)))
      · exact ih t3 s23 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact ih t4 s34 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact ih t0 s40 (Or.inl rfl)
  intro hacc0
  exact hloop t0 hacc0 (Or.inl rfl)

/-- `K` collapses distinct second arguments `y₁` and `y₂` to `x`. -/
theorem k_erases_distinct_arguments (x y₁ y₂ : SKI) :
    SKIReach (.app (.app .K x) y₁) x ∧ SKIReach (.app (.app .K x) y₂) x :=
  ⟨.tail (.refl _) (.k_rule x y₁), .tail (.refl _) (.k_rule x y₂)⟩

/-! ## Part B: Reversible Boolean Gate Basis and Finite Landauer Erasure Bounds -/

/-- 3-bit Toffoli (CCNOT) gate. -/
def toffoli (t : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (t.1, t.2.1, Bool.xor t.2.2 (t.1 && t.2.1))

/-- 3-bit Fredkin (CSWAP) gate. -/
def fredkin (t : Bool × Bool × Bool) : Bool × Bool × Bool :=
  if t.1 then (t.1, t.2.2, t.2.1) else t

/-- Hamming weight of a 3-bit state. -/
def hamming3 (t : Bool × Bool × Bool) : Nat :=
  t.1.toNat + t.2.1.toNat + t.2.2.toNat

theorem toffoli_involutive : ∀ t : Bool × Bool × Bool, toffoli (toffoli t) = t := by
  rintro ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem toffoli_injective : ∀ t₁ t₂ : Bool × Bool × Bool,
    toffoli t₁ = toffoli t₂ → t₁ = t₂ := by
  intro t₁ t₂ h
  have h1 := congrArg toffoli h
  rw [toffoli_involutive t₁, toffoli_involutive t₂] at h1
  exact h1

theorem fredkin_involutive : ∀ t : Bool × Bool × Bool, fredkin (fredkin t) = t := by
  rintro ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem fredkin_injective : ∀ t₁ t₂ : Bool × Bool × Bool,
    fredkin t₁ = fredkin t₂ → t₁ = t₂ := by
  intro t₁ t₂ h
  have h1 := congrArg fredkin h
  rw [fredkin_involutive t₁, fredkin_involutive t₂] at h1
  exact h1

theorem fredkin_conserves_weight : ∀ t : Bool × Bool × Bool,
    hamming3 (fredkin t) = hamming3 t := by
  rintro ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

/-- Toffoli computes `NAND(a, b)` using one constant ancilla `true` while retaining `(a, b)`. -/
theorem toffoli_simulates_nand : ∀ a b : Bool,
    toffoli (a, b, true) = (a, b, !(a && b)) := by
  decide

/-- Fredkin computes `NOT` (with ancilla `(true, false)`) and `AND` (with ancilla `false`). -/
theorem fredkin_simulates_not_and :
    (∀ a : Bool, (fredkin (a, true, false)).2.1 = !a) ∧
    (∀ a b : Bool, (fredkin (a, b, false)).2.2 = (a && b)) := by
  constructor
  · intro a; cases a <;> rfl
  · intro a b; cases a <;> cases b <;> rfl

/-- Two bits cannot carry an injective map whose first projection is `NAND`:
    three inputs `(false,false)`, `(false,true)`, `(true,false)` collide into
    `(true, false)` or `(true, true)`. -/
theorem nand_no_two_bit_bijection :
    ¬ ∃ g : Bool × Bool → Bool × Bool,
      (∀ x y, g x = g y → x = y) ∧ (∀ a b, (g (a, b)).1 = !(a && b)) := by
  rintro ⟨g, hinj, hnand⟩
  have h00 : (g (false, false)).1 = true := hnand false false
  have h01 : (g (false, true)).1 = true := hnand false true
  have h10 : (g (true, false)).1 = true := hnand true false
  cases hg00 : g (false, false) with
  | mk f00 s00 =>
    cases hg01 : g (false, true) with
    | mk f01 s01 =>
      cases hg10 : g (true, false) with
      | mk f10 s10 =>
        rw [hg00] at h00
        rw [hg01] at h01
        rw [hg10] at h10
        dsimp only at h00 h01 h10
        subst h00 h01 h10
        cases s00 <;> cases s01 <;> cases s10
        · have heq := hinj _ _ (hg00.trans hg01.symm); exact absurd heq (by decide)
        · have heq := hinj _ _ (hg00.trans hg01.symm); exact absurd heq (by decide)
        · have heq := hinj _ _ (hg00.trans hg10.symm); exact absurd heq (by decide)
        · have heq := hinj _ _ (hg01.trans hg10.symm); exact absurd heq (by decide)
        · have heq := hinj _ _ (hg01.trans hg10.symm); exact absurd heq (by decide)
        · have heq := hinj _ _ (hg00.trans hg10.symm); exact absurd heq (by decide)
        · have heq := hinj _ _ (hg00.trans hg01.symm); exact absurd heq (by decide)
        · have heq := hinj _ _ (hg00.trans hg01.symm); exact absurd heq (by decide)

/-! ### Choice-Free Finite List Counting and `2^k` Landauer Erasure Fibers -/

/-- Remove first occurrence of `a` (local choice-free helper matching `CircuitCounting`). -/
def rm {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: rm a xs

theorem length_rm {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, a ∈ l → (rm a l).length + 1 = l.length
  | [], h => nomatch h
  | x :: xs, h => by
    by_cases hx : x = a
    · simp [rm, hx]
    · have hxs : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hx
        | tail _ ht => exact ht
      simp only [rm, hx, if_false, List.length_cons]
      rw [length_rm a xs hxs]

theorem mem_rm {α : Type} [DecidableEq α] (a y : α) (hy : y ≠ a) :
    ∀ l : List α, y ∈ l → y ∈ rm a l
  | [], h => nomatch h
  | x :: xs, h => by
    by_cases hx : x = a
    · simp only [rm, hx, if_true]
      cases h with
      | head => exact absurd hx hy
      | tail _ ht => exact ht
    · simp only [rm, hx, if_false]
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (mem_rm a y hy xs ht)

/-- Choice-free list pigeonhole: `Nodup` sublist cannot exceed host list length. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.Mem.head _)
    have ht : ∀ x, x ∈ t → x ∈ rm a l₂ := by
      intro x hx
      have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact mem_rm a x hxa l₂ (hsub x (List.Mem.tail _ hx))
    have ih := nodup_length_le_of_subset t (rm a l₂) hnd.2 ht
    have hl := length_rm a l₂ ha
    simp only [List.length_cons]
    omega

theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    have ih := nodup_filter p h.2
    cases hx : p x
    · simp only [List.filter_cons, hx, Bool.false_eq_true, if_false]
      exact ih
    · simp only [List.filter_cons, hx, if_true, List.nodup_cons]
      refine ⟨fun hm => ?_, ih⟩
      rw [List.mem_filter] at hm
      exact h.1 hm.1

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hinj h.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨y, hy, hyx⟩
    exact h.1 ((hinj y x hyx) ▸ hy)

/-- Complete duplicate-free enumeration of `Fin n`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.succ_pos n⟩ :: (finList n).map Fin.succ

theorem finList_length : ∀ n : Nat, (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp only [finList, List.length_cons, List.length_map, finList_length n]

theorem mem_finList : ∀ (n : Nat) (x : Fin n), x ∈ finList n
  | 0, x => Fin.elim0 x
  | n + 1, ⟨0, _⟩ => List.Mem.head _
  | n + 1, ⟨i + 1, hi⟩ => by
    simp only [finList]
    exact List.Mem.tail _ (List.mem_map.2 ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, mem_finList n _, rfl⟩)

theorem finList_nodup : ∀ n : Nat, (finList n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    simp only [finList]
    rw [List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj (fun _ _ h => Fin.succ_inj.mp h) (finList_nodup n)⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨y, _, hy⟩
    have hval := congrArg Fin.val hy
    simp only [Fin.val_succ] at hval
    exact Nat.succ_ne_zero y.val hval

/-- Cartesian product list over two lists. -/
def listProd {α β : Type} (as : List α) (bs : List β) : List (α × β) :=
  as.flatMap (fun a => bs.map (fun b => (a, b)))

theorem listProd_length {α β : Type} (as : List α) (bs : List β) :
    (listProd as bs).length = as.length * bs.length := by
  induction as with
  | nil => simp [listProd]
  | cons a rest ih =>
    simp only [listProd, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih, List.length_cons, Nat.succ_mul]
    omega

theorem mem_listProd {α β : Type} {as : List α} {bs : List β} {a : α} {b : β} :
    (a, b) ∈ listProd as bs ↔ a ∈ as ∧ b ∈ bs := by
  simp only [listProd, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a', ha', b', hb', hpair⟩
    injection hpair with h1 h2
    exact ⟨h1 ▸ ha', h2 ▸ hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem listProd_nodup {α β : Type} :
    ∀ {as : List α} {bs : List β}, as.Nodup → bs.Nodup → (listProd as bs).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: rest, bs, ha, hb => by
    rw [List.nodup_cons] at ha
    simp only [listProd, List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (fun x y h => (Prod.mk.inj h).2) hb,
      listProd_nodup ha.2 hb, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_map] at hx
    rcases hx with ⟨b', _, rfl⟩
    change (a, b') ∈ listProd rest bs at hy
    rw [mem_listProd] at hy
    exact ha.1 hy.1

/-- Fiber cardinality of `b` under `f` over an enumerated domain `xs`. -/
def fiberCount {α β : Type} [DecidableEq β] (xs : List α) (f : α → β) (b : β) : Nat :=
  (xs.filter (fun a => decide (f a = b))).length

private theorem filter_eq_nil_of_false {α : Type} (p : α → Bool) :
    ∀ (l : List α), (∀ a, a ∈ l → p a = false) → l.filter p = []
  | [], _ => rfl
  | a :: l, h => by
    have ha : p a = false := h a (List.Mem.head _)
    have hl := filter_eq_nil_of_false p l (fun b hb => h b (List.Mem.tail _ hb))
    simp only [List.filter_cons, ha, Bool.false_eq_true, if_false]
    exact hl

theorem filter_eq_singleton_length {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ y : α, y ∈ l →
      (l.filter (fun b => decide (b = y))).length = 1
  | [], _, _, h => nomatch h
  | x :: xs, hnd, y, hmem => by
    rw [List.nodup_cons] at hnd
    by_cases hxy : x = y
    · subst hxy
      simp only [List.filter_cons, decide_true, if_true, List.length_cons]
      have hnil : xs.filter (fun b => decide (b = x)) = [] := by
        apply filter_eq_nil_of_false
        intro b hb
        exact decide_eq_false (fun hbx => hnd.1 (hbx ▸ hb))
      rw [hnil]; rfl
    · have hdec : decide (x = y) = false := decide_eq_false hxy
      have hy_xs : y ∈ xs := by
        cases hmem with
        | head => exact absurd rfl hxy
        | tail _ ht => exact ht
      simp only [List.filter_cons, hdec, Bool.false_eq_true, if_false]
      exact filter_eq_singleton_length xs hnd.2 y hy_xs

/-- Over `Fin (2^k) × Fin m`, erasing the first `k` bits via `Prod.snd` has
    exact uniform fiber size `2^k` over every `y : Fin m`. -/
theorem prod_erasure_uniform_fiber (k m : Nat) (y : Fin m) :
    fiberCount (listProd (finList (2 ^ k)) (finList m)) Prod.snd y = 2 ^ k := by
  have hgen : ∀ (as : List (Fin (2 ^ k))),
      fiberCount (listProd as (finList m)) Prod.snd y = as.length := by
    intro as
    induction as with
    | nil => rfl
    | cons a rest ih =>
      simp only [fiberCount, listProd, List.flatMap_cons, List.filter_append,
        List.length_append, List.length_cons] at ih ⊢
      have h1 : ((finList m).map (fun b => (a, b))).filter (fun p => decide (p.snd = y)) =
          ((finList m).filter (fun b => decide (b = y))).map (fun b => (a, b)) := by
        rw [List.filter_map]
        rfl
      rw [h1, List.length_map,
        filter_eq_singleton_length (finList m) (finList_nodup m) y (mem_finList m y), ih]
      omega
  rw [hgen (finList (2 ^ k)), finList_length]

/-- Packed bit-dropping projection `Fin (2^k * m) -> Fin m` taking `x ↦ x % m`. -/
def dropBits (k m : Nat) (hm : 0 < m) (x : Fin (2 ^ k * m)) : Fin m :=
  ⟨x.val % m, Nat.mod_lt x.val hm⟩

/-- Pack `(q, r) : Fin (2^k) × Fin m` into `Fin (2^k * m)`. -/
def packFin (k m : Nat) (q : Fin (2 ^ k)) (r : Fin m) : Fin (2 ^ k * m) :=
  ⟨q.val * m + r.val, by
    have hq : q.val + 1 ≤ 2 ^ k := q.isLt
    have hr : r.val < m := r.isLt
    have hmul : (q.val + 1) * m ≤ 2 ^ k * m := Nat.mul_le_mul_right m hq
    rw [Nat.succ_mul] at hmul
    omega⟩

/-- Unpack `x : Fin (2^k * m)` into `Fin (2^k) × Fin m`. -/
def unpackFin (k m : Nat) (hm : 0 < m) (x : Fin (2 ^ k * m)) : Fin (2 ^ k) × Fin m :=
  (⟨x.val / m, (Nat.div_lt_iff_lt_mul hm).2 x.isLt⟩, ⟨x.val % m, Nat.mod_lt x.val hm⟩)

theorem pack_unpackFin (k m : Nat) (hm : 0 < m) (x : Fin (2 ^ k * m)) :
    packFin k m (unpackFin k m hm x).1 (unpackFin k m hm x).2 = x := by
  apply Fin.ext
  simp only [packFin, unpackFin]
  have hdm := Nat.div_add_mod x.val m
  rw [Nat.mul_comm]
  omega

theorem unpack_packFin (k m : Nat) (hm : 0 < m) (q : Fin (2 ^ k)) (r : Fin m) :
    unpackFin k m hm (packFin k m q r) = (q, r) := by
  have h1 : q.val * m + r.val = r.val + m * q.val := by
    rw [Nat.mul_comm q.val m, Nat.add_comm]
  have hdiv : (q.val * m + r.val) / m = q.val := by
    rw [h1, Nat.add_mul_div_left r.val q.val hm, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  have hmod : (q.val * m + r.val) % m = r.val := by
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

theorem filter_length_bijection {α β : Type} [DecidableEq α] [DecidableEq β]
    (la : List α) (lb : List β) (ha_nd : la.Nodup) (hb_nd : lb.Nodup)
    (ha_mem : ∀ a, a ∈ la) (hb_mem : ∀ b, b ∈ lb)
    (f : α → β) (g : β → α)
    (hgf : ∀ a, g (f a) = a) (hfg : ∀ b, f (g b) = b)
    (pa : α → Bool) (pb : β → Bool) (hp : ∀ a, pa a = pb (f a)) :
    (la.filter pa).length = (lb.filter pb).length := by
  have hfa : ∀ x, x ∈ (la.filter pa).map f → x ∈ lb.filter pb := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    rw [List.mem_filter] at ha ⊢
    exact ⟨hb_mem (f a), by rw [← hp a]; exact ha.2⟩
  have hgb : ∀ y, y ∈ (lb.filter pb).map g → y ∈ la.filter pa := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨b, hb, rfl⟩
    rw [List.mem_filter] at hb ⊢
    refine ⟨ha_mem (g b), ?_⟩
    rw [hp (g b), hfg b]
    exact hb.2
  have hf_inj : ∀ x y, f x = f y → x = y := fun x y h => by
    have := congrArg g h
    rwa [hgf x, hgf y] at this
  have hg_inj : ∀ x y, g x = g y → x = y := fun x y h => by
    have := congrArg f h
    rwa [hfg x, hfg y] at this
  have h1 : (la.filter pa).length ≤ (lb.filter pb).length := by
    have hlen := nodup_length_le_of_subset ((la.filter pa).map f) (lb.filter pb)
      (nodup_map_of_inj hf_inj (nodup_filter pa ha_nd)) hfa
    rwa [List.length_map] at hlen
  have h2 : (lb.filter pb).length ≤ (la.filter pa).length := by
    have hlen := nodup_length_le_of_subset ((lb.filter pb).map g) (la.filter pa)
      (nodup_map_of_inj hg_inj (nodup_filter pb hb_nd)) hgb
    rwa [List.length_map] at hlen
  omega

/-- Packed Landauer uniform fiber theorem: dropping `k` bits via `dropBits` over
    `Fin (2^k * m)` yields an exact `2^k`-to-1 preimage fiber at every `y : Fin m`. -/
theorem fin_erasure_uniform_fiber (k m : Nat) (hm : 0 < m) (y : Fin m) :
    fiberCount (finList (2 ^ k * m)) (dropBits k m hm) y = 2 ^ k := by
  have hbi := filter_length_bijection
    (finList (2 ^ k * m))
    (listProd (finList (2 ^ k)) (finList m))
    (finList_nodup (2 ^ k * m))
    (listProd_nodup (finList_nodup (2 ^ k)) (finList_nodup m))
    (mem_finList (2 ^ k * m))
    (fun p => mem_listProd.mpr ⟨mem_finList (2 ^ k) p.1, mem_finList m p.2⟩)
    (unpackFin k m hm)
    (fun p => packFin k m p.1 p.2)
    (pack_unpackFin k m hm)
    (fun p => unpack_packFin k m hm p.1 p.2)
    (fun x => decide (dropBits k m hm x = y))
    (fun p => decide (p.snd = y))
    (fun x => rfl)
  change ((finList (2 ^ k * m)).filter (fun x => decide (dropBits k m hm x = y))).length = 2 ^ k
  rw [hbi]
  exact prod_erasure_uniform_fiber k m y

/-- General finite pigeonhole obstruction against injectivity when `|lb| < |la|`. -/
theorem erasure_not_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    (la : List α) (lb : List β) (hnd : la.Nodup) (hb : ∀ b, b ∈ lb)
    (hlt : lb.length < la.length) (f : α → β) :
    ¬ (∀ x y, f x = f y → x = y) := by
  intro hinj
  have hsub : ∀ y, y ∈ la.map f → y ∈ lb := fun y _ => hb y
  have hle := nodup_length_le_of_subset (la.map f) lb (nodup_map_of_inj hinj hnd) hsub
  rw [List.length_map] at hle
  omega

/-- Any `k ≥ 1`-bit erasure `Fin (2^k * m) -> Fin m` (for `m ≥ 1`) is non-injective. -/
theorem landauer_k_bit_erasure_not_injective (k m : Nat) (hk : 1 ≤ k) (hm : 0 < m)
    (f : Fin (2 ^ k * m) → Fin m) :
    ¬ (∀ x y, f x = f y → x = y) := by
  have h2 : 2 ≤ 2 ^ k := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simpa using hpow
  have hlt : (finList m).length < (finList (2 ^ k * m)).length := by
    rw [finList_length, finList_length]
    have h2m : 2 * m ≤ 2 ^ k * m := Nat.mul_le_mul_right m h2
    omega
  exact erasure_not_injective (finList (2 ^ k * m)) (finList m)
    (finList_nodup (2 ^ k * m)) (mem_finList m) hlt f

/-- `IMG-09` seed (finite reversible-dilation sink lower bound):
    if `U : Fin (2^k * m) -> Fin m × Sink` is injective and its first projection
    matches `dropBits k m hm` (for `m ≥ 1`), then any complete host list `sinkList`
    of `Sink` has length at least `2^k`. -/
theorem reversible_sink_cardinality_lower_bound {Sink : Type} [DecidableEq Sink]
    (k m : Nat) (hm : 0 < m)
    (sinkList : List Sink) (hsink : ∀ s : Sink, s ∈ sinkList)
    (U : Fin (2 ^ k * m) → Fin m × Sink)
    (hU_inj : ∀ x y, U x = U y → x = y)
    (hU_proj : ∀ x, (U x).1 = dropBits k m hm x) :
    2 ^ k ≤ sinkList.length := by
  let y0 : Fin m := ⟨0, hm⟩
  let fiber : List (Fin (2 ^ k * m)) :=
    (finList (2 ^ k * m)).filter (fun x => decide (dropBits k m hm x = y0))
  have hfiber_len : fiber.length = 2 ^ k := fin_erasure_uniform_fiber k m hm y0
  have hfiber_nd : fiber.Nodup := nodup_filter _ (finList_nodup (2 ^ k * m))
  have hsnd_inj_on_fiber : ∀ x₁ x₂, x₁ ∈ fiber → x₂ ∈ fiber →
      (U x₁).2 = (U x₂).2 → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ hsnd
    rw [List.mem_filter] at hx₁ hx₂
    have heq1 : (U x₁).1 = y0 := by rw [hU_proj x₁]; exact of_decide_eq_true hx₁.2
    have heq2 : (U x₂).1 = y0 := by rw [hU_proj x₂]; exact of_decide_eq_true hx₂.2
    have hpair : U x₁ = U x₂ := Prod.ext (heq1.trans heq2.symm) hsnd
    exact hU_inj x₁ x₂ hpair
  have hmap_nd : ∀ (l : List (Fin (2 ^ k * m))), l.Nodup →
      (∀ x₁ x₂, x₁ ∈ l → x₂ ∈ l → (U x₁).2 = (U x₂).2 → x₁ = x₂) →
      (l.map (fun x => (U x).2)).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; exact List.nodup_nil
    | cons a rest ih =>
      intro hnd hloc
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun x₁ x₂ hx₁ hx₂ heq =>
        hloc x₁ x₂ (List.Mem.tail _ hx₁) (List.Mem.tail _ hx₂) heq)⟩
      intro hm_map
      rw [List.mem_map] at hm_map
      rcases hm_map with ⟨b, hb, hba⟩
      have hab : b = a := hloc b a (List.Mem.tail _ hb) (List.Mem.head _) hba
      exact hnd.1 (hab ▸ hb)
  have hle := nodup_length_le_of_subset
    (fiber.map (fun x => (U x).2)) sinkList
    (hmap_nd fiber hfiber_nd hsnd_inj_on_fiber)
    (fun s _ => hsink s)
  rw [List.length_map, hfiber_len] at hle
  exact hle

/-- Specialized `Fin s` corollary of `reversible_sink_cardinality_lower_bound`:
    reversible dilation of `k`-bit erasure requires `2^k ≤ s` sink states. -/
theorem reversible_fin_sink_lower_bound (k m s : Nat) (hm : 0 < m)
    (U : Fin (2 ^ k * m) → Fin m × Fin s)
    (hU_inj : ∀ x y, U x = U y → x = y)
    (hU_proj : ∀ x, (U x).1 = dropBits k m hm x) :
    2 ^ k ≤ s := by
  have hle := reversible_sink_cardinality_lower_bound k m hm
    (finList s) (mem_finList s) U hU_inj hU_proj
  rwa [finList_length] at hle

/-! ### General Exact Sink-Cardinality Theorem (`min_sink = max_b |f⁻¹(b)|`) -/

/-- Maximum element of a list of natural numbers (`0` on empty list). -/
def maxNatList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxNatList xs)

theorem le_maxNatList : ∀ (l : List Nat) (a : Nat), a ∈ l → a ≤ maxNatList l
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    cases h with
    | head => exact Nat.le_max_left x (maxNatList xs)
    | tail _ ht =>
      exact Nat.le_trans (le_maxNatList xs a ht) (Nat.le_max_right x (maxNatList xs))

theorem maxNatList_le : ∀ (l : List Nat) (M : Nat), (∀ a, a ∈ l → a ≤ M) → maxNatList l ≤ M
  | [], _, _ => Nat.zero_le _
  | x :: xs, M, hall => by
    have hx : x ≤ M := hall x (List.Mem.head _)
    have hxs : maxNatList xs ≤ M := maxNatList_le xs M (fun a ha => hall a (List.Mem.tail _ ha))
    exact Nat.max_le.mpr ⟨hx, hxs⟩

/-- Maximum fiber cardinality `max_b |f⁻¹(b)|` for a finite report map `f : Fin n → Fin m`. -/
def maxFiber (n m : Nat) (f : Fin n → Fin m) : Nat :=
  maxNatList ((finList m).map (fiberCount (finList n) f))

theorem fiberCount_le_maxFiber (n m : Nat) (f : Fin n → Fin m) (b : Fin m) :
    fiberCount (finList n) f b ≤ maxFiber n m f :=
  le_maxNatList _ _ (List.mem_map.mpr ⟨b, mem_finList m b, rfl⟩)

/-- Within-fiber rank of `x : Fin n`: count of elements `y` in the same fiber with `y.val < x.val`. -/
def fiberRank (n m : Nat) (f : Fin n → Fin m) (x : Fin n) : Nat :=
  ((finList n).filter (fun y => decide (f y = f x) && decide (y.val < x.val))).length

theorem fiberRank_lt_fiberCount (n m : Nat) (f : Fin n → Fin m) (x : Fin n) :
    fiberRank n m f x < fiberCount (finList n) f (f x) := by
  let sub := (finList n).filter (fun y => decide (f y = f x) && decide (y.val < x.val))
  let full := (finList n).filter (fun y => decide (f y = f x))
  have hx_not_sub : x ∉ sub := by
    intro hm
    rw [List.mem_filter] at hm
    have hlt : x.val < x.val := of_decide_eq_true (Bool.and_eq_true_iff.mp hm.2).2
    exact Nat.lt_irrefl x.val hlt
  have hnd : (x :: sub).Nodup :=
    List.nodup_cons.mpr ⟨hx_not_sub, nodup_filter _ (finList_nodup n)⟩
  have hsub : ∀ y, y ∈ x :: sub → y ∈ full := by
    intro y hy
    cases hy with
    | head =>
      exact List.mem_filter.mpr ⟨mem_finList n x, decide_eq_true rfl⟩
    | tail _ hys =>
      have hys' : y ∈ sub := hys
      rw [List.mem_filter] at hys'
      exact List.mem_filter.mpr ⟨hys'.1, (Bool.and_eq_true_iff.mp hys'.2).1⟩
  have hle := nodup_length_le_of_subset (x :: sub) full hnd hsub
  rw [List.length_cons] at hle
  exact hle

theorem fiberRank_lt_of_same_fiber_lt (n m : Nat) (f : Fin n → Fin m)
    {x₁ x₂ : Fin n} (hf : f x₁ = f x₂) (hlt : x₁.val < x₂.val) :
    fiberRank n m f x₁ < fiberRank n m f x₂ := by
  let sub1 := (finList n).filter (fun y => decide (f y = f x₁) && decide (y.val < x₁.val))
  let sub2 := (finList n).filter (fun y => decide (f y = f x₂) && decide (y.val < x₂.val))
  have hx1_not_sub1 : x₁ ∉ sub1 := by
    intro hm
    rw [List.mem_filter] at hm
    have hself : x₁.val < x₁.val := of_decide_eq_true (Bool.and_eq_true_iff.mp hm.2).2
    exact Nat.lt_irrefl x₁.val hself
  have hnd : (x₁ :: sub1).Nodup :=
    List.nodup_cons.mpr ⟨hx1_not_sub1, nodup_filter _ (finList_nodup n)⟩
  have hsub : ∀ y, y ∈ x₁ :: sub1 → y ∈ sub2 := by
    intro y hy
    cases hy with
    | head =>
      exact List.mem_filter.mpr ⟨mem_finList n x₁,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hf, decide_eq_true hlt⟩⟩
    | tail _ hys =>
      have hys' : y ∈ sub1 := hys
      rw [List.mem_filter] at hys'
      have hcond := Bool.and_eq_true_iff.mp hys'.2
      have hfy : f y = f x₂ := (of_decide_eq_true hcond.1).trans hf
      have hylt : y.val < x₂.val := Nat.lt_trans (of_decide_eq_true hcond.2) hlt
      exact List.mem_filter.mpr ⟨hys'.1,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hfy, decide_eq_true hylt⟩⟩
  have hle := nodup_length_le_of_subset (x₁ :: sub1) sub2 hnd hsub
  rw [List.length_cons] at hle
  exact hle

/-- Constructive minimum-sink injective dilation `Fin n → Fin m × Fin (maxFiber n m f)`
    assigning each element its within-fiber rank as residual sink state. -/
def minSinkDilation (n m : Nat) (f : Fin n → Fin m) (x : Fin n) :
    Fin m × Fin (maxFiber n m f) :=
  (f x, ⟨fiberRank n m f x,
    Nat.lt_of_lt_of_le (fiberRank_lt_fiberCount n m f x) (fiberCount_le_maxFiber n m f (f x))⟩)

theorem minSinkDilation_injective (n m : Nat) (f : Fin n → Fin m) :
    ∀ x₁ x₂ : Fin n, minSinkDilation n m f x₁ = minSinkDilation n m f x₂ → x₁ = x₂ := by
  intro x₁ x₂ h
  have hf : f x₁ = f x₂ := congrArg Prod.fst h
  have hr : fiberRank n m f x₁ = fiberRank n m f x₂ := congrArg (fun p => p.2.val) h
  rcases Nat.lt_trichotomy x₁.val x₂.val with hlt | heq | hgt
  · have hrl := fiberRank_lt_of_same_fiber_lt n m f hf hlt
    rw [hr] at hrl
    exact False.elim (Nat.lt_irrefl _ hrl)
  · exact Fin.ext heq
  · have hrl := fiberRank_lt_of_same_fiber_lt n m f hf.symm hgt
    rw [hr] at hrl
    exact False.elim (Nat.lt_irrefl _ hrl)

/-- General fiber lower bound: any injective dilation of `f : Fin n → Fin m` into
    `Fin m × Fin s` requires `|f⁻¹(b)| ≤ s` for every `b : Fin m`. -/
theorem general_reversible_sink_fiber_lower_bound (n m s : Nat) (f : Fin n → Fin m)
    (U : Fin n → Fin m × Fin s)
    (hU_inj : ∀ x y, U x = U y → x = y)
    (hU_proj : ∀ x, (U x).1 = f x)
    (b : Fin m) :
    fiberCount (finList n) f b ≤ s := by
  let fiber : List (Fin n) := (finList n).filter (fun x => decide (f x = b))
  have hfiber_nd : fiber.Nodup := nodup_filter _ (finList_nodup n)
  have hsnd_inj : ∀ x₁ x₂, x₁ ∈ fiber → x₂ ∈ fiber → (U x₁).2 = (U x₂).2 → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ hsnd
    rw [List.mem_filter] at hx₁ hx₂
    have h1 : (U x₁).1 = b := by rw [hU_proj x₁]; exact of_decide_eq_true hx₁.2
    have h2 : (U x₂).1 = b := by rw [hU_proj x₂]; exact of_decide_eq_true hx₂.2
    exact hU_inj x₁ x₂ (Prod.ext (h1.trans h2.symm) hsnd)
  have hmap_nd : ∀ (l : List (Fin n)), l.Nodup →
      (∀ x₁ x₂, x₁ ∈ l → x₂ ∈ l → (U x₁).2 = (U x₂).2 → x₁ = x₂) →
      (l.map (fun x => (U x).2)).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; exact List.nodup_nil
    | cons a rest ih =>
      intro hnd hloc
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun x₁ x₂ hx₁ hx₂ heq =>
        hloc x₁ x₂ (List.Mem.tail _ hx₁) (List.Mem.tail _ hx₂) heq)⟩
      intro hm_map
      rw [List.mem_map] at hm_map
      rcases hm_map with ⟨c, hc, hca⟩
      have hac : c = a := hloc c a (List.Mem.tail _ hc) (List.Mem.head _) hca
      exact hnd.1 (hac ▸ hc)
  have hle := nodup_length_le_of_subset
    (fiber.map (fun x => (U x).2)) (finList s)
    (hmap_nd fiber hfiber_nd hsnd_inj)
    (fun y _ => mem_finList s y)
  rw [List.length_map, finList_length] at hle
  exact hle

/-- **Exact Minimum Sink Cardinality Theorem:** For any finite report map
    `f : Fin n → Fin m`, the minimum sink cardinality admitting an injective
    dilation `U : Fin n → Fin m × Fin s` with `(U x).1 = f x` is exactly
    `maxFiber n m f = max_b |f⁻¹(b)|` (matching lower bound and constructive
    upper-bound realization `minSinkDilation`). -/
theorem general_reversible_sink_exact_min (n m : Nat) (f : Fin n → Fin m) :
    (∀ (s : Nat) (U : Fin n → Fin m × Fin s),
      (∀ x y, U x = U y → x = y) → (∀ x, (U x).1 = f x) → maxFiber n m f ≤ s) ∧
    (∃ U : Fin n → Fin m × Fin (maxFiber n m f),
      (∀ x y, U x = U y → x = y) ∧ (∀ x, (U x).1 = f x)) := by
  refine ⟨?_, ⟨minSinkDilation n m f, minSinkDilation_injective n m f, fun _ => rfl⟩⟩
  intro s U hU_inj hU_proj
  apply maxNatList_le
  intro a ha
  rw [List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  exact general_reversible_sink_fiber_lower_bound n m s f U hU_inj hU_proj b

end FromU0ToComputation.CombinatorAndReversibleBasis
