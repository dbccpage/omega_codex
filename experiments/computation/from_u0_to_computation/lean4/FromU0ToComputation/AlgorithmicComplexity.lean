/-
Copyright (c) 2026 Omega Codex. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omega Codex Contributors
-/

set_option autoImplicit false

/-!
# Algorithmic Information Theory: Prefix Machines, Invariance, Kraft & Incompressibility

Mechanizes self-delimiting Kolmogorov complexity `K_M(x)` without `Classical.choice`:
1. `PrefixMachine` with computable `isPrefix` (`Bool`) and prefix-free halting domain.
2. Constructive **Invariance Theorem** via both unary tag (`univMachine`, `e + 1`
   overhead) and binary tag (`pairMachine`, `1`-bit overhead).
3. Choice-free **Incompressibility Counting Theorem**:
   - Local choice-free `nodup_length_le_of_subset`, `bitLists`, `allWordsLt`.
   - Computable `Bool` compressibility predicate `isCompressible` avoiding
     `Classical.propDecidable`.
   - `(compressedStrings M n (n - k)).length < 2 ^ (n - k)` and constructive
     witness `exists_incompressible_string`.
4. **Kraft Inequality Bridge** for `PrefixMachine`:
   - `prefixMachine_kraft`: `kraftSum L ps ≤ 2 ^ L` for any `Nodup` list of
     halting programs of length `≤ L`, yielding `ps.length ≤ 2 ^ L` and strict
     `ps.length < 2 ^ L` when any halting program has length `< L`.
5. Explicit zero-axiom `decide` prefix-code fixtures (`constPrefixMachine`,
   `threeCodePrefixMachine`, `unaryLenPrefixMachine`).

Epistemic scope fence: `univMachine` models simulation relative to an indexed
family `fam : Nat → PrefixMachine`; this module does not embed `Partrec` or
formalize Chaitin's halting probability `Omega` as a real number.

Anchors in the root estate: `Computation.SourceCoding` (`DER-184`),
`Computation.CircuitCounting` (`DER-185`), `Computation.BinaryCoding`, and
`Computation.CostModelIndependence` (`DER-44981`).

Core Lean 4.33.0 only; zero Mathlib; axioms subset of `[propext, Quot.sound]`.
-/

namespace FromU0ToComputation.AlgorithmicComplexity

abbrev Word := List Bool

/-! ## 1. Computable Prefix Relation and `PrefixMachine` -/

/-- Computable Boolean prefix test avoiding `Classical.propDecidable`. -/
def isPrefix : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefix as bs

theorem isPrefix_refl (w : Word) : isPrefix w w = true := by
  induction w with
  | nil => rfl
  | cons b rest ih => simp [isPrefix, ih]

theorem isPrefix_append (a b : Word) : isPrefix a (a ++ b) = true := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [isPrefix, ih]

theorem isPrefix_eq_of_length_eq :
    ∀ {a b : Word}, isPrefix a b = true → a.length = b.length → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, hlen => by cases hlen
  | _ :: _, [], hpre, _ => by cases hpre
  | x :: xs, y :: ys, hpre, hlen => by
    simp only [isPrefix, Bool.and_eq_true, beq_iff_eq] at hpre
    have htail := isPrefix_eq_of_length_eq hpre.2 (Nat.succ.inj hlen)
    rw [hpre.1, htail]

theorem isPrefix_iff_listPrefix : ∀ (a b : Word), isPrefix a b = true ↔ a <+: b
  | [], b => ⟨fun _ => List.nil_prefix, fun _ => rfl⟩
  | _ :: _, [] => ⟨fun h => by simp [isPrefix] at h, fun h => by
      rcases h with ⟨t, ht⟩; exact nomatch ht⟩
  | x :: xs, y :: ys => by
    simp only [isPrefix, Bool.and_eq_true, beq_iff_eq, List.cons_prefix_cons]
    rw [isPrefix_iff_listPrefix xs ys]

/-- Self-delimiting machine: no halting program is a proper prefix of another. -/
structure PrefixMachine where
  eval : Word → Option Word
  prefix_free : ∀ p q x y, eval p = some x → eval q = some y → isPrefix p q = true → p = q

/-- Choice-free complexity upper bound `K_M(x) ≤ n`. -/
def KLe (M : PrefixMachine) (x : Word) (n : Nat) : Prop :=
  ∃ p : Word, p.length ≤ n ∧ M.eval p = some x

/-- Choice-free strict complexity upper bound `K_M(x) < n`. -/
def KLt (M : PrefixMachine) (x : Word) (n : Nat) : Prop :=
  ∃ p : Word, p.length < n ∧ M.eval p = some x

/-! ## 2. Constructive Invariance Theorem (`univMachine` and `pairMachine`) -/

/-- Unary self-delimiting tag splitter: `0^e 1 p ↦ some (e, p)`. -/
def splitUnary : Word → Option (Nat × Word)
  | [] => none
  | true :: rest => some (0, rest)
  | false :: rest => (splitUnary rest).map (fun pr => (pr.1 + 1, pr.2))

theorem splitUnary_tag (e : Nat) (p : Word) :
    splitUnary (List.replicate e false ++ true :: p) = some (e, p) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [List.replicate_succ, List.cons_append, splitUnary, ih, Option.map_some]

theorem splitUnary_reconstruct :
    ∀ {w : Word} {e : Nat} {p : Word},
      splitUnary w = some (e, p) → w = List.replicate e false ++ true :: p
  | [], _, _, h => by simp [splitUnary] at h
  | true :: rest, e, p, h => by
    simp only [splitUnary] at h
    injection h with hpr
    have he : e = 0 := (Prod.mk.inj hpr).1.symm
    have hp : p = rest := (Prod.mk.inj hpr).2.symm
    subst he hp
    rfl
  | false :: rest, e, p, h => by
    simp only [splitUnary] at h
    cases hs : splitUnary rest with
    | none => rw [hs] at h; cases h
    | some pr =>
      rw [hs, Option.map_some] at h
      injection h with hpr
      have he : e = pr.1 + 1 := (Prod.mk.inj hpr).1.symm
      have hp : p = pr.2 := (Prod.mk.inj hpr).2.symm
      subst he hp
      have ih := splitUnary_reconstruct hs
      rw [ih, List.replicate_succ, List.cons_append]

theorem splitUnary_prefix :
    ∀ {w₁ w₂ : Word} {e₁ e₂ : Nat} {p₁ p₂ : Word},
      splitUnary w₁ = some (e₁, p₁) →
      splitUnary w₂ = some (e₂, p₂) →
      isPrefix w₁ w₂ = true →
      e₁ = e₂ ∧ isPrefix p₁ p₂ = true
  | [], _, _, _, _, _, h1, _, _ => by simp [splitUnary] at h1
  | _ :: _, [], _, _, _, _, _, h2, _ => by simp [splitUnary] at h2
  | true :: r1, true :: r2, e1, e2, p1, p2, h1, h2, hpre => by
    simp only [splitUnary] at h1 h2
    simp only [isPrefix, Bool.and_eq_true, beq_iff_eq] at hpre
    injection h1 with hp1
    injection h2 with hp2
    have he1 : e1 = 0 := (Prod.mk.inj hp1).1.symm
    have hr1 : p1 = r1 := (Prod.mk.inj hp1).2.symm
    have he2 : e2 = 0 := (Prod.mk.inj hp2).1.symm
    have hr2 : p2 = r2 := (Prod.mk.inj hp2).2.symm
    subst he1 hr1 he2 hr2
    exact ⟨rfl, hpre.2⟩
  | true :: _, false :: _, _, _, _, _, _, _, hpre => by
    simp [isPrefix] at hpre
  | false :: _, true :: _, _, _, _, _, _, _, hpre => by
    simp [isPrefix] at hpre
  | false :: r1, false :: r2, e1, e2, p1, p2, h1, h2, hpre => by
    simp only [splitUnary] at h1 h2
    simp only [isPrefix, Bool.and_eq_true, beq_iff_eq] at hpre
    cases hs1 : splitUnary r1 with
    | none => rw [hs1] at h1; cases h1
    | some pr1 =>
      cases hs2 : splitUnary r2 with
      | none => rw [hs2] at h2; cases h2
      | some pr2 =>
        rw [hs1, Option.map_some] at h1
        rw [hs2, Option.map_some] at h2
        injection h1 with hpr1
        injection h2 with hpr2
        have ih := splitUnary_prefix hs1 hs2 hpre.2
        have he : e1 = e2 := by
          have := (Prod.mk.inj hpr1).1
          have := (Prod.mk.inj hpr2).1
          omega
        have hp1 : p1 = pr1.2 := (Prod.mk.inj hpr1).2.symm
        have hp2 : p2 = pr2.2 := (Prod.mk.inj hpr2).2.symm
        subst hp1 hp2
        exact ⟨he, ih.2⟩

/-- Indexed prefix-free simulator `univMachine fam` decoding `0^e 1 p ↦ (fam e).eval p`. -/
def univMachine (fam : Nat → PrefixMachine) : PrefixMachine where
  eval w := match splitUnary w with
    | none => none
    | some (e, p) => (fam e).eval p
  prefix_free w₁ w₂ x y hw1 hw2 hpre := by
    cases hs1 : splitUnary w₁ with
    | none => rw [hs1] at hw1; cases hw1
    | some pr1 =>
      cases hs2 : splitUnary w₂ with
      | none => rw [hs2] at hw2; cases hw2
      | some pr2 =>
        rw [hs1] at hw1
        rw [hs2] at hw2
        dsimp only at hw1 hw2
        have hsp := splitUnary_prefix hs1 hs2 hpre
        have he : pr1.1 = pr2.1 := hsp.1
        rw [← he] at hw2
        have hp : pr1.2 = pr2.2 := (fam pr1.1).prefix_free pr1.2 pr2.2 x y hw1 hw2 hsp.2
        rw [splitUnary_reconstruct hs1, splitUnary_reconstruct hs2, he, hp]

/-- Constructive Invariance Theorem: `K_U(x) ≤ K_{fam e}(x) + (e + 1)`. -/
theorem invariance_theorem (fam : Nat → PrefixMachine) (e : Nat) (x : Word) (n : Nat) :
    KLe (fam e) x n → KLe (univMachine fam) x (n + (e + 1)) := by
  rintro ⟨p, hlen, heval⟩
  refine ⟨List.replicate e false ++ true :: p, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, List.length_cons]
    omega
  · simp only [univMachine, splitUnary_tag]
    exact heval

/-- 1-bit binary-tag pairing of two `PrefixMachine`s. -/
def pairMachine (M₀ M₁ : PrefixMachine) : PrefixMachine where
  eval
    | [] => none
    | false :: p => M₀.eval p
    | true :: p => M₁.eval p
  prefix_free w₁ w₂ x y hw1 hw2 hpre := by
    cases w₁ with
    | nil => simp at hw1
    | cons b1 r1 =>
      cases w₂ with
      | nil => simp at hw2
      | cons b2 r2 =>
        simp only [isPrefix, Bool.and_eq_true, beq_iff_eq] at hpre
        cases b1 <;> cases b2
        · simp at hw1 hw2; exact congrArg (false :: ·) (M₀.prefix_free r1 r2 x y hw1 hw2 hpre.2)
        · exact Bool.noConfusion hpre.1
        · exact Bool.noConfusion hpre.1
        · simp at hw1 hw2; exact congrArg (true :: ·) (M₁.prefix_free r1 r2 x y hw1 hw2 hpre.2)

theorem invariance_pair_left (M₀ M₁ : PrefixMachine) (x : Word) (n : Nat) :
    KLe M₀ x n → KLe (pairMachine M₀ M₁) x (n + 1) := by
  rintro ⟨p, hlen, heval⟩
  exact ⟨false :: p, by simp; omega, heval⟩

theorem invariance_pair_right (M₀ M₁ : PrefixMachine) (x : Word) (n : Nat) :
    KLe M₁ x n → KLe (pairMachine M₀ M₁) x (n + 1) := by
  rintro ⟨p, hlen, heval⟩
  exact ⟨true :: p, by simp; omega, heval⟩

/-! ## 3. Choice-Free Pigeonhole & Incompressibility Counting Theorem -/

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
    · simp only [List.filter_cons, hx, Bool.false_eq_true, if_false]; exact ih
    · simp only [List.filter_cons, hx, if_true, List.nodup_cons]
      refine ⟨fun hm => ?_, ih⟩
      rw [List.mem_filter] at hm
      exact h.1 hm.1

theorem filter_compl_sum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x
    · simp only [List.filter_cons, hx, Bool.not_false, Bool.false_eq_true, if_false,
        if_true, List.length_cons]
      omega
    · simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, if_true,
        if_false, List.length_cons]
      omega

def bitLists : Nat → List Word
  | 0 => [[]]
  | k + 1 => (bitLists k).map (false :: ·) ++ (bitLists k).map (true :: ·)

theorem length_bitLists : ∀ k, (bitLists k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [bitLists, List.length_append, List.length_map, length_bitLists k]
    rw [Nat.pow_succ]; omega

private theorem mem_map_cons_iff (c b : Bool) (l : Word) (L : List Word) :
    b :: l ∈ L.map (c :: ·) ↔ b = c ∧ l ∈ L := by
  rw [List.mem_map]
  constructor
  · rintro ⟨u, hu, he⟩
    injection he with h1 h2
    exact ⟨h1.symm, h2 ▸ hu⟩
  · rintro ⟨rfl, hl⟩
    exact ⟨l, hl, rfl⟩

private theorem nil_not_mem_map_cons (c : Bool) (L : List Word) : [] ∉ L.map (c :: ·) := by
  intro h
  rw [List.mem_map] at h
  rcases h with ⟨_, _, he⟩
  exact nomatch he

theorem mem_bitLists : ∀ (k : Nat) (l : Word), l ∈ bitLists k ↔ l.length = k
  | 0, l => by
    cases l with
    | nil => exact ⟨fun _ => rfl, fun _ => List.Mem.head _⟩
    | cons _ _ =>
      refine ⟨fun h => ?_, fun h => nomatch h⟩
      cases h with
      | tail _ h => exact nomatch h
  | k + 1, l => by
    cases l with
    | nil =>
      refine ⟨fun h => ?_, fun h => nomatch h⟩
      rcases List.mem_append.1 h with h | h <;> exact absurd h (nil_not_mem_map_cons _ _)
    | cons b l =>
      simp only [bitLists, List.length_cons]
      rw [List.mem_append, mem_map_cons_iff, mem_map_cons_iff, mem_bitLists k l]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> rw [h]
      · intro h
        have h' : l.length = k := by omega
        cases b
        · exact Or.inl ⟨rfl, h'⟩
        · exact Or.inr ⟨rfl, h'⟩

private theorem nodup_map_cons (b : Bool) (L : List Word) (h : L.Nodup) :
    (L.map (b :: ·)).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨y, hy, hyx⟩
    injection hyx with _ hyx
    exact h.1 (hyx ▸ hy)

theorem nodup_bitLists : ∀ k, (bitLists k).Nodup
  | 0 => List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩
  | k + 1 => by
    simp only [bitLists]
    rw [List.nodup_append]
    refine ⟨nodup_map_cons false _ (nodup_bitLists k),
      nodup_map_cons true _ (nodup_bitLists k), ?_⟩
    intro x hx y hy hxy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨u, _, rfl⟩
    rcases hy with ⟨v, _, rfl⟩
    injection hxy with h _
    exact Bool.noConfusion h

/-- All binary words of length strictly less than `m`. -/
def allWordsLt : Nat → List Word
  | 0 => []
  | m + 1 => allWordsLt m ++ bitLists m

theorem length_allWordsLt : ∀ m : Nat, (allWordsLt m).length = 2 ^ m - 1
  | 0 => rfl
  | m + 1 => by
    simp only [allWordsLt, List.length_append, length_allWordsLt m, length_bitLists m]
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    rw [Nat.pow_succ]
    omega

theorem mem_allWordsLt : ∀ (m : Nat) (p : Word), p ∈ allWordsLt m ↔ p.length < m
  | 0, p => by
    simp only [allWordsLt]
    exact Iff.intro (fun h => by cases h) (fun h => False.elim (Nat.not_lt_zero p.length h))
  | m + 1, p => by
    simp only [allWordsLt, List.mem_append, mem_allWordsLt m p, mem_bitLists m p]
    constructor
    · rintro (hlt | heq)
      · exact Nat.lt_succ_of_lt hlt
      · rw [heq]; exact Nat.lt_succ_self m
    · intro hlt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2

theorem length_filterMap_le {α β : Type} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := length_filterMap_le f xs
    cases h : f x <;> simp only [List.filterMap_cons, h, List.length_cons] <;> omega

/-- Computable Boolean compressibility test: `x` has a program in `M` of length `< m`. -/
def isCompressible (M : PrefixMachine) (m : Nat) (x : Word) : Bool :=
  (allWordsLt m).any (fun p => M.eval p == some x)

theorem isCompressible_iff (M : PrefixMachine) (m : Nat) (x : Word) :
    isCompressible M m x = true ↔ KLt M x m := by
  simp only [isCompressible, List.any_eq_true, beq_iff_eq, mem_allWordsLt]
  constructor
  · rintro ⟨p, hp, hev⟩; exact ⟨p, hp, hev⟩
  · rintro ⟨p, hp, hev⟩; exact ⟨p, hp, hev⟩

def compressedStrings (M : PrefixMachine) (n m : Nat) : List Word :=
  (bitLists n).filter (isCompressible M m)

def incompressibleStrings (M : PrefixMachine) (n m : Nat) : List Word :=
  (bitLists n).filter (fun x => !(isCompressible M m x))

theorem compressedStrings_length_le (M : PrefixMachine) (n m : Nat) :
    (compressedStrings M n m).length ≤ 2 ^ m - 1 := by
  have hnd : (compressedStrings M n m).Nodup :=
    nodup_filter _ (nodup_bitLists n)
  have hsub : ∀ x, x ∈ compressedStrings M n m → x ∈ (allWordsLt m).filterMap M.eval := by
    intro x hx
    rw [compressedStrings, List.mem_filter] at hx
    rcases (isCompressible_iff M m x).1 hx.2 with ⟨p, hlen, hev⟩
    rw [List.mem_filterMap]
    exact ⟨p, (mem_allWordsLt m p).2 hlen, hev⟩
  have hle := nodup_length_le_of_subset _ _ hnd hsub
  have hfm := length_filterMap_le M.eval (allWordsLt m)
  rw [length_allWordsLt m] at hfm
  omega

theorem compressedStrings_length_lt (M : PrefixMachine) (n m : Nat) :
    (compressedStrings M n m).length < 2 ^ m := by
  have hle := compressedStrings_length_le M n m
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  omega

/-- Choice-free Incompressibility Counting Theorem:
    fewer than `2^(n - k)` length-`n` strings compress below `n - k`, and at least
    `2^n - (2^(n - k) - 1)` strings of length `n` are incompressible below `n - k`. -/
theorem incompressibility_counting (M : PrefixMachine) (n k : Nat) :
    (compressedStrings M n (n - k)).length < 2 ^ (n - k) ∧
    2 ^ n - (2 ^ (n - k) - 1) ≤ (incompressibleStrings M n (n - k)).length := by
  refine ⟨compressedStrings_length_lt M n (n - k), ?_⟩
  have hsum := filter_compl_sum (bitLists n) (isCompressible M (n - k))
  rw [length_bitLists n] at hsum
  have hle := compressedStrings_length_le M n (n - k)
  change (compressedStrings M n (n - k)).length +
    (incompressibleStrings M n (n - k)).length = 2 ^ n at hsum
  omega

/-- Constructive witness of an incompressible length-`n` string for any `M`, `n`, `k`. -/
theorem exists_incompressible_string (M : PrefixMachine) (n k : Nat) :
    ∃ x : Word, x.length = n ∧ ¬ KLt M x (n - k) := by
  have hcnt := incompressibility_counting M n k
  have hpow_le : 2 ^ (n - k) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n k)
  have hpos_pow : 0 < 2 ^ (n - k) := Nat.two_pow_pos (n - k)
  have hnonempty : 0 < (incompressibleStrings M n (n - k)).length := by omega
  cases hin : incompressibleStrings M n (n - k) with
  | nil => rw [hin] at hnonempty; simp at hnonempty
  | cons x rest =>
    have hx_mem : x ∈ incompressibleStrings M n (n - k) := by
      rw [hin]; exact List.Mem.head _
    rw [incompressibleStrings, List.mem_filter, mem_bitLists] at hx_mem
    refine ⟨x, hx_mem.1, ?_⟩
    intro hklt
    have hcomp : isCompressible M (n - k) x = true := (isCompressible_iff M (n - k) x).2 hklt
    have hnot : (!(isCompressible M (n - k) x)) = true := hx_mem.2
    rw [hcomp] at hnot
    exact Bool.noConfusion hnot

theorem exists_incompressible_at_full_length (M : PrefixMachine) (n : Nat) :
    ∃ x : Word, x.length = n ∧ ∀ p : Word, p.length < n → M.eval p ≠ some x := by
  rcases exists_incompressible_string M n 0 with ⟨x, hlen, hnot⟩
  refine ⟨x, hlen, fun p hp hev => ?_⟩
  apply hnot
  exact ⟨p, by omega, hev⟩

/-! ## 4. Kraft Inequality Bridge for `PrefixMachine` -/

def PrefixFree (C : List Word) : Prop :=
  C.Pairwise (fun a b => ¬ a <+: b ∧ ¬ b <+: a)

def lsum : List Nat → Nat
  | [] => 0
  | x :: xs => x + lsum xs

def kraftL (L : Nat) (ls : List Nat) : Nat :=
  lsum (ls.map (fun l => 2 ^ (L - l)))

def kraftSum (L : Nat) (C : List Word) : Nat :=
  kraftL L (C.map List.length)

def branch (b : Bool) : List Word → List Word
  | [] => []
  | [] :: C => branch b C
  | (x :: t) :: C => if x = b then t :: branch b C else branch b C

theorem mem_branch {b : Bool} {t : Word} :
    ∀ {C : List Word}, t ∈ branch b C ↔ (b :: t) ∈ C
  | [] => by simp [branch]
  | [] :: C => by
    have ih := mem_branch (b := b) (t := t) (C := C)
    simp [branch, ih]
  | (x :: u) :: C => by
    have ih := mem_branch (b := b) (t := t) (C := C)
    by_cases h : x = b
    · subst h; simp [branch, ih]
    · have h' : ¬ b = x := fun e => h e.symm
      simp [branch, h, h', ih]

theorem prefixFree_branch (b : Bool) {C : List Word} (h : PrefixFree C) :
    PrefixFree (branch b C) := by
  unfold PrefixFree at h ⊢
  induction C with
  | nil => exact List.Pairwise.nil
  | cons c C ih =>
    have hC := List.pairwise_cons.1 h
    cases c with
    | nil => exact ih hC.2
    | cons x u =>
      by_cases hx : x = b
      · subst hx
        simp only [branch, if_true]
        refine List.pairwise_cons.2 ⟨fun t ht => ?_, ih hC.2⟩
        have := hC.1 _ (mem_branch.1 ht)
        simp only [List.cons_prefix_cons, true_and] at this
        exact this
      · simp only [branch, hx, if_false]
        exact ih hC.2

theorem prefixFree_nil_mem {C : List Word} (h : PrefixFree C) (hm : [] ∈ C) :
    C = [[]] := by
  unfold PrefixFree at h
  cases C with
  | nil => cases hm
  | cons c C =>
    have hC := List.pairwise_cons.1 h
    cases C with
    | nil =>
      rcases List.mem_cons.1 hm with e | e
      · rw [← e]
      · cases e
    | cons d D =>
      exfalso
      cases c with
      | nil => exact (hC.1 d List.mem_cons_self).1 List.nil_prefix
      | cons x u =>
        rcases List.mem_cons.1 hm with e | e
        · cases e
        · exact (hC.1 [] e).2 List.nil_prefix

theorem kraftSum_split (L : Nat) : ∀ (C : List Word), [] ∉ C →
    kraftSum (L + 1) C = kraftSum L (branch false C) + kraftSum L (branch true C)
  | [], _ => rfl
  | [] :: _, h => absurd List.mem_cons_self h
  | (x :: t) :: C, h => by
    have ih := kraftSum_split L C (fun hm => h (List.mem_cons_of_mem _ hm))
    have e : L + 1 - (t.length + 1) = L - t.length := by omega
    cases x
    · show 2 ^ (L + 1 - (t.length + 1)) + kraftSum (L + 1) C =
        (2 ^ (L - t.length) + kraftSum L (branch false C)) + kraftSum L (branch true C)
      rw [e, ih]; omega
    · show 2 ^ (L + 1 - (t.length + 1)) + kraftSum (L + 1) C =
        kraftSum L (branch false C) + (2 ^ (L - t.length) + kraftSum L (branch true C))
      rw [e, ih]; omega

theorem kraft : ∀ (L : Nat) (C : List Word), PrefixFree C → (∀ c ∈ C, c.length ≤ L) →
    kraftSum L C ≤ 2 ^ L := by
  intro L
  induction L with
  | zero =>
    intro C hpf hlen
    by_cases hm : [] ∈ C
    · rw [prefixFree_nil_mem hpf hm]; decide
    · cases C with
      | nil => decide
      | cons c C =>
        exfalso; apply hm
        have h0 := hlen c List.mem_cons_self
        have hc : c = [] := List.length_eq_zero_iff.1 (by omega)
        rw [hc]; exact List.mem_cons_self
  | succ L ih =>
    intro C hpf hlen
    by_cases hm : [] ∈ C
    · rw [prefixFree_nil_mem hpf hm]
      show 2 ^ (L + 1 - 0) + 0 ≤ 2 ^ (L + 1)
      exact Nat.le_refl _
    · rw [kraftSum_split L C hm]
      have h0 := ih (branch false C) (prefixFree_branch false hpf) (fun t ht => by
        have := hlen _ (mem_branch.1 ht)
        simp only [List.length_cons] at this; omega)
      have h1 := ih (branch true C) (prefixFree_branch true hpf) (fun t ht => by
        have := hlen _ (mem_branch.1 ht)
        simp only [List.length_cons] at this; omega)
      rw [Nat.pow_succ]; omega

theorem prefixMachine_halting_prefixFree (M : PrefixMachine) :
    ∀ (ps : List Word), ps.Nodup → (∀ p ∈ ps, (M.eval p).isSome = true) → PrefixFree ps
  | [], _, _ => List.Pairwise.nil
  | p :: rest, hnd, hhalt => by
    rw [List.nodup_cons] at hnd
    have hp_halt := hhalt p List.mem_cons_self
    cases hp : M.eval p with
    | none => rw [hp] at hp_halt; simp at hp_halt
    | some x =>
      refine List.pairwise_cons.2 ⟨fun q hq => ?_,
        prefixMachine_halting_prefixFree M rest hnd.2 (fun r hr => hhalt r (List.mem_cons_of_mem _ hr))⟩
      have hq_halt := hhalt q (List.mem_cons_of_mem _ hq)
      cases hqev : M.eval q with
      | none => rw [hqev] at hq_halt; simp at hq_halt
      | some y =>
        have hne : p ≠ q := fun heq => hnd.1 (heq ▸ hq)
        constructor
        · intro hpre
          have hb := (isPrefix_iff_listPrefix p q).2 hpre
          exact hne (M.prefix_free p q x y hp hqev hb)
        · intro hpre
          have hb := (isPrefix_iff_listPrefix q p).2 hpre
          exact hne (M.prefix_free q p y x hqev hp hb).symm

/-- Kraft inequality on any `Nodup` list of halting programs of a `PrefixMachine`. -/
theorem prefixMachine_kraft (M : PrefixMachine) (L : Nat) (ps : List Word)
    (hnd : ps.Nodup) (hhalt : ∀ p ∈ ps, (M.eval p).isSome = true)
    (hlen : ∀ p ∈ ps, p.length ≤ L) :
    kraftSum L ps ≤ 2 ^ L :=
  kraft L ps (prefixMachine_halting_prefixFree M ps hnd hhalt) hlen

theorem length_le_kraftSum (L : Nat) : ∀ (C : List Word), C.length ≤ kraftSum L C
  | [] => Nat.le_refl 0
  | c :: C => by
    have ih := length_le_kraftSum L C
    have hpos : 1 ≤ 2 ^ (L - c.length) := Nat.two_pow_pos _
    show C.length + 1 ≤ 2 ^ (L - c.length) + kraftSum L C
    omega

theorem length_lt_kraftSum_of_mem_lt (L : Nat) :
    ∀ (C : List Word) (p : Word), p ∈ C → p.length < L → C.length < kraftSum L C
  | [], _, hmem, _ => nomatch hmem
  | c :: C, p, hmem, hlt => by
    cases hmem with
    | head =>
      have ih := length_le_kraftSum L C
      have h2 : 2 ≤ 2 ^ (L - c.length) := by
        have : 1 ≤ L - c.length := by omega
        have hp := Nat.pow_le_pow_right (by decide : 0 < 2) this
        simpa using hp
      show C.length + 1 < 2 ^ (L - c.length) + kraftSum L C
      omega
    | tail _ hp =>
      have ih := length_lt_kraftSum_of_mem_lt L C p hp hlt
      have hpos : 1 ≤ 2 ^ (L - c.length) := Nat.two_pow_pos _
      show C.length + 1 < 2 ^ (L - c.length) + kraftSum L C
      omega

theorem prefixMachine_halting_count_le (M : PrefixMachine) (L : Nat) (ps : List Word)
    (hnd : ps.Nodup) (hhalt : ∀ p ∈ ps, (M.eval p).isSome = true)
    (hlen : ∀ p ∈ ps, p.length ≤ L) :
    ps.length ≤ 2 ^ L :=
  Nat.le_trans (length_le_kraftSum L ps) (prefixMachine_kraft M L ps hnd hhalt hlen)

theorem prefixMachine_halting_count_lt_of_short (M : PrefixMachine) (L : Nat) (ps : List Word)
    (hnd : ps.Nodup) (hhalt : ∀ p ∈ ps, (M.eval p).isSome = true)
    (hlen : ∀ p ∈ ps, p.length ≤ L) (p0 : Word) (hp0 : p0 ∈ ps) (hlt : p0.length < L) :
    ps.length < 2 ^ L :=
  Nat.lt_of_lt_of_le (length_lt_kraftSum_of_mem_lt L ps p0 hp0 hlt)
    (prefixMachine_kraft M L ps hnd hhalt hlen)

/-! ## 5. Explicit Finite Prefix-Code Witnesses (`decide` Fixtures) -/

def constPrefixMachine (c : Word) : PrefixMachine where
  eval w := match w with | [] => some c | _ :: _ => none
  prefix_free p q _ _ hp hq _ := by
    cases p <;> cases q <;> simp at hp hq ⊢

def threeCodePrefixMachine : PrefixMachine where
  eval w := match w with
    | [false] => some [false]
    | [true, false] => some [true, false]
    | [true, true] => some [true, true]
    | _ => none
  prefix_free p q x y hp hq hpre := by
    cases p with
    | nil => simp at hp
    | cons a1 r1 =>
      cases r1 with
      | nil =>
        cases a1
        · cases q with
          | nil => simp at hq
          | cons b1 s1 =>
            cases s1 with
            | nil =>
              cases b1
              · rfl
              · simp at hq
            | cons b2 s2 =>
              cases s2 <;> cases b1 <;> cases b2 <;> simp [isPrefix] at hpre hq
        · simp at hp
      | cons a2 r2 =>
        cases r2 with
        | nil =>
          cases a1 <;> cases a2 <;> simp at hp
          · cases q with
            | nil => simp at hq
            | cons b1 s1 =>
              cases s1 with
              | nil => cases b1 <;> simp [isPrefix] at hpre hq
              | cons b2 s2 =>
                cases s2 with
                | nil => cases b1 <;> cases b2 <;> simp [isPrefix] at hpre hq ⊢
                | cons _ _ => simp at hq
          · cases q with
            | nil => simp at hq
            | cons b1 s1 =>
              cases s1 with
              | nil => cases b1 <;> simp [isPrefix] at hpre hq
              | cons b2 s2 =>
                cases s2 with
                | nil => cases b1 <;> cases b2 <;> simp [isPrefix] at hpre hq ⊢
                | cons _ _ => simp at hq
        | cons _ _ => simp at hp

theorem threeCode_kraft_decide :
    kraftSum 2 [[false], [true, false], [true, true]] = 2 ^ 2 := by
  decide

/-- Length-prefixed self-delimiting identity machine `0^{|x|} 1 x ↦ some x`. -/
def unaryLenPrefixMachine : PrefixMachine where
  eval w := match splitUnary w with
    | none => none
    | some (len, payload) => if payload.length == len then some payload else none
  prefix_free w₁ w₂ x y hw1 hw2 hpre := by
    cases hs1 : splitUnary w₁ with
    | none => rw [hs1] at hw1; cases hw1
    | some pr1 =>
      cases hs2 : splitUnary w₂ with
      | none => rw [hs2] at hw2; cases hw2
      | some pr2 =>
        rw [hs1] at hw1
        rw [hs2] at hw2
        dsimp only at hw1 hw2
        by_cases hl1 : pr1.2.length == pr1.1
        · rw [if_pos hl1] at hw1
          by_cases hl2 : pr2.2.length == pr2.1
          · rw [if_pos hl2] at hw2
            have hsp := splitUnary_prefix hs1 hs2 hpre
            have he : pr1.1 = pr2.1 := hsp.1
            have hlen1 : pr1.2.length = pr1.1 := beq_iff_eq.mp hl1
            have hlen2 : pr2.2.length = pr2.1 := beq_iff_eq.mp hl2
            have hpeq : pr1.2 = pr2.2 :=
              isPrefix_eq_of_length_eq hsp.2 (by omega)
            rw [splitUnary_reconstruct hs1, splitUnary_reconstruct hs2, he, hpeq]
          · rw [if_neg hl2] at hw2; cases hw2
        · rw [if_neg hl1] at hw1; cases hw1

private theorem replicate_length (n : Nat) (b : Bool) : (List.replicate n b).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.length_cons, ih]

theorem unaryLen_upper_bound (x : Word) :
    KLe unaryLenPrefixMachine x (2 * x.length + 1) := by
  refine ⟨List.replicate x.length false ++ true :: x, ?_, ?_⟩
  · rw [List.length_append, replicate_length, List.length_cons, Nat.two_mul, Nat.add_assoc]
    exact Nat.le_refl _
  · change (match splitUnary (List.replicate x.length false ++ true :: x) with
      | none => none
      | some (len, payload) => if payload.length == len then some payload else none) = some x
    rw [splitUnary_tag]
    have hb : (x.length == x.length) = true := beq_iff_eq.mpr rfl
    change (if (x.length == x.length) = true then some x else none) = some x
    rw [hb]
    rfl

theorem unaryLen_incompressible_decide :
    (compressedStrings unaryLenPrefixMachine 3 2).length < 2 ^ 2 ∧
    1 ≤ (incompressibleStrings unaryLenPrefixMachine 3 2).length := by
  decide

end FromU0ToComputation.AlgorithmicComplexity
