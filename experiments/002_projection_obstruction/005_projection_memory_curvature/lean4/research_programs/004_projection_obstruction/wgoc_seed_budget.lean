/-
  WGOC-20260730 Round 4 — W5 arbitrary-seed pair budget.

  Outcome (a): for arbitrary seeds, strict refinement is budgeted by related
  ordered pairs over a listing, not by class count. The retracted round-1
  class-count claim (`|X| − k₀` strict moves without an Equivalence
  hypothesis) stays retracted.

  Mechanized:
  * `relatedPairCount` — pair measure (no Equivalence)
  * `relatedPairCount_of_sub` — monotone under Sub
  * `relatedPairCount_le_sq` — ≤ |xs|²
  * `strict_pair_budget` — n strict pair-count drops ⇒ n ≤ |xs|²
  * `strict_pair_budget_fin3` — n ≤ 9 on the Fin-3 listing

  AuthorityEffect: None.
-/
import «004_wgoc_update»

namespace WGOC

open PCC

universe v

variable {X : Type v}

/-- Number of ordered pairs `(x, y)` drawn from a listing that are related by
`E`. Decidable only; no equivalence assumed. -/
def relatedPairCount (E : X → X → Prop) [DecidableRel E] (xs : List X) : Nat :=
  xs.foldl (fun acc x => acc + (xs.filter (fun y => E x y)).length) 0

/-- Aux: filter length is monotone under pointwise implication. -/
theorem filter_le_of_imp {α : Type v}
    (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a → q a) (xs : List α) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    by_cases hp : p a
    · have hq : q a := h a hp
      simpa [List.filter, hp, hq] using Nat.succ_le_succ ih
    · by_cases hq : q a
      · simpa [List.filter, hp, hq] using Nat.le_succ_of_le ih
      · simpa [List.filter, hp, hq] using ih

/-- Aux: filtered length ≤ list length. -/
theorem filter_le_length {α : Type v}
    (p : α → Prop) [DecidablePred p] (xs : List α) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    by_cases hp : p a
    · simpa [List.filter, hp] using Nat.succ_le_succ ih
    · simpa [List.filter, hp] using Nat.le_succ_of_le ih

/-- Subrelations have weakly fewer related pairs. -/
theorem relatedPairCount_of_sub {E E' : X → X → Prop}
    [DecidableRel E] [DecidableRel E'] (h : Sub E' E) (xs : List X) :
    relatedPairCount E' xs ≤ relatedPairCount E xs := by
  have step (z : X) (accE' accE : Nat) (hle : accE' ≤ accE) :
      accE' + (xs.filter (fun y => E' z y)).length ≤
        accE + (xs.filter (fun y => E z y)).length :=
    Nat.add_le_add hle
      (filter_le_of_imp (fun y => E' z y) (fun y => E z y)
        (fun y hy => h z y hy) xs)
  have fold (ys : List X) (accE' accE : Nat) (hle : accE' ≤ accE) :
      ys.foldl (fun acc z => acc + (xs.filter (fun y => E' z y)).length) accE' ≤
        ys.foldl (fun acc z => acc + (xs.filter (fun y => E z y)).length) accE := by
    induction ys generalizing accE' accE with
    | nil => exact hle
    | cons z u ih =>
      simp only [List.foldl_cons]
      exact ih _ _ (step z accE' accE hle)
  simpa [relatedPairCount] using fold xs 0 0 (Nat.le_refl 0)

/-- Pair count ≤ |xs|². -/
theorem relatedPairCount_le_sq (E : X → X → Prop) [DecidableRel E]
    (xs : List X) : relatedPairCount E xs ≤ xs.length * xs.length := by
  have fold (ys : List X) (acc : Nat) :
      ys.foldl (fun n z => n + (xs.filter (fun y => E z y)).length) acc ≤
        acc + ys.length * xs.length := by
    induction ys generalizing acc with
    | nil =>
      simp
    | cons z u ih =>
      have hrow : (xs.filter (fun y => E z y)).length ≤ xs.length :=
        filter_le_length (fun y => E z y) xs
      have hih := ih (acc + (xs.filter (fun y => E z y)).length)
      simp only [List.foldl_cons, List.length_cons]
      -- hih: foldl u (acc+row) ≤ (acc+row) + u.length*|xs|
      -- goal: foldl u (acc+row) ≤ acc + (u.length+1)*|xs|
      apply Nat.le_trans hih
      have h1 : acc + (xs.filter (fun y => E z y)).length + u.length * xs.length ≤
          acc + xs.length + u.length * xs.length :=
        Nat.add_le_add_right (Nat.add_le_add_left hrow acc) _
      apply Nat.le_trans h1
      -- acc + |xs| + u.length*|xs| = acc + (u.length+1)*|xs|
      have : acc + xs.length + u.length * xs.length =
          acc + (u.length + 1) * xs.length := by
        rw [Nat.succ_mul]; omega
      exact Nat.le_of_eq this
  simpa [relatedPairCount] using fold xs 0

/-- Combinatorial: n steps each strictly decreasing a Nat bounded by `B` yield
`n ≤ B`. No equivalence hypothesis. -/
theorem count_drop_budget (c : Nat → Nat) (n B : Nat)
    (h0 : c 0 ≤ B) (hs : ∀ j, j < n → c (j + 1) < c j) : n ≤ B := by
  have : n + c n ≤ c 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hih := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
      have hstep := hs n (Nat.lt_succ_self n)
      omega
  omega

/-- **W5 (a), general.** Any chain of relations whose related-pair counts
strictly decrease at every step has length at most `|xs|²`. Seeds need not
be equivalences; the measure is the pair count on a fixed listing. -/
theorem strict_pair_budget
    (E : Nat → X → X → Prop)
    [inst : ∀ j, DecidableRel (E j)]
    (xs : List X) (n : Nat)
    (hstrict : ∀ j, j < n →
      relatedPairCount (E (j + 1)) xs < relatedPairCount (E j) xs) :
    n ≤ xs.length * xs.length :=
  count_drop_budget (fun j => relatedPairCount (E j) xs) n (xs.length * xs.length)
    (relatedPairCount_le_sq (E 0) xs) hstrict

/-- **W5 (a), Fin-3 instance.** On the standard listing of three states, any
strict pair-count chain has length ≤ 9. -/
theorem strict_pair_budget_fin3
    (E : Nat → Fin 3 → Fin 3 → Prop)
    [inst : ∀ j, DecidableRel (E j)]
    (n : Nat)
    (hstrict : ∀ j, j < n →
      relatedPairCount (E (j + 1)) [0, 1, 2] < relatedPairCount (E j) [0, 1, 2]) :
    n ≤ 9 := by
  have h := strict_pair_budget E [0, 1, 2] n hstrict
  simp only [List.length_cons, List.length_nil] at h
  exact h

/-- Concrete witness that the pair measure can drop: the total relation on
`Fin 3` has 9 related pairs; the diagonal has 3. -/
def totalRel : Fin 3 → Fin 3 → Prop := fun _ _ => True
def diagRel : Fin 3 → Fin 3 → Prop := fun x y => x = y

instance : DecidableRel totalRel := fun _ _ => isTrue trivial
instance : DecidableRel diagRel := fun x y => inferInstanceAs (Decidable (x = y))

theorem relatedPairCount_total_fin3 :
    relatedPairCount totalRel [0, 1, 2] = 9 := by
  -- Expand foldl: three rows, each filter keeps all three elements.
  have row (x : Fin 3) :
      ([0, 1, 2].filter (fun y => totalRel x y)).length = 3 := by
    simp [totalRel, List.filter]
  simp only [relatedPairCount, List.foldl_cons, List.foldl_nil]
  -- After three steps: 0+3+3+3 = 9
  have r0 := row 0
  have r1 := row 1
  have r2 := row 2
  simp [r0, r1, r2]

theorem relatedPairCount_diag_fin3 :
    relatedPairCount diagRel [0, 1, 2] = 3 := by
  have row0 : ([0, 1, 2].filter (fun y => diagRel 0 y)).length = 1 := by
    simp [diagRel, List.filter]
  have row1 : ([0, 1, 2].filter (fun y => diagRel 1 y)).length = 1 := by
    simp [diagRel, List.filter]
  have row2 : ([0, 1, 2].filter (fun y => diagRel 2 y)).length = 1 := by
    simp [diagRel, List.filter]
  simp only [relatedPairCount, List.foldl_cons, List.foldl_nil]
  simp [row0, row1, row2]

/-- Strict drop instance: total → diagonal is a strict pair-count decrease
(9 → 3), and `Sub diagRel totalRel` holds. -/
theorem strict_total_to_diag_fin3 :
    relatedPairCount diagRel [0, 1, 2] < relatedPairCount totalRel [0, 1, 2] := by
  rw [relatedPairCount_diag_fin3, relatedPairCount_total_fin3]
  decide

theorem sub_diag_total : Sub diagRel totalRel :=
  fun _ _ _ => trivial

end WGOC
