import Init.Omega

open Classical

set_option linter.unusedVariables false

/-!
Paper 000, Tier 3: grammar cardinality / observer resolution bound.

The visible report classes of a deterministic finite grammar are bounded
by the grammar list that contains them.  Consequently, if the core class
list is longer than the grammar, an injective report assignment is
impossible: at least two core classes must be identified by grammar
(Proposition O6, Pigeonhole Principle).

This implementation is 100% self-contained in pure Lean 4 core,
using canonical finite types `Fin n` and `List`, with zero Mathlib dependencies.
-/

theorem grammar_bound {Report : Type} (visible grammar : List Report)
    (visible_subgrammar : visible.Sublist grammar) :
    visible.length ≤ grammar.length :=
  List.Sublist.length_le visible_subgrammar

/-- Theorem `grammar_cardinality_bound` (Proposition O6 / I7):
    The visible report count of any subgrammar cannot exceed total grammar capacity. -/
theorem grammar_cardinality_bound {Report : Type} (visible grammar : List Report)
    (visible_subgrammar : visible.Sublist grammar) :
    visible.length ≤ grammar.length :=
  grammar_bound visible grammar visible_subgrammar

theorem grammar_no_injective_visible_count_if_over_capacity {Core Report : Type}
    (classes : List Core) (visible grammar : List Report)
    (visible_subgrammar : visible.Sublist grammar)
    (over_capacity : grammar.length < classes.length) :
    ¬ classes.length ≤ visible.length := by
  intro injective_visible_count
  have hbound : visible.length ≤ grammar.length :=
    grammar_bound visible grammar visible_subgrammar
  exact Nat.not_lt_of_ge (Nat.le_trans injective_visible_count hbound) over_capacity

/-- Helper: Decrement an index strictly greater than a pivot `i`. -/
def fin_pred_val (i : Nat) (j : Nat) : Nat :=
  if j < i then j else j - 1

theorem fin_pred_val_inj (i j1 j2 : Nat) (hj1 : j1 ≠ i) (hj2 : j2 ≠ i)
    (h_eq : fin_pred_val i j1 = fin_pred_val i j2) : j1 = j2 := by
  dsimp [fin_pred_val] at h_eq
  split at h_eq <;> split at h_eq
  · omega
  · omega
  · omega
  · omega

/-- Projective removal of one element from `Fin (n + 1)`. -/
def fin_pred_above {n : Nat} (i : Fin (n + 1)) (j : Fin (n + 1)) (hne : j ≠ i) : Fin n :=
  ⟨fin_pred_val i.1 j.1, by
    dsimp [fin_pred_val]
    split
    · have hj := j.2
      have hi := i.2
      omega
    · have hj := j.2
      have hi := i.2
      have hne_val : j.1 ≠ i.1 := fun h => hne (Fin.ext h)
      omega⟩

theorem fin_pred_above_inj {n : Nat} (i : Fin (n + 1)) (j1 j2 : Fin (n + 1))
    (h1 : j1 ≠ i) (h2 : j2 ≠ i)
    (heq : fin_pred_above i j1 h1 = fin_pred_above i j2 h2) :
    j1 = j2 := by
  have heq_val : (fin_pred_above i j1 h1).1 = (fin_pred_above i j2 h2).1 :=
    congrArg Fin.val heq
  dsimp [fin_pred_above] at heq_val
  have hne1 : j1.1 ≠ i.1 := fun h => h1 (Fin.ext h)
  have hne2 : j2.1 ≠ i.1 := fun h => h2 (Fin.ext h)
  apply Fin.ext
  exact fin_pred_val_inj i.1 j1.1 j2.1 hne1 hne2 heq_val

/-- Core Combinatorial Pigeonhole: No map from `Fin n` to `Fin m` with `m < n` can be injective. -/
theorem not_injective_fin_of_lt : ∀ (m n : Nat), m < n → ∀ (f : Fin n → Fin m), ¬ Function.Injective f
  | 0, n, hlt, f => by
    intro h_inj
    have x : Fin n := ⟨0, hlt⟩
    exact Fin.elim0 (f x)
  | m + 1, 0, hlt, f => by
    omega
  | m + 1, n + 1, hlt, f => by
    intro h_inj
    let target := f ⟨0, Nat.succ_pos n⟩
    have h_ne : ∀ (x : Fin n), f ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩ ≠ target := by
      intro x h_eq
      have h_same : (⟨x.1 + 1, Nat.succ_lt_succ x.2⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ :=
        h_inj h_eq
      have hval := congrArg Fin.val h_same
      dsimp at hval
      omega
    let g : Fin n → Fin m := fun x =>
      fin_pred_above target (f ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩) (h_ne x)
    have g_inj : Function.Injective g := by
      intro x y hgy
      have hf_eq : f ⟨x.1 + 1, Nat.succ_lt_succ x.2⟩ = f ⟨y.1 + 1, Nat.succ_lt_succ y.2⟩ :=
        fin_pred_above_inj target _ _ (h_ne x) (h_ne y) hgy
      have hxy := h_inj hf_eq
      have hval := congrArg Fin.val hxy
      dsimp at hval
      apply Fin.ext
      omega
    have h_lt_mn : m < n := by omega
    exact not_injective_fin_of_lt m n h_lt_mn g g_inj

/-- Existence of an explicit collision in over-capacity assignments. -/
theorem fin_collision_of_lt {n m : Nat} (hlt : m < n) (f : Fin n → Fin m) :
    ∃ x y : Fin n, x ≠ y ∧ f x = f y := by
  apply byContradiction
  intro hcollision
  have hinj : Function.Injective f := by
    intro x y hxy
    apply byContradiction
    intro hne
    exact hcollision ⟨x, y, hne, hxy⟩
  exact not_injective_fin_of_lt m n hlt f hinj

/-- Combinatorial Pigeonhole Collision: Any map from `Fin n` to `Fin m` with `m < n` admits a collision. -/
theorem fin_pigeonhole_collision {n m : Nat} (hlt : m < n) (f : Fin n → Fin m) :
    ∃ x y : Fin n, x ≠ y ∧ f x = f y :=
  fin_collision_of_lt hlt f

/-- Proposition O6 / I7 Pigeonhole Resolution Limit:
    Any report mapping with fewer available reports than input states cannot be injective. -/
theorem pigeonhole_resolution_limit {n m : Nat} (hlt : m < n) (f : Fin n → Fin m) :
    ∃ x y : Fin n, x ≠ y ∧ f x = f y :=
  fin_collision_of_lt hlt f

/-- Backward-compatible alias for non-injectivity under over-capacity. -/
theorem not_injective_of_card_lt {m n : Nat} (h : m < n) (f : Fin n → Fin m) :
    ¬ Function.Injective f :=
  not_injective_fin_of_lt m n h f

/-- Backward-compatible alias for collision existence under over-capacity. -/
theorem grammar_collision_of_card_lt {m n : Nat} (h : m < n) (f : Fin n → Fin m) :
    ∃ x y : Fin n, x ≠ y ∧ f x = f y :=
  fin_collision_of_lt h f

#print axioms grammar_bound
#print axioms grammar_cardinality_bound
#print axioms grammar_no_injective_visible_count_if_over_capacity
#print axioms not_injective_fin_of_lt
#print axioms fin_collision_of_lt
#print axioms fin_pigeonhole_collision
#print axioms pigeonhole_resolution_limit
#print axioms not_injective_of_card_lt
#print axioms grammar_collision_of_card_lt
