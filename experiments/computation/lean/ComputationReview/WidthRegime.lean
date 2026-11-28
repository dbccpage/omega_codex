import Std

namespace ComputationReview.WidthRegime

def width (clauses : List (List α)) := (clauses.map List.length).foldr max 3

def mainAt (initialLevel n w : Nat) : Prop := initialLevel^17 ≤ n ∧ 2^(w^4) ≤ n

theorem actual_width_bounds (k : Nat) (clauses : List (List α))
    (bounded : ∀ c ∈ clauses, c.length ≤ k) :
    3 ≤ width clauses ∧ width clauses ≤ max k 3 := by
  induction clauses with
  | nil => exact ⟨Nat.le_refl _, Nat.le_max_right _ _⟩
  | cons c cs ih =>
    have tail := ih (fun d hd => bounded d (List.mem_cons_of_mem _ hd))
    change 3 ≤ max c.length (width cs) ∧ max c.length (width cs) ≤ max k 3
    exact ⟨Nat.le_trans tail.1 (Nat.le_max_right _ _), Nat.max_le.mpr
      ⟨Nat.le_trans (bounded c (List.mem_cons_self ..)) (Nat.le_max_left _ _), tail.2⟩⟩

theorem threshold_from_length (initialLevel n w : Nat) (positive : n ≠ 0) :
    mainAt initialLevel n w ↔ initialLevel^17 ≤ n ∧ w^4 ≤ n.log2 := by
  exact and_congr_right fun _ => (Nat.le_log2 positive).symm

theorem distinct_branches :
    let φ := [[true]]
    ∀ k ∈ [3,4], (∀ c ∈ φ, c.length ≤ k) ∧ mainAt 2 (2^81) (width φ) ∧
      (mainAt 2 (2^81) k ↔ k = 3) := by
  simp [width, mainAt]

theorem one_below_threshold : ¬ mainAt 2 (2^81 - 1) 3 := by
  unfold mainAt
  decide

def positiveCNF (clauses : List (List Nat)) (assignment : Nat → Bool) : Bool :=
  clauses.all fun clause => clause.any assignment

private def shortForm : List (List Nat) := [[0], [0, 1]]
private def longForm : List (List Nat) := [[0], [0, 1, 2, 3]]

theorem same_truth_different_branch :
    (∀ a, positiveCNF shortForm a = positiveCNF longForm a) ∧
    mainAt 2 (2^81) (width shortForm) ∧ ¬mainAt 2 (2^81) (width longForm) := by
  constructor
  · intro a
    cases h : a 0 <;> simp [shortForm, longForm, positiveCNF, h]
  · unfold mainAt
    decide

def wordLength (k n : Nat) (clauses : List (List Nat)) : Nat :=
  k + n + 2 + clauses.length * (k * ((2 * n).log2 + 1))

theorem same_encoded_length (k n : Nat) :
    wordLength k n shortForm = wordLength k n longForm := rfl

theorem no_semantic_branch_decoder :
    ¬ ∃ D : ((Nat → Bool) → Bool) → Nat → Prop, ∀ φ ∈ [shortForm, longForm],
      D (positiveCNF φ) (wordLength 4 (2^81) φ) ↔ mainAt 2 (2^81) (width φ) := by
  rintro ⟨D, hd⟩
  obtain ⟨h, hs, hl⟩ := same_truth_different_branch
  have reported := (hd shortForm (by simp)).2 hs
  rw [show positiveCNF shortForm = positiveCNF longForm from funext h, same_encoded_length] at reported
  exact hl ((hd longForm (by simp)).1 reported)

end ComputationReview.WidthRegime
