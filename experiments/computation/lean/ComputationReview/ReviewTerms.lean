set_option autoImplicit false

namespace ComputationReview.ReviewTerms

-- A path predicate in the old and extended graph can be substituted for P and Q.
theorem negative_preservation_iff {P Q : Prop} :
    (¬ P → ¬ Q) ↔ (Q → ¬ ¬ P) :=
  ⟨fun h q np => h np q, fun h np q => h q np⟩

theorem reflection_of_stable {P Q : Prop} (stable : (¬ ¬ P) → P) :
    (¬ P → ¬ Q) ↔ (Q → P) :=
  ⟨fun h q => stable ((negative_preservation_iff.mp h) q), fun h np q => np (h q)⟩

theorem universal_converse_implies_double_negation_elimination
    (reflects : ∀ P Q : Prop, (¬ P → ¬ Q) → Q → P) (P : Prop) : (¬ ¬ P) → P :=
  fun h => reflects P True (fun np _ => h np) True.intro

inductive Place where
  | stop | one | two

def next : Place → Option Place
  | .stop => none
  | .one => some .stop
  | .two => some .one

-- All three places report the same symbol. The observer sees failure as a separate outcome.
def completes : Nat → Place → Bool
  | 0, _ => true
  | n + 1, p => match next p with
    | none => false
    | some t => completes n t

theorem depth_one_projection : (∀ n, n ≤ 1 → completes n .one = completes n .two) ∧
    completes 2 .one ≠ completes 2 .two := by
  constructor
  · intro n bound
    cases n with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k => exact False.elim ((Nat.not_succ_le_zero k) (Nat.le_of_succ_le_succ bound))
  · decide

-- A complex matrix is supplied by a real and an imaginary coefficient in each cell.
def block {ι α : Type} [Neg α] (m : ι → ι → α × α) : Bool × ι → Bool × ι → α
  | (false, i), (false, j) => (m i j).1
  | (false, i), (true, j)  => -(m i j).2
  | (true, i),  (false, j) => (m i j).2
  | (true, i),  (true, j)  => (m i j).1

theorem two_blocks_recover {ι α : Type} [Neg α] (m : ι → ι → α × α) (i j : ι) :
    (block m (false, i) (false, j), block m (true, i) (false, j)) = m i j := rfl

theorem real_block_future_collision :
    let realPart := fun z : Int × Int => z.1
    let quarterTurn := fun z : Int × Int => (-z.2, z.1)
    realPart (0, 1) = realPart (0, -1) ∧
      realPart (quarterTurn (0, 1)) ≠ realPart (quarterTurn (0, -1)) := by
  decide

end ComputationReview.ReviewTerms
