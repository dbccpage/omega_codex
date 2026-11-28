namespace ComputationReview.CrossingReports

/-- Two parties describe their inputs independently. The reader must decide equality
for every pair of inputs in the shared carrier. -/
def DecodesEquality (left : α → β) (right : α → γ) (answer : β → γ → Prop) :=
  ∀ a b, answer (left a) (right b) ↔ a = b

theorem exact_messages {left : α → β} {right : α → γ} {answer : β → γ → Prop}
    (correct : DecodesEquality left right answer) :
    (∀ a b, left a = left b → a = b) ∧ (∀ a b, right a = right b → a = b) := by
  constructor
  · intro a b collision
    apply (correct a b).mp
    rw [collision]
    exact (correct b b).mpr rfl
  · intro a b collision
    apply (correct a b).mp
    rw [← collision]
    exact (correct a a).mpr rfl

theorem positive_rectangle {left right : α → Prop}
    (positive : ∀ a b, left a → right b → a = b)
    (a b : α) (ha : left a ∧ right a) (hb : left b ∧ right b) : a = b :=
  positive a b ha.1 hb.2

def indicator (p : Prop) [Decidable p] : Int := if p then 1 else 0

def sign (a b : Bool) : Int := if a = b then 0 else if a then -1 else 1

theorem one_bit_uncrossing (x y u v : Bool) :
    indicator (x = v ∧ y = u) =
      indicator (x = u ∧ y = v) - sign x y * sign u v := by
  cases x <;> cases y <;> cases u <;> cases v <;> decide

end ComputationReview.CrossingReports
