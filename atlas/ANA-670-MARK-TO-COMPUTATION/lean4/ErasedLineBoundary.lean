namespace ComputationReview.ErasedLineBoundary

def mixed (x y z : Bool) : Prop := x ≠ y ∨ y ≠ z

/-- Two deleted parallel rows have monochromatic colors a and b. Every
transversal contains both colors and one entry of the remaining row. -/
theorem parallel_rows (a b x y z : Bool) :
    (mixed x y z ∧ mixed a b x ∧ mixed a b y ∧ mixed a b z) ↔
    (a ≠ b ∧ mixed x y z) := by
  unfold mixed
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> decide

/-- Forgetting b gives the same first-color support for two different relations. -/
theorem same_first_support (a : Bool) : (∃ b : Bool, a = b) ∧ (∃ b : Bool, a ≠ b) := by
  cases a <;> decide

/-- If only a remains and both geometries are allowed, no one decoder predicts b. -/
theorem second_color_obstruction (decoder : Bool → Bool) :
    ¬ ((∀ a, decoder a = a) ∧ (∀ a, decoder a = !a)) := by
  intro h
  have impossible := (h.1 false).symm.trans (h.2 false)
  cases impossible

end ComputationReview.ErasedLineBoundary
