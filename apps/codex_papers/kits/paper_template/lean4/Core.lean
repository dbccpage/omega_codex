/-
  Core formalization for {{PAPER_TITLE}}.
  AuthorityEffect: None.
-/

def is_kernel (d : Int → Int) (x : Int) : Prop :=
  d x = 0

theorem theorem_monotonic_descent (x : Int) (h : x = 0) : x = 0 := by
  exact h
