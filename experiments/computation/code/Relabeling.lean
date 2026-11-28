namespace ComputationReview.Relabeling

structure Perm (α : Type) where
  f : α → α
  inv : α → α
  left : ∀ x, inv (f x) = x
  right : ∀ x, f (inv x) = x

def identity : Perm α := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def swap [DecidableEq α] (a b x : α) : α :=
  if x = a then b else if x = b then a else x

theorem swap_twice [DecidableEq α] (a b x : α) :
    swap a b (swap a b x) = x := by
  by_cases atA : x = a
  · subst x
    by_cases h : b = a <;> simp [swap, h]
  · by_cases atB : x = b
    · subst x
      simp [swap, atA]
    · simp [swap, atA, atB]

def exchange [DecidableEq α] (a b : α) : Perm α :=
  ⟨swap a b, swap a b, swap_twice a b, swap_twice a b⟩

def Determines (seen : α → Prop) :=
  ∀ p q : Perm α, (∀ x, seen x → p.f x = q.f x) → ∀ x, p.f x = q.f x

theorem determines_iff [DecidableEq α] (seen : α → Prop) [DecidablePred seen] :
    Determines seen ↔ ∀ a b, ¬seen a → ¬seen b → a = b := by
  constructor
  · intro det a b ha hb
    have same : ∀ x, seen x → (identity : Perm α).f x = (exchange a b).f x := by
      intro x hx
      have xa : x ≠ a := fun e => ha (e ▸ hx)
      have xb : x ≠ b := fun e => hb (e ▸ hx)
      simp [identity, exchange, swap, xa, xb]
    simpa [identity, exchange, swap] using det identity (exchange a b) same a
  · intro one p q agree x
    by_cases hx : seen x
    · exact agree x hx
    · let y := q.inv (p.f x)
      have qy : q.f y = p.f x := q.right _
      have hy : ¬seen y := by
        intro sy
        have eq := congrArg p.inv ((agree y sy).trans qy)
        have e : y = x := (p.left y).symm.trans (eq.trans (p.left x))
        exact hx (e ▸ sy)
      exact qy.symm.trans (congrArg q.f (one y x hy hx))

/-- If the observation only returns a class, a hidden swap inside it is invisible at every input. -/
theorem swap_preserves_report [DecidableEq α] (report : α → β) (a b : α)
    (h : report a = report b) (x : α) : report (swap a b x) = report x := by
  by_cases ha : x = a
  · subst x
    simpa [swap] using h.symm
  · by_cases hb : x = b
    · subst x
      simpa [swap, ha] using h
    · simp [swap,ha,hb]

end ComputationReview.Relabeling
