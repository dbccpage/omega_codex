/-!
# Attained cost of a structural extension

AuthorityEffect: None.

A task specifies what an operation can produce, the obligations its result
preserves, and the demand it discharges. Prices and their order are additional
data. A certificate carries one actual operation and result and compares its
price with every feasible competitor. Infeasibility and an unattained infimum
each require their own evidence (`infeasible_not_attained`,
`infimumOnly_not_attained`, `infimumOnly_satisfiable`). A task can be posed
before any of these facts is known.

Terms: the supplied `Task`, `CostOrder`, and `price` function.
-/

namespace Aleph.ExtensionMinimum

structure Task (Operation : Type u) (Result : Type v) where
  applies : Operation → Result → Prop
  preserves : Result → Prop
  discharges : Result → Prop

def Task.Feasible (task : Task Operation Result) (op : Operation) : Prop :=
  ∃ result, task.applies op result ∧ task.preserves result ∧ task.discharges result

structure CostOrder (Cost : Type w) where
  le : Cost → Cost → Prop
  refl : ∀ c, le c c
  trans : ∀ {a b c}, le a b → le b c → le a c

def natCost : CostOrder Nat where
  le := (· ≤ ·)
  refl := Nat.le_refl
  trans := Nat.le_trans

/-- Item count takes precedence over arity. -/
def lexCost : CostOrder (Nat × Nat) where
  le a b := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)
  refl _ := Or.inr ⟨rfl, Nat.le_refl _⟩
  trans := by
    intro a b c hab hbc
    rcases hab with before | ⟨same, secondary⟩
    · rcases hbc with after | ⟨equal, _⟩
      · exact Or.inl (Nat.lt_trans before after)
      · exact Or.inl (equal ▸ before)
    · rcases hbc with after | ⟨equal, secondary'⟩
      · exact Or.inl (same.symm ▸ after)
      · exact Or.inr ⟨same.trans equal, Nat.le_trans secondary secondary'⟩

def Task.Infeasible (task : Task Operation Result) : Prop :=
  ∀ op, ¬ task.Feasible op

def LowerBound (task : Task Operation Result) (order : CostOrder Cost)
    (price : Operation → Cost) (v : Cost) : Prop :=
  ∀ op, task.Feasible op → order.le v (price op)

def IsInfimum (task : Task Operation Result) (order : CostOrder Cost)
    (price : Operation → Cost) (v : Cost) : Prop :=
  LowerBound task order price v ∧ ∀ w, LowerBound task order price w → order.le w v

/-- No feasible competitor reaches even an order-equivalent representative of the infimum. -/
def InfimumOnly (task : Task Operation Result) (order : CostOrder Cost)
    (price : Operation → Cost) (v : Cost) : Prop :=
  (∃ op, task.Feasible op) ∧ IsInfimum task order price v ∧
    ¬ ∃ op, task.Feasible op ∧ order.le (price op) v ∧ order.le v (price op)

structure Attained (task : Task Operation Result) (order : CostOrder Cost)
    (price : Operation → Cost) (value : Cost) where
  operation : Operation
  result : Result
  applied : task.applies operation result
  preserved : task.preserves result
  discharged : task.discharges result
  paid : price operation = value
  lower : LowerBound task order price value

theorem Attained.isInfimum {task : Task Operation Result} {order : CostOrder Cost}
    {price : Operation → Cost} {v : Cost} (c : Attained task order price v) :
    IsInfimum task order price v := by
  refine ⟨c.lower, fun _ bound => ?_⟩
  rw [← c.paid]
  exact bound c.operation ⟨c.result, c.applied, c.preserved, c.discharged⟩

/-- Existence of a certificate has an exact witness-and-lower-bound form.
Eliminating an existential witness here requires no choice function. -/
theorem attained_iff (task : Task Operation Result) (order : CostOrder Cost)
    (price : Operation → Cost) (v : Cost) :
    Nonempty (Attained task order price v) ↔
      (∃ op, task.Feasible op ∧ price op = v) ∧
      ∀ op, task.Feasible op → order.le v (price op) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨⟨c.operation, ⟨c.result, c.applied, c.preserved, c.discharged⟩, c.paid⟩, c.lower⟩
  · rintro ⟨⟨op, ⟨out, applied, preserved, discharged⟩, paid⟩, lower⟩
    exact ⟨⟨op, out, applied, preserved, discharged, paid, lower⟩⟩

/-- An infeasible task admits no `Attained` certificate at any cost. -/
theorem infeasible_not_attained {task : Task Operation Result} {order : CostOrder Cost}
    {price : Operation → Cost} (hinf : task.Infeasible) (v : Cost) :
    ¬ Nonempty (Attained task order price v) := by
  rintro ⟨c⟩
  exact hinf c.operation ⟨c.result, c.applied, c.preserved, c.discharged⟩

/-- An unattained infimum admits no `Attained` certificate at that value. -/
theorem infimumOnly_not_attained {task : Task Operation Result} {order : CostOrder Cost}
    {price : Operation → Cost} {v : Cost}
    (h : InfimumOnly task order price v) :
    ¬ Nonempty (Attained task order price v) := by
  rintro ⟨c⟩
  refine h.2.2 ⟨c.operation, ⟨c.result, c.applied, c.preserved, c.discharged⟩, ?_, ?_⟩
  · rw [c.paid]; exact order.refl v
  · rw [c.paid]; exact order.refl v

/-- Concrete witness that `InfimumOnly` is non-vacuous: on `Option Nat`
ordered with `none` strictly below every `some n` and `some m ≤ some n ↔ n ≤ m`,
the feasible set `{some n}` has infimum `none` which no feasible operation attains. -/
theorem infimumOnly_satisfiable :
    ∃ (task : Task Nat Nat) (order : CostOrder (Option Nat))
      (price : Nat → Option Nat) (v : Option Nat),
      InfimumOnly task order price v := by
  let order : CostOrder (Option Nat) :=
    { le := fun a b => match a, b with
        | none, _ => True
        | some _, none => False
        | some m, some n => n ≤ m
      refl := fun a => by cases a <;> simp
      trans := by
        intro a b c hab hbc
        cases a <;> cases b <;> cases c <;> simp_all
        exact Nat.le_trans hbc hab }
  let task : Task Nat Nat := ⟨fun n r => r = n, fun _ => True, fun _ => True⟩
  refine ⟨task, order, some, none, ⟨0, 0, rfl, trivial, trivial⟩, ?_, ?_⟩
  · refine ⟨fun _ _ => trivial, fun w hw => ?_⟩
    cases w with
    | none => trivial
    | some k =>
      have hk : k + 1 ≤ k := hw (k + 1) ⟨k + 1, rfl, trivial, trivial⟩
      exact absurd hk (Nat.not_succ_le_self k)
  · rintro ⟨op, _, hle, _⟩
    exact hle

#print axioms lexCost
#print axioms Attained.isInfimum
#print axioms attained_iff
#print axioms infeasible_not_attained
#print axioms infimumOnly_not_attained
#print axioms infimumOnly_satisfiable

end Aleph.ExtensionMinimum
