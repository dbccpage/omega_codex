namespace ComputationReview.ClauseSum

abbrev Literal (ι : Type) := ι × Bool

def holds (a : ι → Bool) (literal : Literal ι) := a literal.1 == literal.2

def complement (c : List (Literal ι)) : List (Literal ι) :=
  c.map fun l => (l.1, !l.2)

def weight (a : ι → Bool) (c : List (Literal ι)) : Nat :=
  if c.all (holds a) then 0 else 1

def accepts (a : ι → Bool) (cs : List (List (Literal ι))) :=
  cs.all fun c => c.any (holds a)

def product (a : ι → Bool) (cs : List (List (Literal ι))) : Nat :=
  (cs.map (weight a)).foldr (· * ·) 1

theorem matches_complements (a : ι → Bool) (c : List (Literal ι)) :
    (complement c).all (holds a) = !(c.any (holds a)) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    change ((a l.1 == !l.2) && (complement c).all (holds a)) =
      !((a l.1 == l.2) || c.any (holds a))
    rw [ih]
    cases a l.1 <;> cases l.2 <;> cases c.any (holds a) <;> rfl

theorem weight_complement (a : ι → Bool) (c : List (Literal ι)) :
    weight a (complement c) = (c.any (holds a)).toNat := by
  unfold weight
  rw [matches_complements]
  cases c.any (holds a) <;> rfl

theorem assignment_weight (a : ι → Bool) (cs : List (List (Literal ι))) :
    product a (cs.map complement) = (accepts a cs).toNat := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change weight a (complement c) * product a (cs.map complement) =
      (c.any (holds a) && accepts a cs).toNat
    rw [weight_complement, ih]
    cases c.any (holds a) <;> cases accepts a cs <;> rfl

theorem sum_is_count (assignments : List (ι → Bool)) (cs : List (List (Literal ι))) :
    (assignments.map fun a => product a (cs.map complement)).sum =
      assignments.countP (fun a => accepts a cs) := by
  induction assignments with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [ih, assignment_weight]
    cases accepts a cs <;> simp [Nat.add_comm]

theorem bounded_count_survives (count p : Nat) (h : count < p) :
    (count % p ≠ 0) ↔ (0 < count) := by
  rw [Nat.mod_eq_of_lt h]
  exact Nat.pos_iff_ne_zero.symm

def oneBit := [fun _ : Unit => false, fun _ : Unit => true]
def tautology : List (List (Literal Unit)) := [[((),true), ((),false)]]
def contradiction : List (List (Literal Unit)) := [[((),true)],[((),false)]]

theorem two_witnesses_vanish :
    oneBit.countP (fun a => accepts a tautology) = 2 ∧
    oneBit.countP (fun a => accepts a contradiction) = 0 ∧
    (oneBit.map fun a => product a (tautology.map complement)).sum % 2 =
    (oneBit.map fun a => product a (contradiction.map complement)).sum % 2 := by decide

end ComputationReview.ClauseSum
