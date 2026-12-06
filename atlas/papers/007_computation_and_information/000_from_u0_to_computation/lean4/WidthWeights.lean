namespace ComputationReview.WidthWeights

/-- Truth table for the three clauses that introduce one fresh bit. -/
def forced (a b y : Bool) : Bool :=
  (!y || a || b) && (y || !a) && (y || !b)

theorem forced_iff (a b y : Bool) : forced a b y = true ↔ y = (a || b) := by
  cases a <;> cases b <;> cases y <;> decide

/-- The first literal initializes the accumulated OR. One fresh bit is
    produced per middle literal. The final two literals need no fresh bit. -/
def aux (seen : Bool) : List Bool → List Bool
  | [] => []
  | b :: rest => (seen || b) :: aux (seen || b) rest

def Chain (seen : Bool) : List Bool → List Bool → Prop
  | [], [] => True
  | b :: rest, y :: ys => forced seen b y = true ∧ Chain y rest ys
  | _, _ => False

theorem chain_iff (seen : Bool) (middle ys : List Bool) :
    Chain seen middle ys ↔ ys = aux seen middle := by
  induction middle generalizing seen ys with
  | nil => cases ys <;> simp [Chain, aux]
  | cons b rest ih =>
    cases ys with
    | nil => simp [Chain, aux]
    | cons y tail =>
      simp only [Chain, forced_iff, aux, List.cons.injEq]
      constructor <;> rintro ⟨rfl, h⟩
      · exact ⟨rfl, (ih _ _).mp h⟩
      · exact ⟨rfl, (ih _ _).mpr h⟩

theorem aux_seen (tail : List Bool) :
    aux true tail = List.replicate tail.length true := by
  induction tail with
  | nil => rfl
  | cons b rest ih => simp [aux, List.replicate_succ, ih]

theorem aux_after_zeros (n : Nat) (tail : List Bool) :
    aux false (List.replicate n false ++ tail) = List.replicate n false ++ aux false tail := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, aux, ih]

theorem first_middle_mark (before : Nat) (rest : List Bool) :
    aux false (List.replicate before false ++ true :: rest) =
      List.replicate before false ++ List.replicate (rest.length + 1) true := by
  simp [aux_after_zeros, aux, aux_seen, List.replicate_succ]

theorem last_two_only (width : Nat) :
    aux false (List.replicate width false) = List.replicate width false := by
  simpa [aux] using aux_after_zeros width []

/-- A four-color vertex has one auxiliary bit reporting its first two colors. -/
def early (color : Fin 4) : Bool := decide (color.val < 2)

theorem triangle_needs_extra (a b c : Fin 4) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    early a || early b || early c = true := by
  revert ab bc ac
  revert a b c
  decide

end ComputationReview.WidthWeights
