import Std

namespace ComputationReview.OccupationCutoff

/-- Coefficient of each power of the single formal variable. -/
abbrev Coefficients := Nat → Int

def create (v : Coefficients) : Coefficients
  | 0 => 0
  | n + 1 => v n

def lower (k : Int) (v : Coefficients) (n : Nat) : Int :=
  k * ((n : Int) + 1) * v (n + 1)

def cut (cap : Nat) (v : Coefficients) (n : Nat) : Int :=
  if n ≤ cap then v n else 0

def truncated (cap : Nat) (op : Coefficients → Coefficients) (v : Coefficients) : Coefficients :=
  cut cap (op (cut cap v))

def commutator (d c : Coefficients → Coefficients) (v : Coefficients) (n : Nat) : Int :=
  d (c v) n - c (d v) n

/-- Multiplication by t followed by k times differentiation, less the reverse product. -/
theorem full_commutator (k : Int) (v : Coefficients) (n : Nat) :
    commutator (lower k) create v n = k * v n := by
  cases n <;> simp [commutator, lower, create, Int.mul_add, Int.add_mul] <;> omega

/-- Inserting the occupancy projection between the two operations changes the top row. -/
theorem cutoff_commutator (k : Int) (cap : Nat) (v : Coefficients) (n : Nat) (live : n ≤ cap) :
    commutator (truncated cap (lower k)) (truncated cap create) v n =
      if n = cap then -(k * (n : Int)) * v n else k * v n := by
  cases n with
  | zero =>
    by_cases top : cap = 0
    · subst cap
      simp [commutator, truncated, cut, create, lower]
    · have up : 1 ≤ cap := by omega
      simp [commutator, truncated, cut, create, lower, up, Ne.symm top]
  | succ n =>
    have prev : n ≤ cap := by omega
    by_cases top : n + 1 = cap
    · subst cap
      have outside : ¬ n + 1 + 1 ≤ n + 1 := by omega
      simp [commutator, truncated, cut, create, lower, outside, Int.neg_mul]
    · have inside : n + 1 + 1 ≤ cap := by omega
      simp [commutator, truncated, cut, create, lower, inside, live, prev, top,
        Int.mul_add, Int.add_mul] <;> omega

/-- For nonzero k the two computations agree on every input at exactly the interior rows. -/
theorem agrees_on_all_iff (k : Int) (hk : k ≠ 0) (cap n : Nat) (live : n ≤ cap) :
    (∀ v, commutator (truncated cap (lower k)) (truncated cap create) v n =
      commutator (lower k) create v n) ↔ n < cap := by
  constructor
  · intro same
    apply Decidable.byContradiction
    intro h
    have top : n = cap := by omega
    have eqn := same (fun j => if j = n then 1 else 0)
    rw [cutoff_commutator k cap _ n live, full_commutator, if_pos top] at eqn
    simp only [ite_true, Int.mul_one] at eqn
    have prod : k * ((n : Int) + 1) = 0 := by rw [Int.mul_add, Int.mul_one]; omega
    rcases Int.mul_eq_zero.mp prod with hzero | hzero
    · exact hk hzero
    · omega
  · intro interior v
    rw [cutoff_commutator k cap v n live, full_commutator, if_neg (by omega)]

end ComputationReview.OccupationCutoff
