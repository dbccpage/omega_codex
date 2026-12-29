import WitnessedDifference.DiscreteFisher

/-! The Fisher stencil on a cyclic word. Changing the chosen base point rotates the word
and preserves its energy, so the pointed formula applies at the seam as well. -/
namespace WitnessedDifference.CyclicFisher

open WitnessedDifference.DiscreteFisher

def chain (a : Int) : List Int → Int → Int
  | [], b => pair a b
  | x::xs, b => pair a x + chain x xs b

def ring (a : Int) (rest : List Int) := chain a rest a

theorem chain_snoc (a b c : Int) (xs : List Int) :
    chain a (xs ++ [b]) c = chain a xs b + pair b c := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change pair a x + chain x (xs++[b]) c = (pair a x + chain x xs b) + pair b c
    rw [ih, Int.add_assoc]

theorem ring_rotate (a b : Int) (xs : List Int) : ring a (b::xs) = ring b (xs++[a]) := by
  change pair a b + chain b xs a = chain b (xs++[a]) b
  rw [chain_snoc, Int.add_comm]

/-- q is the next site, p the preceding one, and the middle list has any length. -/
theorem ring_step (p c q e : Int) (middle : List Int) :
    ring (c+e) (q::(middle++[p])) - ring c (q::(middle++[p])) =
      -2*e*(p+q-2*c) + 2*(e*e) := by
  change (pair (c+e) q + chain q (middle++[p]) (c+e)) -
      (pair c q + chain q (middle++[p]) c) = _
  rw [chain_snoc, chain_snoc]
  unfold pair
  poly

/-- Record a rational density slope as a numerator and a positive denominator. -/
def Slope (p c q num den : Int) :=
  0 < den ∧ num * (2*c) = den * (-8*(p+q-2*c))

theorem slope_iff (p c q num den : Int) :
    Slope p c q num den ↔ 0 < den ∧ num*c = den * (-4*(p+q-2*c)) := by
  have left : num*(2*c) = (num*c)+(num*c) := by
    rw [show 2*c=c+c by omega, Int.mul_add]
  have right : den*(-8*(p+q-2*c)) = den*(-4*(p+q-2*c)) + den*(-4*(p+q-2*c)) := by
    rw [← Int.mul_add, ← Int.add_mul]
    rfl
  unfold Slope
  rw [left, right]
  constructor
  · rintro ⟨h,eq⟩
    exact ⟨h, by omega⟩
  · rintro ⟨h,eq⟩
    exact ⟨h, by rw [eq]⟩

theorem positive_site_slope (p c q : Int) (hc : 0 < c) : Slope p c q (-4*(p+q-2*c)) c := by
  rw [slope_iff]
  exact ⟨hc, Int.mul_comm ..⟩

theorem zero_site_ambiguous : Slope 0 0 0 0 1 ∧ Slope 0 0 0 1 1 := by unfold Slope; decide

def squares (xs : List Int) : Int := (xs.map (fun v => v*v)).sum
def row (a : Int) (vs : List Int) : Int := (vs.map (fun v => (a-v)*(a-v))).sum

theorem row_moments (a : Int) (vs : List Int) :
    row a vs = (vs.length : Int)*(a*a)-2*(a*vs.sum)+squares vs := by
  induction vs with
  | nil => simp [row,squares]
  | cons v vs ih =>
    change (a-v)*(a-v) + row a vs = _
    rw [ih]
    simp only [squares,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
    simp only [mul_two_sum, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
      Int.neg_neg, Int.neg_add, Int.mul_assoc, Int.mul_comm, Int.mul_one]
    omega

theorem two_list_moments (us vs : List Int) :
    (us.map (fun u => row u vs)).sum =
      (vs.length : Int)*squares us - 2*(us.sum*vs.sum) + (us.length : Int)*squares vs := by
  induction us with
  | nil => simp [squares]
  | cons u us ih =>
    rw [List.map_cons,List.sum_cons,ih,row_moments]
    simp only [squares,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
    poly

/-- The raw variety sum over one fixed neighbour index, with integer view entries. -/
theorem particle_variance (vs : List Int) :
    (vs.map (fun u => row u vs)).sum =
      2*((vs.length : Int)*squares vs) - 2*(vs.sum*vs.sum) := by
  rw [two_list_moments]
  omega

/-- Twice the two raw moments for a column with signed entries -a and b.
The remaining entries are zero. Common denominators can be cleared before evaluation. -/
def gapColumn (n a b : Int) := 2*n*(a*a+b*b) - 2*pair a b

theorem two_neighbour_column (padding : Nat) (a b : Int) :
    let vs := -a :: b :: List.replicate padding (0 : Int)
    (vs.map (fun u => row u vs)).sum = gapColumn (padding+2 : Nat) a b := by
  dsimp only
  rw [particle_variance]
  simp [squares, gapColumn, pair, List.map_replicate]
  simp only [mul_two_sum, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg,
    Int.neg_neg, Int.neg_add, Int.mul_assoc, Int.mul_comm, Int.mul_one]
  omega

def gapWalk (n a : Int) : List Int → Int → Int
  | [], b => gapColumn n a b
  | x::xs, b => gapColumn n a x + gapWalk n x xs b

theorem gap_walk_sum (n a b : Int) (xs : List Int) :
    gapWalk n a xs b = 2*n*(a*a + b*b + 2*squares xs) - 2*chain a xs b := by
  induction xs generalizing a with
  | nil => simp [gapWalk,chain,gapColumn,squares]
  | cons x xs ih =>
    change gapColumn n a x + gapWalk n x xs b = _
    rw [ih]
    simp only [gapColumn,chain,squares,List.map_cons,List.sum_cons]
    poly

theorem two_neighbour_ring (n a : Int) (xs : List Int) :
    gapWalk n a xs a = 4*n*squares (a::xs) - 2*ring a xs := by
  rw [gap_walk_sum]
  simp only [ring,squares,List.map_cons,List.sum_cons]
  poly

/-- The (unnormalized) sum over all ordered pairs for a column of particle views. -/
def columnVariety (vs : List Int) := (vs.map (fun u => row u vs)).sum

theorem column_permutation {us vs : List Int} (p : us.Perm vs) :
    columnVariety us = columnVariety vs := by
  unfold columnVariety
  have sum_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp only [List.sum_cons, ih]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [particle_variance, particle_variance, p.length_eq, sum_perm p]
  have hs : squares us = squares vs := sum_perm (p.map (fun v => v*v))
  rw [hs]

/-- Invisible particles have zero view but contribute when paired with a visible
particle. Restricting both indices to the visible list discards this exact term. -/
theorem outside_horizon_correction (active : List Int) (outside : Nat) :
    columnVariety (active ++ List.replicate outside 0) =
      columnVariety active + 2*(outside : Int)*squares active := by
  unfold columnVariety
  rw [particle_variance, particle_variance]
  simp [squares, List.map_append, List.map_replicate, Int.add_mul]
  poly

theorem annulus_restriction_exact_iff (active : List Int) (outside : Nat) :
    columnVariety (active ++ List.replicate outside 0) = columnVariety active ↔
      outside = 0 ∨ squares active = 0 := by
  rw [outside_horizon_correction]
  constructor
  · intro h
    have zero := Int.add_left_cancel (h.trans (Int.add_zero _).symm)
    rcases Int.mul_eq_zero.mp zero with factor | sum
    · rcases Int.mul_eq_zero.mp factor with two | count
      · exact False.elim ((by decide : (2 : Int) ≠ 0) two)
      · exact Or.inl (Int.ofNat.inj count)
    · exact Or.inr sum
  · rintro (h | h) <;> simp [h]

theorem one_visible_one_outside :
    columnVariety [1,0] = 2 ∧ columnVariety [1] = 0 := by decide

end WitnessedDifference.CyclicFisher
