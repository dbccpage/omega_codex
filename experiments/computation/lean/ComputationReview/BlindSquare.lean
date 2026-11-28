import Init

namespace ComputationReview.BlindSquare

def words : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

theorem words_length (k : Nat) : (words k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem one_constant_suffix (b : Bool) (k : Nat) :
    (words k).countP (fun xs => xs.all (· == b)) = 1 := by
  induction k with
  | zero => cases b <;> decide
  | succ k ih =>
    cases b <;> simp [words, List.countP_map, List.countP_append, Function.comp_def] at ih ⊢ <;> assumption

def mixed : List Bool → Bool
  | [] => false
  | b::bs => !(bs.all (· == b))

theorem mixed_count (k : Nat) : (words (k+1)).countP mixed = 2^(k+1)-2 := by
  simp only [words,List.countP_append,List.countP_map,Function.comp_def,mixed]
  have h (b : Bool) : (words k).countP (fun xs => !(xs.all (· == b))) = 2^k - 1 := by
    have he := List.length_eq_countP_add_countP (l := words k) (fun xs => xs.all (· == b))
    have flip (x : Bool) : decide (¬ x = true) = !x := by cases x <;> rfl
    simp only [words_length, one_constant_suffix, flip] at he
    omega
  rw [h false,h true,Nat.pow_succ]
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  omega

def candidates21 (a y : Fin 21) : List Nat :=
  (List.range 21).filter fun z => decide (Nat.gcd z 21 = 1 ∧ (a.val*z)^2 % 21 = y.val^2 % 21)

def proper21 (a z y : Nat) : Bool :=
  let d := Nat.gcd ((a*z % 21 + 21 - y) % 21) 21
  decide (1 < d ∧ d < 21)

set_option maxRecDepth 8192 in
theorem blind_transcript_21 : ∀ a y : Fin 21, Nat.gcd a.val 21 = 1 → Nat.gcd y.val 21 = 1 →
    (candidates21 a y).length = 4 ∧ (candidates21 a y).countP (fun z => proper21 a.val z y.val) = 2 := by decide

theorem leaked_product_21 (a z : Nat) : proper21 a z (a*z % 21) = false := by
  simp [proper21]

end ComputationReview.BlindSquare

