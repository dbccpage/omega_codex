/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeFourth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Fourth discharge: two-term closed form, bra-once map, one swap

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/fourth/claim_ledger.md` rows D11, D17, D18,
`lean4/Fourth/Rename.lean` (`size_rename4`, `legal_rename4`) on one state.

Task: count the free two-term writings of round `r`, and match bra-once by an index shift.
Comparison class: indices `i ≤ r`, sent to `(1 + i, r - i)` and to `(1 + i, r - i + 1)`.
Cost measure: the number of writings. Ordered count is `r + 1`.
The two free counts sum to `r + 2`.
The swap of names `0` and `1` keeps size and legality on one counted state.
Sequences to offsets `i`, `j` number `paths i j`, equal to `choose (i + j) i`.
Round sizes double. Through round 100, `sumPow 100 + 1 = pow2 101`.
Core Lean only. No Mathlib.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeFourth

def orderedCount (r : Nat) : Nat := r + 1

def freeCount (r : Nat) : Nat := (r + 1) / 2 + 1

def freeBra (r : Nat) : Nat := r / 2 + 1

theorem ordered_index (r : Nat) : (List.range (r + 1)).length = orderedCount r := by
  simp [orderedCount]

/-- Task: add the two free two-term counts at round `r`.
Comparison class: free writings and bra-once writings indexed by `i ≤ r`.
Cost measure: the number of writings. The sum is `r + 2`. -/
theorem closed_form_sum (r : Nat) : freeCount r + freeBra r = r + 2 := by
  unfold freeCount freeBra
  have hmod := Nat.mod_two_eq_zero_or_one r
  cases hmod with
  | inl he =>
    have hdiv : r = 2 * (r / 2) := by
      have hd := Nat.div_add_mod r 2
      rw [he] at hd
      omega
    have hone : (r + 1) / 2 = r / 2 := by
      rw [hdiv]
      omega
    rw [hone]
    omega
  | inr ho =>
    have hdiv : r = 2 * (r / 2) + 1 := by
      have hd := Nat.div_add_mod r 2
      rw [ho] at hd
      omega
    have hone : (r + 1) / 2 = r / 2 + 1 := by
      rw [hdiv]
      omega
    rw [hone]
    omega

def anchored (r i : Nat) : Nat × Nat := (1 + i, r - i)

def anchoredBra (r i : Nat) : Nat × Nat := (1 + i, r - i + 1)

theorem bra_once_shift (r i : Nat) (_hi : i ≤ r) :
    (anchoredBra r i).1 = (anchored r i).1 ∧
    (anchoredBra r i).2 = (anchored r i).2 + 1 := by
  exact ⟨rfl, rfl⟩

theorem bra_once_injective (r i j : Nat) (_hi : i ≤ r) (_hj : j ≤ r)
    (h : anchoredBra r i = anchoredBra r j) : i = j := by
  unfold anchoredBra at h
  have h1 : 1 + i = 1 + j := congrArg Prod.fst h
  omega

/-- Indices `i ≤ r` match bra-once pairs one-to-one, and the second component is one higher. -/
theorem bra_once_bijection (r i j : Nat) (hi : i ≤ r) (hj : j ≤ r) :
    (anchoredBra r i = anchoredBra r j ↔ i = j) ∧
    (anchoredBra r i).2 = (anchored r i).2 + 1 := by
  refine ⟨?_, (bra_once_shift r i hi).2⟩
  constructor
  · intro h
    exact bra_once_injective r i j hi hj h
  · intro h
    subst h
    rfl

theorem bra_once_inverse (r i : Nat) (hi : i ≤ r) :
    anchored r i = ((anchoredBra r i).1, (anchoredBra r i).2 - 1) := by
  unfold anchored anchoredBra
  apply Prod.ext
  · rfl
  · omega

def sumSucc : Nat → Nat
  | 0 => 0
  | n + 1 => sumSucc n + (n + 1)

theorem sumSucc_double : ∀ n, 2 * sumSucc n = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
    rw [sumSucc, Nat.mul_add, sumSucc_double n]
    have h : n * (n + 1) + 2 * (n + 1) = (n + 2) * (n + 1) := by
      rw [← Nat.add_mul]
    rw [h]
    exact Nat.mul_comm (n + 2) (n + 1)

theorem ordered_sum_through_100 : sumSucc 101 = 5151 := by
  have h := sumSucc_double 101
  have h2 : (101 : Nat) * 102 = 2 * 5151 := by decide
  omega

/-! One counted state. Names `0` and `1`. Multiplicities are stored on those names. -/

def swapName : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n => n

structure Four where
  a : Nat
  b : Nat
  m01 : Nat
  m10 : Nat
  m00 : Nat
  m11 : Nat
deriving DecidableEq

def size (s : Four) : Nat := 2 + s.m01 + s.m10 + s.m00 + s.m11

def legal (s : Four) : Prop := s.m00 = 0 ∧ s.m11 = 0 ∧ s.a ≠ s.b

/-- `M'(u, v) = M(π u, π v)` for the swap of `0` and `1`. -/
def renameSwap (s : Four) : Four where
  a := swapName s.a
  b := swapName s.b
  m01 := s.m10
  m10 := s.m01
  m00 := s.m11
  m11 := s.m00

def given4 : Four := { a := 0, b := 1, m01 := 1, m10 := 0, m00 := 0, m11 := 0 }

/-- State headline on this writing: two names, size three. -/
theorem given_state_size :
    size given4 = 3 ∧ given4.a = 0 ∧ given4.b = 1 ∧ legal given4 := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · decide
  · unfold legal given4
    refine ⟨rfl, rfl, ?_⟩
    decide

def addBra (s : Four) : Four := { s with m10 := s.m10 + 1 }

def addDiag (s : Four) : Four := { s with m00 := s.m00 + 1 }

/-- Step headline on this writing: one added `bra` raises size by one and stays legal. -/
theorem add_bra_raises_size :
    size (addBra given4) = size given4 + 1 ∧ legal (addBra given4) ∧ addBra given4 ≠ given4 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · unfold legal addBra given4
    refine ⟨rfl, rfl, ?_⟩
    decide
  · decide

/-- Answers headline on this writing: a diagonal multiplicity is not legal; adding `bra` is. -/
theorem answers_diag_blocks :
    legal given4 ∧ ¬ legal (addDiag given4) ∧ legal (addBra given4) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold legal given4
    refine ⟨rfl, rfl, ?_⟩
    decide
  · intro h
    unfold legal addDiag given4 at h
    exact False.elim (Nat.succ_ne_zero 0 h.1)
  · unfold legal addBra given4
    refine ⟨rfl, rfl, ?_⟩
    decide

/-- Rename headline on this one state: the swap keeps size and legality. Names move `0` with `1`. -/
theorem swap_preserves_size_and_legal :
    size (renameSwap given4) = size given4 ∧
    legal given4 ∧
    legal (renameSwap given4) ∧
    (renameSwap given4).a = 1 ∧
    (renameSwap given4).b = 0 ∧
    (renameSwap given4).m10 = given4.m01 ∧
    (renameSwap given4).m01 = given4.m10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · decide
  · unfold legal given4
    refine ⟨rfl, rfl, ?_⟩
    decide
  · unfold legal renameSwap swapName given4
    refine ⟨rfl, rfl, ?_⟩
    decide
  · unfold renameSwap swapName given4
    rfl
  · unfold renameSwap swapName given4
    rfl

/-! Lattice sequence count, and the doubled round sizes through round 100. -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_step (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_zero : ∀ n : Nat, choose n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem choose_gt : ∀ n k : Nat, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    rw [choose_step, choose_gt n k (by omega), choose_gt n (k + 1) (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [choose_step, choose_self n, choose_gt n (n + 1) (by omega)]

def paths : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, j + 1 => paths 0 j
  | i + 1, 0 => paths i 0
  | i + 1, j + 1 => paths (i + 1) j + paths i (j + 1)
termination_by i j => i + j

/-- Task: count sequences to a pair `(1 + i, j)`.
Comparison class: lattice paths `paths i j`.
Cost measure: the number of sequences. That number is `choose (i + j) i`. -/
theorem paths_eq_choose (i j : Nat) : paths i j = choose (i + j) i := by
  fun_induction paths i j
  · rfl
  · rename_i j ih
    rw [ih, Nat.zero_add, Nat.zero_add, choose_zero j, choose_zero (j + 1)]
  · rename_i i ih
    rw [ih, Nat.add_zero, Nat.add_zero, choose_self, choose_self]
  · rename_i i j ih1 ih2
    rw [ih1, ih2]
    have h1 : (i + 1) + j = i + j + 1 := by omega
    have h2 : i + (j + 1) = i + j + 1 := by omega
    have h3 : (i + 1) + (j + 1) = (i + j + 1) + 1 := by omega
    rw [h1, h2, h3, choose_step (i + j + 1) i]
    omega

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

def sumPow : Nat → Nat
  | 0 => 1
  | n + 1 => sumPow n + pow2 (n + 1)

theorem per_round (r : Nat) : pow2 (r + 1) = 2 * pow2 r := rfl

theorem sumPow_closed : ∀ n, sumPow n + 1 = pow2 (n + 1)
  | 0 => rfl
  | n + 1 => by
    have ih := sumPow_closed n
    rw [sumPow, Nat.add_assoc, Nat.add_comm (pow2 (n + 1)) 1, ← Nat.add_assoc, ih, ← Nat.two_mul]
    exact (per_round (n + 1)).symm

theorem through_round_100 : sumPow 100 + 1 = pow2 101 :=
  sumPow_closed 100

/-- The bra-once map keeps the first index at `1 + i`. -/
theorem bra_commutes_index (r i : Nat) (hi : i ≤ r) :
    (anchoredBra r i).1 = 1 + i ∧ (anchored r i).1 = 1 + i := by
  cases hi <;> exact ⟨rfl, rfl⟩

end WitnessedDifference.H3DischargeFourth
