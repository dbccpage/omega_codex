import Init

namespace Chalmers.GhzBellSeparation

structure LocalStrategy where
  a0 : Bool
  a1 : Bool
  b0 : Bool
  b1 : Bool
  c : Bool
  deriving DecidableEq, Repr

def b2n (b : Bool) : Nat :=
  if b then 1 else 0

def cond00 (s : LocalStrategy) : Bool :=
  s.a0 == s.b0

def cond01 (s : LocalStrategy) : Bool :=
  Bool.xor (Bool.xor s.a0 s.b1) s.c == false

def cond10 (s : LocalStrategy) : Bool :=
  s.a1 == s.b0

def cond11 (s : LocalStrategy) : Bool :=
  Bool.xor (Bool.xor s.a1 s.b1) s.c == true

def ghzTargetParity (x y : Bool) : Bool :=
  x && y

def strategyWinsOnInput (s : LocalStrategy) (x y : Bool) : Bool :=
  let a := if x then s.a1 else s.a0
  let b := if y then s.b1 else s.b0
  let lhs := if y then Bool.xor (Bool.xor a b) s.c else Bool.xor a b
  lhs == ghzTargetParity x y

def strategyWins (s : LocalStrategy) : Nat :=
  b2n (cond00 s) + b2n (cond01 s) + b2n (cond10 s) + b2n (cond11 s)

theorem strategy_conditions_match_target_parity (s : LocalStrategy) :
    strategyWinsOnInput s false false = cond00 s ∧
    strategyWinsOnInput s false true = cond01 s ∧
    strategyWinsOnInput s true false = cond10 s ∧
    strategyWinsOnInput s true true = cond11 s := by
  cases s with
  | mk a0 a1 b0 b1 c =>
      cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c <;> decide

def bools : List Bool := [false, true]

def allLocalStrategies : List LocalStrategy :=
  bools.foldr (fun a0 acc0 =>
    bools.foldr (fun a1 acc1 =>
      bools.foldr (fun b0 acc2 =>
        bools.foldr (fun b1 acc3 =>
          bools.foldr (fun c acc4 =>
            LocalStrategy.mk a0 a1 b0 b1 c :: acc4) acc3) acc2) acc1) acc0) []

theorem all_local_strategies_count : allLocalStrategies.length = 32 := by
  decide

theorem all_local_strategies_complete (s : LocalStrategy) : s ∈ allLocalStrategies := by
  cases s with
  | mk a0 a1 b0 b1 c =>
      cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c <;> decide

theorem all_local_strategies_bounded_bool :
    allLocalStrategies.all (fun s => decide (strategyWins s ≤ 3)) = true := by
  decide

theorem local_strategy_wins_le_three (s : LocalStrategy) : strategyWins s ≤ 3 := by
  cases s with
  | mk a0 a1 b0 b1 c =>
      cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c <;> decide

theorem local_strategy_three_attained :
    strategyWins ⟨false, false, false, false, false⟩ = 3 := by
  decide

theorem no_local_strategy_wins_all_four :
    ¬ ∃ s : LocalStrategy,
      cond00 s = true ∧ cond01 s = true ∧ cond10 s = true ∧ cond11 s = true := by
  intro ⟨s, h00, h01, h10, h11⟩
  have hle : strategyWins s ≤ 3 := local_strategy_wins_le_three s
  have heq : strategyWins s = 4 := by
    unfold strategyWins
    rw [h00, h01, h10, h11]
    rfl
  rw [heq] at hle
  exact Nat.not_succ_le_self 3 hle

structure SequentialProbeStrategy where
  a : Bool → Bool
  b : Bool → Bool → Bool
  c : Bool → Bool

def sequentialProbeWinsOnInput (sp : SequentialProbeStrategy) (x y : Bool) : Bool :=
  let outA := sp.a x
  let outB := sp.b x y
  let outC := sp.c x
  let lhs := if y then Bool.xor (Bool.xor outA outB) outC else Bool.xor outA outB
  lhs == ghzTargetParity x y

def canonicalSequentialProbe : SequentialProbeStrategy where
  a _ := false
  b _ _ := false
  c x := x

theorem sequential_travelling_probe_wins_all_four :
    ∀ x y : Bool, sequentialProbeWinsOnInput canonicalSequentialProbe x y = true := by
  intro x y
  cases x <;> cases y <;> decide

def sumStrategyWins : List (LocalStrategy × Nat) → Nat
  | [] => 0
  | sw :: rest => sw.2 * strategyWins sw.1 + sumStrategyWins rest

def sumStrategyWeights : List (LocalStrategy × Nat) → Nat
  | [] => 0
  | sw :: rest => sw.2 + sumStrategyWeights rest

def totalWins (ws : List (LocalStrategy × Nat)) : Nat :=
  sumStrategyWins ws

def totalWeight (ws : List (LocalStrategy × Nat)) : Nat :=
  4 * sumStrategyWeights ws

theorem weighted_strategy_wins_le_three_mul (ws : List (LocalStrategy × Nat)) :
    sumStrategyWins ws ≤ 3 * sumStrategyWeights ws := by
  induction ws with
  | nil => decide
  | cons sw rest ih =>
      simp only [sumStrategyWins, sumStrategyWeights, Nat.mul_add]
      have hhead : sw.2 * strategyWins sw.1 ≤ sw.2 * 3 :=
        Nat.mul_le_mul_left sw.2 (local_strategy_wins_le_three sw.1)
      have hcomm : sw.2 * 3 = 3 * sw.2 := Nat.mul_comm sw.2 3
      exact Nat.add_le_add (hcomm ▸ hhead) ih

theorem weighted_convex_ghz_bound (ws : List (LocalStrategy × Nat)) :
    4 * totalWins ws ≤ 3 * totalWeight ws := by
  unfold totalWins totalWeight
  have hbase : 4 * sumStrategyWins ws ≤ 4 * (3 * sumStrategyWeights ws) :=
    Nat.mul_le_mul_left 4 (weighted_strategy_wins_le_three_mul ws)
  have hswap : 4 * (3 * sumStrategyWeights ws) = 3 * (4 * sumStrategyWeights ws) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 4 3, Nat.mul_assoc]
  exact hswap ▸ hbase

def AllNonNegWeights : List (LocalStrategy × Int) → Prop
  | [] => True
  | sw :: rest => 0 ≤ sw.2 ∧ AllNonNegWeights rest

def sumStrategyWinsInt : List (LocalStrategy × Int) → Int
  | [] => 0
  | sw :: rest => sw.2 * Int.ofNat (strategyWins sw.1) + sumStrategyWinsInt rest

def sumStrategyWeightsInt : List (LocalStrategy × Int) → Int
  | [] => 0
  | sw :: rest => sw.2 + sumStrategyWeightsInt rest

def totalWinsInt (ws : List (LocalStrategy × Int)) : Int :=
  sumStrategyWinsInt ws

def totalWeightInt (ws : List (LocalStrategy × Int)) : Int :=
  4 * sumStrategyWeightsInt ws

theorem weighted_strategy_wins_int_le_three_mul
    (ws : List (LocalStrategy × Int)) (hnn : AllNonNegWeights ws) :
    sumStrategyWinsInt ws ≤ 3 * sumStrategyWeightsInt ws := by
  induction ws with
  | nil => decide
  | cons sw rest ih =>
      simp only [AllNonNegWeights] at hnn
      simp only [sumStrategyWinsInt, sumStrategyWeightsInt, Int.mul_add]
      have hs : Int.ofNat (strategyWins sw.1) ≤ (3 : Int) :=
        Int.ofNat_le.mpr (local_strategy_wins_le_three sw.1)
      have hhead : sw.2 * Int.ofNat (strategyWins sw.1) ≤ sw.2 * 3 :=
        Int.mul_le_mul_of_nonneg_left hs hnn.1
      have hcomm : sw.2 * (3 : Int) = 3 * sw.2 := Int.mul_comm sw.2 3
      exact Int.add_le_add (hcomm ▸ hhead) (ih hnn.2)

theorem weighted_convex_ghz_bound_int
    (ws : List (LocalStrategy × Int)) (hnn : AllNonNegWeights ws) :
    4 * totalWinsInt ws ≤ 3 * totalWeightInt ws := by
  unfold totalWinsInt totalWeightInt
  have hbase : 4 * sumStrategyWinsInt ws ≤ 4 * (3 * sumStrategyWeightsInt ws) :=
    Int.mul_le_mul_of_nonneg_left (weighted_strategy_wins_int_le_three_mul ws hnn) (by decide)
  have hswap : 4 * (3 * sumStrategyWeightsInt ws) = 3 * (4 * sumStrategyWeightsInt ws) := by
    rw [← Int.mul_assoc, Int.mul_comm (4 : Int) 3, Int.mul_assoc]
  exact hswap ▸ hbase

structure QSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace QSqrt2

def zero : QSqrt2 := ⟨0, 0⟩
def one : QSqrt2 := ⟨1, 0⟩
def sqrt2 : QSqrt2 := ⟨0, 1⟩
def ofInt (n : Int) : QSqrt2 := ⟨n, 0⟩

def add (x y : QSqrt2) : QSqrt2 :=
  ⟨x.a + y.a, x.b + y.b⟩

def neg (x : QSqrt2) : QSqrt2 :=
  ⟨-x.a, -x.b⟩

def sub (x y : QSqrt2) : QSqrt2 :=
  add x (neg y)

def mul (x y : QSqrt2) : QSqrt2 :=
  ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

def isNonNeg (x : QSqrt2) : Bool :=
  if decide (0 ≤ x.a) then
    if decide (0 ≤ x.b) then true
    else decide (2 * x.b * x.b ≤ x.a * x.a)
  else
    if decide (0 ≤ x.b) then decide (x.a * x.a ≤ 2 * x.b * x.b)
    else false

def isPos (x : QSqrt2) : Bool :=
  isNonNeg x && decide (x ≠ zero)

def leBool (x y : QSqrt2) : Bool :=
  isNonNeg (sub y x)

def ltBool (x y : QSqrt2) : Bool :=
  isPos (sub y x)

def IsNonNeg (x : QSqrt2) : Prop :=
  isNonNeg x = true

def IsPos (x : QSqrt2) : Prop :=
  isPos x = true

def Le (x y : QSqrt2) : Prop :=
  leBool x y = true

def Lt (x y : QSqrt2) : Prop :=
  ltBool x y = true

instance (x : QSqrt2) : Decidable (IsNonNeg x) := by
  unfold IsNonNeg
  infer_instance

instance (x : QSqrt2) : Decidable (IsPos x) := by
  unfold IsPos
  infer_instance

instance (x y : QSqrt2) : Decidable (Le x y) := by
  unfold Le
  infer_instance

instance (x y : QSqrt2) : Decidable (Lt x y) := by
  unfold Lt
  infer_instance

theorem sqrt2_sq : mul sqrt2 sqrt2 = ofInt 2 := by
  decide

theorem add_comm (x y : QSqrt2) : add x y = add y x := by
  cases x with
  | mk xa xb =>
      cases y with
      | mk ya yb =>
          simp only [add, Int.add_comm]

theorem add_assoc (x y z : QSqrt2) : add (add x y) z = add x (add y z) := by
  cases x with
  | mk xa xb =>
      cases y with
      | mk ya yb =>
          cases z with
          | mk za zb =>
              simp only [add, Int.add_assoc]

theorem add_left_neg (x : QSqrt2) : add (neg x) x = zero := by
  cases x with
  | mk xa xb =>
      simp only [add, neg, zero, Int.add_left_neg]

theorem mul_comm (x y : QSqrt2) : mul x y = mul y x := by
  cases x with
  | mk xa xb =>
      cases y with
      | mk ya yb =>
          simp only [mul]
          have h1 : xa * ya + 2 * xb * yb = ya * xa + 2 * yb * xb := by
            rw [Int.mul_comm xa ya, Int.mul_assoc 2 xb yb, Int.mul_comm xb yb, ← Int.mul_assoc 2 yb xb]
          have h2 : xa * yb + xb * ya = ya * xb + yb * xa := by
            rw [Int.mul_comm xa yb, Int.mul_comm xb ya, Int.add_comm]
          rw [h1, h2]

theorem mul_one (x : QSqrt2) : mul x one = x := by
  cases x with
  | mk xa xb =>
      simp only [mul, one, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]

theorem left_distrib (x y z : QSqrt2) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with
  | mk xa xb =>
      cases y with
      | mk ya yb =>
          cases z with
          | mk za zb =>
              simp only [mul, add, Int.mul_add]
              have h1 :
                  xa * ya + xa * za + (2 * xb * yb + 2 * xb * zb) =
                    xa * ya + 2 * xb * yb + (xa * za + 2 * xb * zb) := by
                omega
              have h2 :
                  xa * yb + xa * zb + (xb * ya + xb * za) =
                    xa * yb + xb * ya + (xa * zb + xb * za) := by
                omega
              rw [h1, h2]

theorem is_non_neg_iff_cases (x : QSqrt2) :
    IsNonNeg x ↔
      (0 ≤ x.a ∧ 0 ≤ x.b) ∨
      (0 ≤ x.a ∧ ¬ 0 ≤ x.b ∧ 2 * x.b * x.b ≤ x.a * x.a) ∨
      (¬ 0 ≤ x.a ∧ 0 ≤ x.b ∧ x.a * x.a ≤ 2 * x.b * x.b) := by
  unfold IsNonNeg isNonNeg
  split
  · next ha =>
      rw [decide_eq_true_eq] at ha
      split
      · next hb =>
          rw [decide_eq_true_eq] at hb
          constructor
          · intro _
            exact Or.inl ⟨ha, hb⟩
          · intro _
            rfl
      · next hnb =>
          rw [decide_eq_true_eq] at hnb
          rw [decide_eq_true_eq]
          constructor
          · intro hsq
            exact Or.inr (Or.inl ⟨ha, hnb, hsq⟩)
          · intro h
            cases h with
            | inl h1 => exact False.elim (hnb h1.2)
            | inr h2 =>
                cases h2 with
                | inl h21 => exact h21.2.2
                | inr h22 => exact False.elim (h22.1 ha)
  · next hna =>
      rw [decide_eq_true_eq] at hna
      split
      · next hb =>
          rw [decide_eq_true_eq] at hb
          rw [decide_eq_true_eq]
          constructor
          · intro hsq
            exact Or.inr (Or.inr ⟨hna, hb, hsq⟩)
          · intro h
            cases h with
            | inl h1 => exact False.elim (hna h1.1)
            | inr h2 =>
                cases h2 with
                | inl h21 => exact False.elim (hna h21.1)
                | inr h22 => exact h22.2.2
      · next hnb =>
          rw [decide_eq_true_eq] at hnb
          constructor
          · intro hf
            exact Bool.noConfusion hf
          · intro h
            cases h with
            | inl h1 => exact False.elim (hna h1.1)
            | inr h2 =>
                cases h2 with
                | inl h21 => exact False.elim (hna h21.1)
                | inr h22 => exact False.elim (hnb h22.2.1)

end QSqrt2

structure QubitOp2 where
  m00 : QSqrt2
  m01 : QSqrt2
  m10 : QSqrt2
  m11 : QSqrt2
  deriving DecidableEq, Repr

def opEntry (op : QubitOp2) (r c : Bool) : QSqrt2 :=
  match r, c with
  | false, false => op.m00
  | false, true => op.m01
  | true, false => op.m10
  | true, true => op.m11

def mulOp (p q : QubitOp2) : QubitOp2 where
  m00 := QSqrt2.add (QSqrt2.mul p.m00 q.m00) (QSqrt2.mul p.m01 q.m10)
  m01 := QSqrt2.add (QSqrt2.mul p.m00 q.m01) (QSqrt2.mul p.m01 q.m11)
  m10 := QSqrt2.add (QSqrt2.mul p.m10 q.m00) (QSqrt2.mul p.m11 q.m10)
  m11 := QSqrt2.add (QSqrt2.mul p.m10 q.m01) (QSqrt2.mul p.m11 q.m11)

def scaleOp (k : QSqrt2) (p : QubitOp2) : QubitOp2 where
  m00 := QSqrt2.mul k p.m00
  m01 := QSqrt2.mul k p.m01
  m10 := QSqrt2.mul k p.m10
  m11 := QSqrt2.mul k p.m11

def addOp (p q : QubitOp2) : QubitOp2 where
  m00 := QSqrt2.add p.m00 q.m00
  m01 := QSqrt2.add p.m01 q.m01
  m10 := QSqrt2.add p.m10 q.m10
  m11 := QSqrt2.add p.m11 q.m11

def subOp (p q : QubitOp2) : QubitOp2 where
  m00 := QSqrt2.sub p.m00 q.m00
  m01 := QSqrt2.sub p.m01 q.m01
  m10 := QSqrt2.sub p.m10 q.m10
  m11 := QSqrt2.sub p.m11 q.m11

def unitI : QubitOp2 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
def unitZ : QubitOp2 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩
def unitX : QubitOp2 := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩

def twoIOp : QubitOp2 := scaleOp ⟨2, 0⟩ unitI
def fourIOp : QubitOp2 := scaleOp ⟨4, 0⟩ unitI
def twoZOp : QubitOp2 := scaleOp ⟨2, 0⟩ unitZ
def twoXOp : QubitOp2 := scaleOp ⟨2, 0⟩ unitX

def twoDOp : QubitOp2 :=
  scaleOp QSqrt2.sqrt2 (subOp unitZ unitX)

def twoBreidbartOp : QubitOp2 :=
  scaleOp QSqrt2.sqrt2 (addOp unitX unitZ)

theorem two_d_axis_involution : mulOp twoDOp twoDOp = fourIOp := by
  decide

theorem two_breidbart_axis_involution : mulOp twoBreidbartOp twoBreidbartOp = fourIOp := by
  decide

def ghzExpectation16 (opA opB opC : QubitOp2) : QSqrt2 :=
  let term (u v : Bool) : QSqrt2 :=
    QSqrt2.mul (QSqrt2.mul (opEntry opA u v) (opEntry opB u v)) (opEntry opC u v)
  QSqrt2.add
    (QSqrt2.add (term false false) (term false true))
    (QSqrt2.add (term true false) (term true true))

def aliceTwoOp (x : Bool) : QubitOp2 :=
  if x then twoDOp else twoZOp

def bobTwoOp (y : Bool) : QubitOp2 :=
  if y then twoXOp else twoZOp

def charlieTwoOp (y : Bool) : QubitOp2 :=
  if y then twoXOp else twoIOp

def ghzInputWin32 (x y : Bool) : QSqrt2 :=
  let corr := ghzExpectation16 (aliceTwoOp x) (bobTwoOp y) (charlieTwoOp y)
  if ghzTargetParity x y then
    QSqrt2.sub ⟨16, 0⟩ corr
  else
    QSqrt2.add ⟨16, 0⟩ corr

def ghzTotalWin128 : QSqrt2 :=
  QSqrt2.add
    (QSqrt2.add (ghzInputWin32 false false) (ghzInputWin32 false true))
    (QSqrt2.add (ghzInputWin32 true false) (ghzInputWin32 true true))

def ghzQuantumWinNum8 : QSqrt2 := ⟨5, 1⟩

theorem ghz_quantum_correlators_and_numerator :
    ghzExpectation16 twoZOp twoZOp twoIOp = ⟨16, 0⟩ ∧
    ghzExpectation16 twoZOp twoXOp twoXOp = ⟨0, 0⟩ ∧
    ghzExpectation16 twoDOp twoZOp twoIOp = ⟨0, 8⟩ ∧
    ghzExpectation16 twoDOp twoXOp twoXOp = ⟨0, -8⟩ ∧
    ghzInputWin32 false false = ⟨32, 0⟩ ∧
    ghzInputWin32 false true = ⟨16, 0⟩ ∧
    ghzInputWin32 true false = ⟨16, 8⟩ ∧
    ghzInputWin32 true true = ⟨16, 8⟩ ∧
    ghzTotalWin128 = QSqrt2.mul (QSqrt2.ofInt 16) ghzQuantumWinNum8 := by
  decide

theorem sqrt2_gt_one : QSqrt2.Lt QSqrt2.one QSqrt2.sqrt2 := by
  decide

theorem ghz_quantum_exceeds_local_bound :
    QSqrt2.mul ghzQuantumWinNum8 (QSqrt2.ofInt 4) = ⟨20, 4⟩ ∧
    QSqrt2.mul (QSqrt2.ofInt 3) (QSqrt2.ofInt 8) = ⟨24, 0⟩ ∧
    QSqrt2.sub
      (QSqrt2.mul ghzQuantumWinNum8 (QSqrt2.ofInt 4))
      (QSqrt2.mul (QSqrt2.ofInt 3) (QSqrt2.ofInt 8)) =
        QSqrt2.mul (QSqrt2.ofInt 4) (QSqrt2.sub QSqrt2.sqrt2 QSqrt2.one) ∧
    QSqrt2.Lt
      (QSqrt2.mul (QSqrt2.ofInt 3) (QSqrt2.ofInt 8))
      (QSqrt2.mul ghzQuantumWinNum8 (QSqrt2.ofInt 4)) := by
  decide

def ghzTargetParityBranch (s x y : Bool) : Bool :=
  if y then Bool.xor (x && y) s else false

def strategyWinsBranch (cueS : Bool) (st : LocalStrategy) : Nat :=
  let win (x y : Bool) : Nat :=
    let a := if x then st.a1 else st.a0
    let b := if y then st.b1 else st.b0
    let lhs := if y then Bool.xor (Bool.xor a b) st.c else Bool.xor a b
    b2n (lhs == ghzTargetParityBranch cueS x y)
  win false false + win false true + win true false + win true true

def ghzExpectation16Branch (cueS : Bool) (opA opB opC : QubitOp2) : QSqrt2 :=
  let term (u v : Bool) : QSqrt2 :=
    QSqrt2.mul (QSqrt2.mul (opEntry opA u v) (opEntry opB u v)) (opEntry opC u v)
  let diagSum := QSqrt2.add (term false false) (term true true)
  let offSum := QSqrt2.add (term false true) (term true false)
  if cueS then QSqrt2.sub diagSum offSum else QSqrt2.add diagSum offSum

def ghzBranchInputWin32 (cueS x y : Bool) : QSqrt2 :=
  let corr := ghzExpectation16Branch cueS (aliceTwoOp x) (bobTwoOp y) (charlieTwoOp y)
  if ghzTargetParityBranch cueS x y then
    QSqrt2.sub ⟨16, 0⟩ corr
  else
    QSqrt2.add ⟨16, 0⟩ corr

def ghzBranchTotalWin128 (cueS : Bool) : QSqrt2 :=
  QSqrt2.add
    (QSqrt2.add (ghzBranchInputWin32 cueS false false) (ghzBranchInputWin32 cueS false true))
    (QSqrt2.add (ghzBranchInputWin32 cueS true false) (ghzBranchInputWin32 cueS true true))

def ghzUnconditionedMixWin256 : QSqrt2 :=
  let sumFixedTarget (cueS : Bool) : QSqrt2 :=
    let cell (x y : Bool) : QSqrt2 :=
      let corr := ghzExpectation16Branch cueS (aliceTwoOp x) (bobTwoOp y) (charlieTwoOp y)
      if ghzTargetParity x y then QSqrt2.sub ⟨16, 0⟩ corr else QSqrt2.add ⟨16, 0⟩ corr
    QSqrt2.add (QSqrt2.add (cell false false) (cell false true))
               (QSqrt2.add (cell true false) (cell true true))
  QSqrt2.add (sumFixedTarget false) (sumFixedTarget true)

theorem ghz_cue_branch_parity_and_dephasing_control :
    (∀ cueS : Bool, ∀ st : LocalStrategy, strategyWinsBranch cueS st ≤ 3) ∧
    (∀ cueS : Bool, ghzBranchTotalWin128 cueS = QSqrt2.mul (QSqrt2.ofInt 16) ghzQuantumWinNum8) ∧
    ghzUnconditionedMixWin256 = QSqrt2.mul (QSqrt2.ofInt 16) ⟨10, 1⟩ ∧
    QSqrt2.Lt ⟨10, 1⟩ (QSqrt2.ofInt 12) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro cueS st
    cases cueS <;>
      cases st with
      | mk a0 a1 b0 b1 c =>
          cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c <;> decide
  · intro cueS
    cases cueS <;> decide

inductive Cut where
  | cut5
  | cut7
  deriving DecidableEq, Repr

inductive PortBasis where
  | portX
  | portZ
  deriving DecidableEq, Repr

def cutEncodingBasis : Cut → PortBasis
  | .cut5 => .portX
  | .cut7 => .portZ

def portTrialWinWeight2 (cut : Cut) (port : PortBasis) (s q : Bool) : Nat :=
  let target := Bool.xor s q
  if port == cutEncodingBasis cut then
    if Bool.xor s q == target then 2 else 0
  else
    b2n (Bool.xor false q == target) + b2n (Bool.xor true q == target)

def fixedPortWins16 (port : PortBasis) : Nat :=
  let sumSQ (cut : Cut) : Nat :=
    portTrialWinWeight2 cut port false false +
    portTrialWinWeight2 cut port false true +
    portTrialWinWeight2 cut port true false +
    portTrialWinWeight2 cut port true true
  sumSQ .cut5 + sumSQ .cut7

def revealedCutWins16 : Nat :=
  let sumSQ (cut : Cut) : Nat :=
    let port := cutEncodingBasis cut
    portTrialWinWeight2 cut port false false +
    portTrialWinWeight2 cut port false true +
    portTrialWinWeight2 cut port true false +
    portTrialWinWeight2 cut port true true
  sumSQ .cut5 + sumSQ .cut7

theorem fixed_ports_three_quarters :
    fixedPortWins16 .portX = 12 ∧
    fixedPortWins16 .portZ = 12 ∧
    4 * fixedPortWins16 .portX = 3 * 16 ∧
    4 * fixedPortWins16 .portZ = 3 * 16 := by
  decide

theorem fixed_port_mixture_three_quarters (wX wZ : Nat) :
    4 * (wX * fixedPortWins16 .portX + wZ * fixedPortWins16 .portZ) =
      3 * (16 * (wX + wZ)) := by
  have hx : fixedPortWins16 .portX = 12 := by decide
  have hz : fixedPortWins16 .portZ = 12 := by decide
  rw [hx, hz]
  omega

theorem revealed_cut_hits_unity :
    revealedCutWins16 = 16 ∧ 4 * revealedCutWins16 = 4 * 16 := by
  decide

def clockOnlyGuessWins4 (guessFromCut : Cut → Bool) : Nat :=
  b2n (guessFromCut .cut5 == false) +
  b2n (guessFromCut .cut5 == true) +
  b2n (guessFromCut .cut7 == false) +
  b2n (guessFromCut .cut7 == true)

theorem clock_carries_zero_cue_bias (guessFromCut : Cut → Bool) :
    clockOnlyGuessWins4 guessFromCut = 2 := by
  unfold clockOnlyGuessWins4
  cases guessFromCut .cut5 <;> cases guessFromCut .cut7 <;> decide

def stateZExpectation2 (s : Bool) (twoOp : QubitOp2) : QSqrt2 :=
  opEntry twoOp s s

def stateXExpectation2 (s : Bool) (twoOp : QubitOp2) : QSqrt2 :=
  let sign : QSqrt2 := if s then ⟨-1, 0⟩ else ⟨1, 0⟩
  let sumDiag := QSqrt2.add (opEntry twoOp false false) (opEntry twoOp true true)
  let sumOff := QSqrt2.add (opEntry twoOp false true) (opEntry twoOp true false)
  let raw2 := QSqrt2.add sumDiag (QSqrt2.mul sign sumOff)
  ⟨raw2.a / 2, raw2.b / 2⟩

def hiddenCutPovmWinNum4At (cut : Cut) (s : Bool) : QSqrt2 :=
  let targetSign : QSqrt2 := if s then ⟨-1, 0⟩ else ⟨1, 0⟩
  let exp2 :=
    match cut with
    | .cut5 => stateXExpectation2 s twoBreidbartOp
    | .cut7 => stateZExpectation2 s twoBreidbartOp
  QSqrt2.add ⟨2, 0⟩ (QSqrt2.mul targetSign exp2)

def hiddenCutPovmNum4 : QSqrt2 := ⟨2, 1⟩

theorem hidden_cut_clock_hierarchy :
    (∀ cut : Cut, ∀ s : Bool, hiddenCutPovmWinNum4At cut s = hiddenCutPovmNum4) ∧
    QSqrt2.Lt (QSqrt2.ofInt 3) hiddenCutPovmNum4 ∧
    QSqrt2.Lt hiddenCutPovmNum4 (QSqrt2.ofInt 4) ∧
    QSqrt2.sub hiddenCutPovmNum4 (QSqrt2.ofInt 3) = QSqrt2.sub QSqrt2.sqrt2 QSqrt2.one := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro cut s
  cases cut <;> cases s <;> decide

structure TwoHopSequentialProbeStrategy where
  a : Bool → Bool
  mAB : Bool → Bool
  b : Bool → Bool → Bool
  mBC : Bool → Bool → Bool → Bool
  c : Bool → Bool

def twoHopSequentialWinsOnInput
    (sp : TwoHopSequentialProbeStrategy) (cueS x y : Bool) : Bool :=
  let outA := sp.a x
  let msgAB := sp.mAB x
  let outB := sp.b y msgAB
  let msgBC := sp.mBC cueS y msgAB
  let outC := sp.c msgBC
  let lhs := if y then Bool.xor (Bool.xor outA outB) outC else Bool.xor outA outB
  lhs == ghzTargetParityBranch cueS x y

def canonicalTwoHopProbe : TwoHopSequentialProbeStrategy where
  a _ := false
  mAB x := x
  b _ _ := false
  mBC cueS y msgAB := (Bool.xor msgAB cueS) && y
  c msgBC := msgBC

def blockedLocalFromTwoHop (sp : TwoHopSequentialProbeStrategy) : LocalStrategy where
  a0 := sp.a false
  a1 := sp.a true
  b0 := sp.b false false
  b1 := sp.b true false
  c := sp.c false

def twoHopBlockedWinsOnInput
    (sp : TwoHopSequentialProbeStrategy) (cueS x y : Bool) : Bool :=
  let outA := sp.a x
  let outB := sp.b y false
  let outC := sp.c false
  let lhs := if y then Bool.xor (Bool.xor outA outB) outC else Bool.xor outA outB
  lhs == ghzTargetParityBranch cueS x y

theorem strict_two_hop_probe_wins_all_four :
    (∀ cueS x y : Bool,
      twoHopSequentialWinsOnInput canonicalTwoHopProbe cueS x y = true) ∧
    (∀ cueS y : Bool,
      canonicalTwoHopProbe.c (canonicalTwoHopProbe.mBC cueS y (canonicalTwoHopProbe.mAB false)) =
        (cueS && y) ∧
      canonicalTwoHopProbe.c (canonicalTwoHopProbe.mBC false y (canonicalTwoHopProbe.mAB false)) = false ∧
      canonicalTwoHopProbe.mAB false = false) := by
  refine ⟨?_, ?_⟩
  · intro cueS x y
    cases cueS <;> cases x <;> cases y <;> decide
  · intro cueS y
    cases cueS <;> cases y <;> decide

theorem blocked_two_hop_probe_reduces_to_local_bound
    (sp : TwoHopSequentialProbeStrategy) (cueS : Bool) :
    let st := blockedLocalFromTwoHop sp
    (b2n (twoHopBlockedWinsOnInput sp cueS false false) +
     b2n (twoHopBlockedWinsOnInput sp cueS false true) +
     b2n (twoHopBlockedWinsOnInput sp cueS true false) +
     b2n (twoHopBlockedWinsOnInput sp cueS true true)) = strategyWinsBranch cueS st ∧
    strategyWinsBranch cueS st ≤ 3 := by
  dsimp only
  refine ⟨rfl, ?_⟩
  exact (ghz_cue_branch_parity_and_dephasing_control).1 cueS (blockedLocalFromTwoHop sp)

theorem ghz_zzx_setting_erases_cue_sign :
    ghzExpectation16Branch false twoIOp twoIOp twoIOp = ghzExpectation16Branch true twoIOp twoIOp twoIOp ∧
    ghzExpectation16Branch false twoZOp twoIOp twoIOp = ghzExpectation16Branch true twoZOp twoIOp twoIOp ∧
    ghzExpectation16Branch false twoIOp twoZOp twoIOp = ghzExpectation16Branch true twoIOp twoZOp twoIOp ∧
    ghzExpectation16Branch false twoZOp twoZOp twoIOp = ghzExpectation16Branch true twoZOp twoZOp twoIOp ∧
    ghzExpectation16Branch false twoIOp twoIOp twoXOp = ghzExpectation16Branch true twoIOp twoIOp twoXOp ∧
    ghzExpectation16Branch false twoZOp twoIOp twoXOp = ghzExpectation16Branch true twoZOp twoIOp twoXOp ∧
    ghzExpectation16Branch false twoIOp twoZOp twoXOp = ghzExpectation16Branch true twoIOp twoZOp twoXOp ∧
    ghzExpectation16Branch false twoZOp twoZOp twoXOp = ghzExpectation16Branch true twoZOp twoZOp twoXOp := by
  decide

structure SBlindTwoHopProbeStrategy where
  a : Bool → Bool
  mAB : Bool → Bool
  b : Bool → Bool → Bool
  mBC : Bool → Bool → Bool
  c : Bool → Bool

def sBlindTwoHopWinsOnInput
    (sp : SBlindTwoHopProbeStrategy) (cueS x y : Bool) : Bool :=
  let outA := sp.a x
  let msgAB := sp.mAB x
  let outB := sp.b y msgAB
  let msgBC := sp.mBC y msgAB
  let outC := sp.c msgBC
  let lhs := if y then Bool.xor (Bool.xor outA outB) outC else Bool.xor outA outB
  lhs == ghzTargetParityBranch cueS x y

def sBlindTwoHopWins8 (sp : SBlindTwoHopProbeStrategy) : Nat :=
  let sumBranch (cueS : Bool) : Nat :=
    b2n (sBlindTwoHopWinsOnInput sp cueS false false) +
    b2n (sBlindTwoHopWinsOnInput sp cueS false true) +
    b2n (sBlindTwoHopWinsOnInput sp cueS true false) +
    b2n (sBlindTwoHopWinsOnInput sp cueS true true)
  sumBranch false + sumBranch true

def canonicalSBlindTwoHopProbe : SBlindTwoHopProbeStrategy where
  a _ := false
  mAB _ := false
  b _ _ := false
  mBC _ _ := false
  c _ := false

theorem s_blind_two_hop_probe_bounded_by_three_quarters :
    (∀ sp : SBlindTwoHopProbeStrategy, ∀ x : Bool,
      b2n (sBlindTwoHopWinsOnInput sp false x true) +
      b2n (sBlindTwoHopWinsOnInput sp true x true) = 1) ∧
    (∀ sp : SBlindTwoHopProbeStrategy,
      sBlindTwoHopWins8 sp ≤ 6 ∧ 4 * sBlindTwoHopWins8 sp ≤ 3 * 8) ∧
    sBlindTwoHopWins8 canonicalSBlindTwoHopProbe = 6 := by
  have hPair : ∀ u v : Bool, b2n (u == Bool.xor v false) + b2n (u == Bool.xor v true) = 1 := by
    intro u v
    cases u <;> cases v <;> decide
  have hLe1 : ∀ u : Bool, b2n u ≤ 1 := by
    intro u
    cases u <;> decide
  refine ⟨?_, ?_, by decide⟩
  · intro sp x
    dsimp [sBlindTwoHopWinsOnInput, ghzTargetParityBranch]
    exact hPair
      (Bool.xor (Bool.xor (sp.a x) (sp.b true (sp.mAB x))) (sp.c (sp.mBC true (sp.mAB x))))
      (x && true)
  · intro sp
    let w00f := b2n (sBlindTwoHopWinsOnInput sp false false false)
    let w01f := b2n (sBlindTwoHopWinsOnInput sp false false true)
    let w10f := b2n (sBlindTwoHopWinsOnInput sp false true false)
    let w11f := b2n (sBlindTwoHopWinsOnInput sp false true true)
    let w00t := b2n (sBlindTwoHopWinsOnInput sp true false false)
    let w01t := b2n (sBlindTwoHopWinsOnInput sp true false true)
    let w10t := b2n (sBlindTwoHopWinsOnInput sp true true false)
    let w11t := b2n (sBlindTwoHopWinsOnInput sp true true true)
    have hy0 : w01f + w01t = 1 := by
      dsimp [w01f, w01t, sBlindTwoHopWinsOnInput, ghzTargetParityBranch]
      exact hPair
        (Bool.xor (Bool.xor (sp.a false) (sp.b true (sp.mAB false))) (sp.c (sp.mBC true (sp.mAB false))))
        (false && true)
    have hy1 : w11f + w11t = 1 := by
      dsimp [w11f, w11t, sBlindTwoHopWinsOnInput, ghzTargetParityBranch]
      exact hPair
        (Bool.xor (Bool.xor (sp.a true) (sp.b true (sp.mAB true))) (sp.c (sp.mBC true (sp.mAB true))))
        (true && true)
    have h00f : w00f ≤ 1 := hLe1 _
    have h00t : w00t ≤ 1 := hLe1 _
    have h10f : w10f ≤ 1 := hLe1 _
    have h10t : w10t ≤ 1 := hLe1 _
    have hRearr :
        (w00f + w01f + w10f + w11f) + (w00t + w01t + w10t + w11t) =
          (w00f + w00t + w10f + w10t) + (w01f + w01t) + (w11f + w11t) := by
      ac_rfl
    have hFour : w00f + w00t + w10f + w10t ≤ 4 := by
      have h12 : w00f + w00t ≤ 2 := Nat.add_le_add h00f h00t
      have h123 : w00f + w00t + w10f ≤ 3 := Nat.add_le_add h12 h10f
      exact Nat.add_le_add h123 h10t
    have hSix : sBlindTwoHopWins8 sp ≤ 6 := by
      change (w00f + w01f + w10f + w11f) + (w00t + w01t + w10t + w11t) ≤ 6
      rw [hRearr, hy0, hy1]
      exact Nat.add_le_add (Nat.add_le_add hFour (Nat.le_refl 1)) (Nat.le_refl 1)
    exact ⟨hSix, Nat.mul_le_mul_left 4 hSix⟩

def detPlusOneCorr100 (eta10 eIdeal : Int) : Int :=
  eta10 * eta10 * eIdeal + (10 - eta10) * (10 - eta10)

def detPlusOneChsh100 (eta10 e00 e01 e10 e11 : Int) : Int :=
  detPlusOneCorr100 eta10 e00 + detPlusOneCorr100 eta10 e01 +
  detPlusOneCorr100 eta10 e10 - detPlusOneCorr100 eta10 e11

def fairFallbackCorr400 (eta10 eIdeal : Int) : Int :=
  4 * eta10 * eta10 * eIdeal + (10 - eta10) * (10 - eta10) *
    (1 * 1 + 1 * (-1) + (-1) * 1 + (-1) * (-1))

def fairFallbackChsh400 (eta10 e00 e01 e10 e11 : Int) : Int :=
  fairFallbackCorr400 eta10 e00 + fairFallbackCorr400 eta10 e01 +
  fairFallbackCorr400 eta10 e10 - fairFallbackCorr400 eta10 e11

theorem missed_click_fallback_offset_vs_fair_attenuation :
    (∀ e00 e01 e10 e11 : Int,
      detPlusOneChsh100 9 e00 e01 e10 e11 = 81 * (e00 + e01 + e10 - e11) + 2) ∧
    (∀ c : Int, detPlusOneChsh100 9 c (-c) (-c) (-c) = 2) ∧
    (∀ e00 e01 e10 e10' : Int,
      fairFallbackChsh400 9 e00 e01 e10 e10' = 4 * 81 * (e00 + e01 + e10 - e10')) ∧
    (∀ c : Int, fairFallbackChsh400 9 c (-c) (-c) (-c) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e00 e01 e10 e11
    dsimp [detPlusOneChsh100, detPlusOneCorr100]
    omega
  · intro c
    dsimp [detPlusOneChsh100, detPlusOneCorr100]
    omega
  · intro e00 e01 e10 e10'
    dsimp [fairFallbackChsh400, fairFallbackCorr400]
    omega
  · intro c
    dsimp [fairFallbackChsh400, fairFallbackCorr400]
    omega

def fourProjOp (twoM : QubitOp2) (bit : Bool) : QubitOp2 :=
  if bit then subOp twoIOp twoM else addOp twoIOp twoM

def ghzBornProb128 (cueS x y a b c : Bool) : QSqrt2 :=
  ghzExpectation16Branch cueS
    (fourProjOp (aliceTwoOp x) a)
    (fourProjOp (bobTwoOp y) b)
    (fourProjOp twoXOp c)

def siteClickWeight10 (eta10 : Int) (clicked : Bool) : Int :=
  if clicked then eta10 else 10 - eta10

def cellWinClickWeight1000 (cueS x y a b c : Bool) (eta10 : Int) : Int :=
  let term (iA iB iC : Bool) : Int :=
    let recA := a && iA
    let recB := b && iB
    let recC := c && iC
    let lhs := if y then Bool.xor (Bool.xor recA recB) recC else Bool.xor recA recB
    if lhs == ghzTargetParityBranch cueS x y then
      siteClickWeight10 eta10 iA * siteClickWeight10 eta10 iB * siteClickWeight10 eta10 iC
    else
      0
  bools.foldr (fun iA accA =>
    bools.foldr (fun iB accB =>
      bools.foldr (fun iC accC =>
        term iA iB iC + accC) accB) accA) 0

def ghzLossyInputWin128k (cueS x y : Bool) (eta10 : Int) : QSqrt2 :=
  bools.foldr (fun a accA =>
    bools.foldr (fun b accB =>
      bools.foldr (fun c accC =>
        QSqrt2.add
          (QSqrt2.mul
            (QSqrt2.ofInt (cellWinClickWeight1000 cueS x y a b c eta10))
            (ghzBornProb128 cueS x y a b c))
          accC) accB) accA) QSqrt2.zero

def ghzLossyTotalWin512k (cueS : Bool) (eta10 : Int) : QSqrt2 :=
  QSqrt2.add
    (QSqrt2.add (ghzLossyInputWin128k cueS false false eta10)
                (ghzLossyInputWin128k cueS false true eta10))
    (QSqrt2.add (ghzLossyInputWin128k cueS true false eta10)
                (ghzLossyInputWin128k cueS true true eta10))

def ghzDet0GapScaled16Cube (p q : Int) : QSqrt2 :=
  ⟨-2 * p * q * (4 * q - 3 * p), p * p * (q + p)⟩

theorem ghz_deterministic_zero_fallback_loss_reversal_and_threshold :
    (∀ cueS : Bool,
      ghzLossyTotalWin512k cueS 10 = QSqrt2.mul (QSqrt2.ofInt 64000) ghzQuantumWinNum8 ∧
      ghzLossyTotalWin512k cueS 0 = QSqrt2.ofInt 384000 ∧
      ghzLossyTotalWin512k cueS 9 = QSqrt2.mul (QSqrt2.ofInt 32) ⟨9660, 1539⟩ ∧
      QSqrt2.Lt (ghzLossyTotalWin512k cueS 9) (QSqrt2.ofInt 384000)) ∧
    QSqrt2.sub (QSqrt2.mul (QSqrt2.ofInt 32) ⟨9660, 1539⟩) (QSqrt2.ofInt 384000) =
      QSqrt2.mul (QSqrt2.ofInt 32) (ghzDet0GapScaled16Cube 9 10) ∧
    QSqrt2.Lt (ghzDet0GapScaled16Cube 918195 1000000) QSqrt2.zero ∧
    QSqrt2.Lt QSqrt2.zero (ghzDet0GapScaled16Cube 918196 1000000) ∧
    QSqrt2.Lt QSqrt2.zero (ghzDet0GapScaled16Cube 9182 10000) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro cueS
  cases cueS <;> decide

def ghzMaskCellWin128 (cueS x y iA iB iC : Bool) : QSqrt2 :=
  bools.foldr (fun a accA =>
    bools.foldr (fun b accB =>
      bools.foldr (fun c accC =>
        let recA := a && iA
        let recB := b && iB
        let recC := c && iC
        let lhs := if y then Bool.xor (Bool.xor recA recB) recC else Bool.xor recA recB
        if lhs == ghzTargetParityBranch cueS x y then
          QSqrt2.add (ghzBornProb128 cueS x y a b c) accC
        else
          accC) accB) accA) QSqrt2.zero

def ghzMaskWin512 (cueS iA iB iC : Bool) : QSqrt2 :=
  QSqrt2.add
    (QSqrt2.add (ghzMaskCellWin128 cueS false false iA iB iC)
                (ghzMaskCellWin128 cueS false true iA iB iC))
    (QSqrt2.add (ghzMaskCellWin128 cueS true false iA iB iC)
                (ghzMaskCellWin128 cueS true true iA iB iC))

def asymSiteClickWeight (eta miss : Int) (clicked : Bool) : Int :=
  if clicked then eta else miss

def ghzAsymLossyWin512 (cueS : Bool) (etaA missA etaB missB etaC missC : Int) : QSqrt2 :=
  bools.foldr (fun iA accA =>
    bools.foldr (fun iB accB =>
      bools.foldr (fun iC accC =>
        let wMask :=
          asymSiteClickWeight etaA missA iA *
          asymSiteClickWeight etaB missB iB *
          asymSiteClickWeight etaC missC iC
        QSqrt2.add
          (QSqrt2.mul (QSqrt2.ofInt wMask) (ghzMaskWin512 cueS iA iB iC))
          accC) accB) accA) QSqrt2.zero

def ghzAsymClosedForm512 (etaA missA etaB missB etaC missC : Int) : QSqrt2 :=
  let totA := etaA + missA
  let totB := etaB + missB
  let totC := etaC + missC
  ⟨64 * (4 * (totA * totB) + etaA * etaB + 2 * (missA * missB)) * totC,
   32 * (etaA * etaB) * (totC + etaC)⟩

theorem ghz_asymmetric_zero_fallback_closed_form_and_cue_invariance :
    (∀ cueS : Bool, ∀ etaA missA etaB missB etaC missC : Int,
      ghzAsymLossyWin512 cueS etaA missA etaB missB etaC missC =
        ghzAsymClosedForm512 etaA missA etaB missB etaC missC) ∧
    (∀ etaA missA etaB missB etaC missC : Int,
      ghzAsymLossyWin512 false etaA missA etaB missB etaC missC =
        ghzAsymLossyWin512 true etaA missA etaB missB etaC missC) ∧
    (∀ cueS : Bool,
      ghzAsymLossyWin512 cueS 9 1 9 1 9 1 = ghzLossyTotalWin512k cueS 9 ∧
      ghzAsymLossyWin512 cueS 10 0 10 0 10 0 = ghzLossyTotalWin512k cueS 10 ∧
      ghzAsymLossyWin512 cueS 0 10 0 10 0 10 = ghzLossyTotalWin512k cueS 0) := by
  have hMain :
      ∀ cueS : Bool, ∀ etaA missA etaB missB etaC missC : Int,
        ghzAsymLossyWin512 cueS etaA missA etaB missB etaC missC =
          ghzAsymClosedForm512 etaA missA etaB missB etaC missC := by
    intro cueS etaA missA etaB missB etaC missC
    have h000 : ghzMaskWin512 cueS false false false = ⟨384, 0⟩ := by cases cueS <;> decide
    have h001 : ghzMaskWin512 cueS false false true = ⟨384, 0⟩ := by cases cueS <;> decide
    have h010 : ghzMaskWin512 cueS false true false = ⟨256, 0⟩ := by cases cueS <;> decide
    have h011 : ghzMaskWin512 cueS false true true = ⟨256, 0⟩ := by cases cueS <;> decide
    have h100 : ghzMaskWin512 cueS true false false = ⟨256, 0⟩ := by cases cueS <;> decide
    have h101 : ghzMaskWin512 cueS true false true = ⟨256, 0⟩ := by cases cueS <;> decide
    have h110 : ghzMaskWin512 cueS true true false = ⟨320, 32⟩ := by cases cueS <;> decide
    have h111 : ghzMaskWin512 cueS true true true = ⟨320, 64⟩ := by cases cueS <;> decide
    dsimp [ghzAsymLossyWin512, bools, List.foldr, asymSiteClickWeight, ghzAsymClosedForm512]
    rw [h000, h001, h010, h011, h100, h101, h110, h111]
    have hc1 : ∀ u v w : Int, 64 * (4 * (u * v)) * w = 256 * (u * v * w) := by
      intro u v w
      rw [← Int.mul_assoc 64 4 (u * v), Int.mul_assoc (64 * 4) (u * v) w]
      omega
    have hc2 : ∀ u v w : Int, 64 * (2 * (u * v)) * w = 128 * (u * v * w) := by
      intro u v w
      rw [← Int.mul_assoc 64 2 (u * v), Int.mul_assoc (64 * 2) (u * v) w]
      omega
    have hc3 : ∀ k u v w : Int, k * (u * v) * w = k * (u * v * w) := by
      intro k u v w
      rw [Int.mul_assoc k (u * v) w]
    have hr : ∀ u v w k : Int, (u * v * w) * k = k * (u * v * w) := by
      intro u v w k
      rw [Int.mul_comm]
    simp only [QSqrt2.ofInt, QSqrt2.mul, QSqrt2.add, QSqrt2.zero,
      Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add,
      Int.add_mul, Int.mul_add, hc1, hc2, hc3, hr]
    congr 1 <;> omega
  refine ⟨hMain, ?_, ?_⟩
  · intro etaA missA etaB missB etaC missC
    rw [hMain false, hMain true]
  · intro cueS
    cases cueS <;> decide

def signFromBool (b : Bool) : Int :=
  if b then 1 else -1

def fairFallbackPairSum4 (kA kB iA iB : Bool) : Int :=
  let recSign (k c xi : Bool) : Int := if c then signFromBool k else signFromBool xi
  recSign kA iA false * recSign kB iB false +
  recSign kA iA false * recSign kB iB true +
  recSign kA iA true * recSign kB iB false +
  recSign kA iA true * recSign kB iB true

def outcomeIndepFairFallbackSum (wPP wPM wMP wMM etaA missA etaB missB : Int) : Int :=
  let wPair (kA kB : Bool) : Int :=
    match kA, kB with
    | true, true => wPP
    | true, false => wPM
    | false, true => wMP
    | false, false => wMM
  let cA (iA : Bool) : Int := if iA then etaA else missA
  let cB (iB : Bool) : Int := if iB then etaB else missB
  bools.foldr (fun kA a0 =>
    bools.foldr (fun kB a1 =>
      bools.foldr (fun iA a2 =>
        bools.foldr (fun iB a3 =>
          wPair kA kB * (cA iA * cB iB) * fairFallbackPairSum4 kA kB iA iB + a3) a2) a1) a0) 0

def clickOnlyOnPlusStats16 : Int × Int × Int × Int × Int :=
  let clickA : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun _kB a1 =>
        bools.foldr (fun _xiA a2 =>
          bools.foldr (fun _xiB a3 =>
            (if kA then 1 else 0) + a3) a2) a1) a0) 0
  let clickB : Int :=
    bools.foldr (fun _kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun _xiA a2 =>
          bools.foldr (fun _xiB a3 =>
            (if kB then 1 else 0) + a3) a2) a1) a0) 0
  let clickBoth : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun _xiA a2 =>
          bools.foldr (fun _xiB a3 =>
            (if kA && kB then 1 else 0) + a3) a2) a1) a0) 0
  let idealCorrSum16 : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun _xiA a2 =>
          bools.foldr (fun _xiB a3 =>
            signFromBool kA * signFromBool kB + a3) a2) a1) a0) 0
  let recCorrSum16 : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun xiA a2 =>
          bools.foldr (fun xiB a3 =>
            let rA := if kA then signFromBool kA else signFromBool xiA
            let rB := if kB then signFromBool kB else signFromBool xiB
            rA * rB + a3) a2) a1) a0) 0
  (clickA, clickB, clickBoth, idealCorrSum16, recCorrSum16)

def pairwiseIndepXorLossStats32 : Int × Int × Int × Int × Int :=
  let iBFrom (kA kB iA : Bool) : Bool := if kA == kB then iA else !iA
  let clickA : Int :=
    bools.foldr (fun _kA a0 =>
      bools.foldr (fun _kB a1 =>
        bools.foldr (fun iA a2 =>
          bools.foldr (fun _xiA a3 =>
            bools.foldr (fun _xiB a4 =>
              (if iA then 1 else 0) + a4) a3) a2) a1) a0) 0
  let clickB : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun iA a2 =>
          bools.foldr (fun _xiA a3 =>
            bools.foldr (fun _xiB a4 =>
              (if iBFrom kA kB iA then 1 else 0) + a4) a3) a2) a1) a0) 0
  let clickBoth : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun iA a2 =>
          bools.foldr (fun _xiA a3 =>
            bools.foldr (fun _xiB a4 =>
              (if iA && iBFrom kA kB iA then 1 else 0) + a4) a3) a2) a1) a0) 0
  let idealCorrSum32 : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun _iA a2 =>
          bools.foldr (fun _xiA a3 =>
            bools.foldr (fun _xiB a4 =>
              signFromBool kA * signFromBool kB + a4) a3) a2) a1) a0) 0
  let recCorrSum32 : Int :=
    bools.foldr (fun kA a0 =>
      bools.foldr (fun kB a1 =>
        bools.foldr (fun iA a2 =>
          bools.foldr (fun xiA a3 =>
            bools.foldr (fun xiB a4 =>
              let iB := iBFrom kA kB iA
              let rA := if iA then signFromBool kA else signFromBool xiA
              let rB := if iB then signFromBool kB else signFromBool xiB
              rA * rB + a4) a3) a2) a1) a0) 0
  (clickA, clickB, clickBoth, idealCorrSum32, recCorrSum32)

theorem state_dependent_loss_breaks_fair_fallback_attenuation :
    (∀ kA kB : Bool,
      fairFallbackPairSum4 kA kB true true = 4 * signFromBool kA * signFromBool kB ∧
      fairFallbackPairSum4 kA kB true false = 0 ∧
      fairFallbackPairSum4 kA kB false true = 0 ∧
      fairFallbackPairSum4 kA kB false false = 0) ∧
    (∀ wPP wPM wMP wMM etaA missA etaB missB : Int,
      outcomeIndepFairFallbackSum wPP wPM wMP wMM etaA missA etaB missB =
        4 * (etaA * etaB) * (wPP - wPM - wMP + wMM)) ∧
    clickOnlyOnPlusStats16 = (8, 8, 4, 0, 4) ∧
    pairwiseIndepXorLossStats32 = (16, 16, 8, 0, 8) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro kA kB
    cases kA <;> cases kB <;> decide
  · intro wPP wPM wMP wMM etaA missA etaB missB
    have hFF00 : fairFallbackPairSum4 false false false false = 0 := by decide
    have hFF01 : fairFallbackPairSum4 false false false true = 0 := by decide
    have hFF10 : fairFallbackPairSum4 false false true false = 0 := by decide
    have hFF11 : fairFallbackPairSum4 false false true true = 4 := by decide
    have hFT00 : fairFallbackPairSum4 false true false false = 0 := by decide
    have hFT01 : fairFallbackPairSum4 false true false true = 0 := by decide
    have hFT10 : fairFallbackPairSum4 false true true false = 0 := by decide
    have hFT11 : fairFallbackPairSum4 false true true true = -4 := by decide
    have hTF00 : fairFallbackPairSum4 true false false false = 0 := by decide
    have hTF01 : fairFallbackPairSum4 true false false true = 0 := by decide
    have hTF10 : fairFallbackPairSum4 true false true false = 0 := by decide
    have hTF11 : fairFallbackPairSum4 true false true true = -4 := by decide
    have hTT00 : fairFallbackPairSum4 true true false false = 0 := by decide
    have hTT01 : fairFallbackPairSum4 true true false true = 0 := by decide
    have hTT10 : fairFallbackPairSum4 true true true false = 0 := by decide
    have hTT11 : fairFallbackPairSum4 true true true true = 4 := by decide
    dsimp [outcomeIndepFairFallbackSum, bools, List.foldr]
    rw [hFF00, hFF01, hFF10, hFF11, hFT00, hFT01, hFT10, hFT11,
        hTF00, hTF01, hTF10, hTF11, hTT00, hTT01, hTT10, hTT11]
    simp only [Int.mul_zero, Int.add_zero, Int.zero_add,
      Int.mul_sub, Int.mul_add]
    have hComm : ∀ w : Int, w * (etaA * etaB) * 4 = 4 * (etaA * etaB) * w := by
      intro w
      calc
        w * (etaA * etaB) * 4 = 4 * (w * (etaA * etaB)) := by rw [Int.mul_comm]
        _ = 4 * ((etaA * etaB) * w) := by rw [Int.mul_comm w (etaA * etaB)]
        _ = 4 * (etaA * etaB) * w := by rw [← Int.mul_assoc]
    have hPP : wPP * (etaA * etaB) * 4 = 4 * (etaA * etaB) * wPP := hComm wPP
    have hPM : wPM * (etaA * etaB) * -4 = -(4 * (etaA * etaB) * wPM) := by
      have hAux := hComm wPM
      omega
    have hMP : wMP * (etaA * etaB) * -4 = -(4 * (etaA * etaB) * wMP) := by
      have hAux := hComm wMP
      omega
    have hMM : wMM * (etaA * etaB) * 4 = 4 * (etaA * etaB) * wMM := hComm wMM
    rw [hPP, hPM, hMP, hMM]
    omega

end Chalmers.GhzBellSeparation

#print axioms Chalmers.GhzBellSeparation.strategy_conditions_match_target_parity
#print axioms Chalmers.GhzBellSeparation.all_local_strategies_count
#print axioms Chalmers.GhzBellSeparation.all_local_strategies_complete
#print axioms Chalmers.GhzBellSeparation.all_local_strategies_bounded_bool
#print axioms Chalmers.GhzBellSeparation.local_strategy_wins_le_three
#print axioms Chalmers.GhzBellSeparation.local_strategy_three_attained
#print axioms Chalmers.GhzBellSeparation.no_local_strategy_wins_all_four
#print axioms Chalmers.GhzBellSeparation.sequential_travelling_probe_wins_all_four
#print axioms Chalmers.GhzBellSeparation.weighted_strategy_wins_le_three_mul
#print axioms Chalmers.GhzBellSeparation.weighted_strategy_wins_int_le_three_mul
#print axioms Chalmers.GhzBellSeparation.weighted_convex_ghz_bound
#print axioms Chalmers.GhzBellSeparation.weighted_convex_ghz_bound_int
#print axioms Chalmers.GhzBellSeparation.QSqrt2.sqrt2_sq
#print axioms Chalmers.GhzBellSeparation.QSqrt2.add_comm
#print axioms Chalmers.GhzBellSeparation.QSqrt2.add_assoc
#print axioms Chalmers.GhzBellSeparation.QSqrt2.add_left_neg
#print axioms Chalmers.GhzBellSeparation.QSqrt2.mul_comm
#print axioms Chalmers.GhzBellSeparation.QSqrt2.mul_one
#print axioms Chalmers.GhzBellSeparation.QSqrt2.left_distrib
#print axioms Chalmers.GhzBellSeparation.QSqrt2.is_non_neg_iff_cases
#print axioms Chalmers.GhzBellSeparation.two_d_axis_involution
#print axioms Chalmers.GhzBellSeparation.two_breidbart_axis_involution
#print axioms Chalmers.GhzBellSeparation.ghz_quantum_correlators_and_numerator
#print axioms Chalmers.GhzBellSeparation.sqrt2_gt_one
#print axioms Chalmers.GhzBellSeparation.ghz_quantum_exceeds_local_bound
#print axioms Chalmers.GhzBellSeparation.ghz_cue_branch_parity_and_dephasing_control
#print axioms Chalmers.GhzBellSeparation.fixed_ports_three_quarters
#print axioms Chalmers.GhzBellSeparation.fixed_port_mixture_three_quarters
#print axioms Chalmers.GhzBellSeparation.revealed_cut_hits_unity
#print axioms Chalmers.GhzBellSeparation.clock_carries_zero_cue_bias
#print axioms Chalmers.GhzBellSeparation.hidden_cut_clock_hierarchy
#print axioms Chalmers.GhzBellSeparation.strict_two_hop_probe_wins_all_four
#print axioms Chalmers.GhzBellSeparation.blocked_two_hop_probe_reduces_to_local_bound
#print axioms Chalmers.GhzBellSeparation.ghz_zzx_setting_erases_cue_sign
#print axioms Chalmers.GhzBellSeparation.s_blind_two_hop_probe_bounded_by_three_quarters
#print axioms Chalmers.GhzBellSeparation.missed_click_fallback_offset_vs_fair_attenuation
#print axioms Chalmers.GhzBellSeparation.ghz_deterministic_zero_fallback_loss_reversal_and_threshold
#print axioms Chalmers.GhzBellSeparation.ghz_asymmetric_zero_fallback_closed_form_and_cue_invariance
#print axioms Chalmers.GhzBellSeparation.state_dependent_loss_breaks_fair_fallback_attenuation
