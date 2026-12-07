import Init

set_option autoImplicit false

/-!
# Diagonal budget

For every integer `k ≥ 1` and every integer `x ≥ 1`,
`(log₂ x) ^ (2k) ≤ (4k) ^ (2k) * x ^ 2`.
Raising the diagonal shape `x (log₂ x) ^ 2` to the `k`-th power gives
`(x (log₂ x) ^ 2) ^ k ≤ ((4k) ^ 2) ^ k * x ^ (k + 2)`,
which is the integer form of `x (log x) ^ 2` inside `x ^ (1 + 2/k)`.
Every `ε ≥ 1/k` then has the same room.

The factor `4` is the one the binomial expansion affords once `L ≥ 2n`:
each step `(L + 1) ^ n ≤ 2 L ^ n`, and `2 ≤ 4`. The base `L ≤ 2n` is
absorbed by `(2n) ^ n`.

This file does not bound the same-class sum over distinct primes.
-/

namespace GRH.DiagonalBudget

def log2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else log2Aux fuel (n / 2) + 1

def log2 (n : Nat) : Nat := log2Aux n n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Partial sum `∑_{i < cut} C(n,i) base^(n-i)`. The full sum is `cut = n + 1`. -/
def sumTerms : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | n, base, cut + 1 =>
      sumTerms n base cut + if cut ≤ n then choose n cut * base ^ (n - cut) else 0

/-- Partial sum `∑_{i < cut, i ≤ n} 2^(n-i)`. -/
def powSum : Nat → Nat → Nat
  | _, 0 => 0
  | n, cut + 1 => powSum n cut + if cut ≤ n then 2 ^ (n - cut) else 0

theorem pow_add (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ n ih => rw [Nat.add_succ, Nat.pow_succ, ih, Nat.pow_succ, Nat.mul_assoc]

theorem choose_gt : ∀ n k, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    rw [show choose (n + 1) (k + 1) = choose n k + choose n (k + 1) from rfl]
    rw [choose_gt n k (by omega), choose_gt n (k + 1) (by omega)]

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [show choose (n + 1) (n + 1) = choose n n + choose n (n + 1) from rfl]
    rw [choose_self n, choose_gt n (n + 1) (by omega)]

theorem choose_zero : ∀ n, choose n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem choose_le_pow : ∀ n k, choose n k ≤ n ^ k
  | 0, 0 => by
    rw [choose, Nat.pow_zero]
    exact Nat.le_refl _
  | 0, _ + 1 => by
    rw [choose, Nat.pow_succ]
    exact Nat.zero_le _
  | _ + 1, 0 => by
    rw [choose, Nat.pow_zero]
    exact Nat.le_refl _
  | n + 1, k + 1 => by
    rw [show choose (n + 1) (k + 1) = choose n k + choose n (k + 1) from rfl]
    have hadd := Nat.add_le_add (choose_le_pow n k) (choose_le_pow n (k + 1))
    have hfac : n ^ k + n ^ (k + 1) = n ^ k * (n + 1) := by
      rw [Nat.pow_succ]
      calc
        n ^ k + n ^ k * n = n ^ k * 1 + n ^ k * n := by rw [Nat.mul_one]
        _ = n ^ k * (1 + n) := by rw [← Nat.mul_add]
        _ = n ^ k * (n + 1) := by rw [Nat.add_comm]
    have hbase : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
    have hmul : n ^ k * (n + 1) ≤ (n + 1) ^ k * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) hbase
    have hpow : (n + 1) ^ k * (n + 1) = (n + 1) ^ (k + 1) := by rw [Nat.pow_succ]
    calc
      choose n k + choose n (k + 1) ≤ n ^ k + n ^ (k + 1) := hadd
      _ = n ^ k * (n + 1) := hfac
      _ ≤ (n + 1) ^ k * (n + 1) := hmul
      _ = (n + 1) ^ (k + 1) := hpow

theorem mul_le_cancel (c a b : Nat) (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  if hab : a ≤ b then
    exact hab
  else
    have hba : b < a := Nat.lt_of_not_ge hab
    have hsum : c * b + c ≤ c * a := by
      have hsucc : b + 1 ≤ a := Nat.succ_le_of_lt hba
      have hmul : c * (b + 1) ≤ c * a := Nat.mul_le_mul_left c hsucc
      rwa [Nat.mul_add, Nat.mul_one] at hmul
    have hlt : c * b < c * b + c := Nat.lt_add_of_pos_right hc
    exact False.elim (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hlt hsum) h)

theorem partial_pascal (n L : Nat) : ∀ j, j ≤ n →
    sumTerms (n + 1) L (j + 1) =
      L * sumTerms n L (j + 1) + sumTerms n L j := by
  intro j
  induction j with
  | zero =>
    intro _
    have htop : (0 : Nat) ≤ n + 1 := Nat.zero_le _
    have hlow : (0 : Nat) ≤ n := Nat.zero_le _
    have hL : sumTerms (n + 1) L 1 = L ^ (n + 1) := by
      have hform : sumTerms (n + 1) L 1 =
          sumTerms (n + 1) L 0 +
            (if 0 ≤ n + 1 then choose (n + 1) 0 * L ^ ((n + 1) - 0) else 0) := rfl
      rw [hform, sumTerms, if_pos htop, Nat.sub_zero, choose_zero (n + 1),
        Nat.zero_add, Nat.one_mul]
    have hR : sumTerms n L 1 = L ^ n := by
      have hform : sumTerms n L 1 =
          sumTerms n L 0 + (if 0 ≤ n then choose n 0 * L ^ (n - 0) else 0) := rfl
      rw [hform, sumTerms, if_pos hlow, choose_zero n, Nat.sub_zero, Nat.zero_add,
        Nat.one_mul]
    have h0 : sumTerms n L 0 = 0 := rfl
    calc
      sumTerms (n + 1) L 1 = L ^ (n + 1) := hL
      _ = L ^ n * L := by rw [Nat.pow_succ]
      _ = L * L ^ n := by rw [Nat.mul_comm]
      _ = L * L ^ n + 0 := (Nat.add_zero _).symm
      _ = L * sumTerms n L 1 + 0 := by rw [← hR]
      _ = L * sumTerms n L 1 + sumTerms n L 0 :=
            congrArg (fun t => L * sumTerms n L 1 + t) h0.symm
  | succ j ih =>
    intro hj
    have ih' := ih (Nat.le_of_succ_le hj)
    have hcut : j + 1 ≤ n + 1 := by omega
    have hlow : j ≤ n := Nat.le_of_succ_le hj
    have hnext : j + 1 ≤ n := hj
    have hL : sumTerms (n + 1) L (j + 1 + 1) =
        sumTerms (n + 1) L (j + 1) +
          choose (n + 1) (j + 1) * L ^ ((n + 1) - (j + 1)) := by
      have hform : sumTerms (n + 1) L ((j + 1) + 1) =
          sumTerms (n + 1) L (j + 1) +
            (if j + 1 ≤ n + 1 then
              choose (n + 1) (j + 1) * L ^ ((n + 1) - (j + 1)) else 0) := rfl
      rw [hform, if_pos hcut]
    have hRn : sumTerms n L (j + 1 + 1) =
        sumTerms n L (j + 1) + choose n (j + 1) * L ^ (n - (j + 1)) := by
      have hform : sumTerms n L ((j + 1) + 1) =
          sumTerms n L (j + 1) +
            (if j + 1 ≤ n then choose n (j + 1) * L ^ (n - (j + 1)) else 0) := rfl
      rw [hform, if_pos hnext]
    have hRj : sumTerms n L (j + 1) =
        sumTerms n L j + choose n j * L ^ (n - j) := by
      have hform : sumTerms n L (j + 1) =
          sumTerms n L j +
            (if j ≤ n then choose n j * L ^ (n - j) else 0) := rfl
      rw [hform, if_pos hlow]
    have hexp : (n + 1) - (j + 1) = n - j := by omega
    have hpow : L ^ (n - j) = L ^ (n - (j + 1)) * L := by
      have hstep : n - (j + 1) + 1 = n - j := by omega
      rw [← hstep, Nat.pow_succ]
    have hpascal : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := rfl
    have hsplit : L * sumTerms n L (j + 1) + sumTerms n L j +
          (choose n j * L ^ (n - j) +
            choose n (j + 1) * (L ^ (n - (j + 1)) * L)) =
        (L * sumTerms n L (j + 1) + sumTerms n L j + choose n j * L ^ (n - j)) +
          choose n (j + 1) * (L ^ (n - (j + 1)) * L) := by
      rw [← Nat.add_assoc]
    have hinner : L * sumTerms n L (j + 1) + sumTerms n L j + choose n j * L ^ (n - j) =
        L * sumTerms n L (j + 1) + (sumTerms n L j + choose n j * L ^ (n - j)) := by
      rw [Nat.add_assoc]
    have hcomm : choose n (j + 1) * (L ^ (n - (j + 1)) * L) =
        L * (choose n (j + 1) * L ^ (n - (j + 1))) := by
      calc
        choose n (j + 1) * (L ^ (n - (j + 1)) * L)
            = choose n (j + 1) * L ^ (n - (j + 1)) * L := by rw [← Nat.mul_assoc]
        _ = L * (choose n (j + 1) * L ^ (n - (j + 1))) := by rw [Nat.mul_comm]
    have hmove : (L * sumTerms n L (j + 1) + sumTerms n L (j + 1)) +
          choose n (j + 1) * (L ^ (n - (j + 1)) * L) =
        (L * sumTerms n L (j + 1) +
            L * (choose n (j + 1) * L ^ (n - (j + 1)))) +
          sumTerms n L (j + 1) := by
      rw [hcomm, Nat.add_assoc, Nat.add_comm (sumTerms n L (j + 1)), ← Nat.add_assoc]
    have hfactor : L * sumTerms n L (j + 1) +
          L * (choose n (j + 1) * L ^ (n - (j + 1))) =
        L * (sumTerms n L (j + 1) + choose n (j + 1) * L ^ (n - (j + 1))) := by
      rw [← Nat.mul_add]
    calc
      sumTerms (n + 1) L (j + 1 + 1)
          = sumTerms (n + 1) L (j + 1) +
              choose (n + 1) (j + 1) * L ^ (n - j) := by rw [hL, hexp]
      _ = L * sumTerms n L (j + 1) + sumTerms n L j +
              (choose n j + choose n (j + 1)) * L ^ (n - j) := by
            rw [ih', hpascal]
      _ = L * sumTerms n L (j + 1) + sumTerms n L j +
              (choose n j * L ^ (n - j) + choose n (j + 1) * L ^ (n - j)) := by
            rw [Nat.add_mul]
      _ = L * sumTerms n L (j + 1) + sumTerms n L j +
              (choose n j * L ^ (n - j) +
                choose n (j + 1) * (L ^ (n - (j + 1)) * L)) := by
            rw [hpow]
      _ = (L * sumTerms n L (j + 1) + sumTerms n L j + choose n j * L ^ (n - j)) +
              choose n (j + 1) * (L ^ (n - (j + 1)) * L) := hsplit
      _ = (L * sumTerms n L (j + 1) +
              (sumTerms n L j + choose n j * L ^ (n - j))) +
              choose n (j + 1) * (L ^ (n - (j + 1)) * L) := by
            rw [hinner]
      _ = (L * sumTerms n L (j + 1) + sumTerms n L (j + 1)) +
              choose n (j + 1) * (L ^ (n - (j + 1)) * L) := by
            rw [← hRj]
      _ = (L * sumTerms n L (j + 1) +
              L * (choose n (j + 1) * L ^ (n - (j + 1)))) +
              sumTerms n L (j + 1) := hmove
      _ = L * (sumTerms n L (j + 1) + choose n (j + 1) * L ^ (n - (j + 1))) +
              sumTerms n L (j + 1) := by
            rw [hfactor]
      _ = L * sumTerms n L (j + 1 + 1) + sumTerms n L (j + 1) := by rw [hRn]

theorem sum_last (n L : Nat) : sumTerms n L (n + 1) = sumTerms n L n + 1 := by
  have hform : sumTerms n L (n + 1) =
      sumTerms n L n + (if n ≤ n then choose n n * L ^ (n - n) else 0) := rfl
  rw [hform, if_pos (Nat.le_refl n), choose_self n, Nat.sub_self, Nat.pow_zero, Nat.mul_one]

theorem sum_full_succ (n L : Nat) :
    sumTerms (n + 1) L (n + 2) = (L + 1) * sumTerms n L (n + 1) := by
  have hpartial := partial_pascal n L n (Nat.le_refl n)
  have hlastN := sum_last n L
  have hlast := sum_last (n + 1) L
  have hone : 1 ≤ sumTerms n L (n + 1) := by
    rw [hlastN]
    omega
  calc
    sumTerms (n + 1) L (n + 2)
        = sumTerms (n + 1) L (n + 1) + 1 := hlast
    _ = L * sumTerms n L (n + 1) + sumTerms n L n + 1 := by rw [hpartial]
    _ = L * sumTerms n L (n + 1) + (sumTerms n L (n + 1) - 1) + 1 := by
          rw [hlastN]
          omega
    _ = L * sumTerms n L (n + 1) + sumTerms n L (n + 1) := by
          have hback : sumTerms n L (n + 1) - 1 + 1 = sumTerms n L (n + 1) :=
            Nat.sub_add_cancel hone
          rw [Nat.add_assoc, hback]
    _ = (L + 1) * sumTerms n L (n + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sum_full (n L : Nat) : sumTerms n L (n + 1) = (L + 1) ^ n := by
  induction n with
  | zero =>
    rw [sum_last 0 L, sumTerms, Nat.zero_add, Nat.pow_zero]
  | succ n ih =>
    rw [sum_full_succ n L, ih, Nat.pow_succ, Nat.mul_comm]

theorem powSum_shift (n : Nat) : ∀ j, j ≤ n + 1 →
    powSum (n + 1) (j + 1) = 2 ^ (n + 1) + powSum n j := by
  intro j
  induction j with
  | zero =>
    intro _
    have hform : powSum (n + 1) 1 =
        powSum (n + 1) 0 + if 0 ≤ n + 1 then 2 ^ ((n + 1) - 0) else 0 := rfl
    rw [hform, if_pos (by omega), Nat.sub_zero]
    simp [powSum]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hjn : j ≤ n := by omega
    have hcut : j + 1 ≤ n + 1 := hj
    have hL : powSum (n + 1) (j + 1 + 1) =
        powSum (n + 1) (j + 1) + 2 ^ ((n + 1) - (j + 1)) := by
      have hform : powSum (n + 1) ((j + 1) + 1) =
          powSum (n + 1) (j + 1) +
            (if j + 1 ≤ n + 1 then 2 ^ ((n + 1) - (j + 1)) else 0) := rfl
      rw [hform, if_pos hcut]
    have hR : powSum n (j + 1) = powSum n j + 2 ^ (n - j) := by
      have hform : powSum n (j + 1) =
          powSum n j + (if j ≤ n then 2 ^ (n - j) else 0) := rfl
      rw [hform, if_pos hjn]
    have hexp : (n + 1) - (j + 1) = n - j := by omega
    rw [hL, ih', hR, hexp, Nat.add_assoc]

theorem powSum_full : ∀ n, powSum n (n + 1) = 2 ^ (n + 1) - 1
  | 0 => by
    have hform : powSum 0 1 = powSum 0 0 + if 0 ≤ 0 then 2 ^ (0 - 0) else 0 := rfl
    rw [hform, if_pos (Nat.le_refl 0), Nat.sub_self, Nat.pow_zero]
    simp [powSum]
  | n + 1 => by
    rw [powSum_shift n (n + 1) (Nat.le_refl _), powSum_full n]
    have ha : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by omega)
    have htwo : 2 * 2 ^ (n + 1) = 2 ^ (n + 2) := by
      rw [Nat.mul_comm]
      exact (Nat.pow_succ 2 (n + 1)).symm
    have hsum : 2 ^ (n + 1) + (2 ^ (n + 1) - 1) = 2 * 2 ^ (n + 1) - 1 := by
      omega
    rw [hsum, htwo]

theorem term_le (n i M : Nat) (hi : i ≤ n) (hM : 2 * n ≤ M) :
    choose n i * 2 ^ n * M ^ (n - i) ≤ 2 ^ (n - i) * M ^ n := by
  have hchoose : choose n i * 2 ^ i ≤ (n * 2) ^ i := by
    have h1 := Nat.mul_le_mul_right (2 ^ i) (choose_le_pow n i)
    rw [← Nat.mul_pow] at h1
    exact h1
  have hbase : (n * 2) ^ i ≤ M ^ i := by
    have hnm : n * 2 ≤ M := by rw [Nat.mul_comm]; exact hM
    exact Nat.pow_le_pow_left hnm i
  have hci : choose n i * 2 ^ i ≤ M ^ i := Nat.le_trans hchoose hbase
  have hmul := Nat.mul_le_mul_right (2 ^ (n - i) * M ^ (n - i)) hci
  have h2 : 2 ^ i * 2 ^ (n - i) = 2 ^ n := by
    rw [← pow_add]
    exact congrArg (fun t => 2 ^ t) (by rw [Nat.add_comm, Nat.sub_add_cancel hi])
  have hinner : 2 ^ i * (2 ^ (n - i) * M ^ (n - i)) =
      2 ^ i * 2 ^ (n - i) * M ^ (n - i) := by
    rw [← Nat.mul_assoc]
  have hleft : choose n i * 2 ^ i * (2 ^ (n - i) * M ^ (n - i)) =
      choose n i * 2 ^ n * M ^ (n - i) := by
    calc
      choose n i * 2 ^ i * (2 ^ (n - i) * M ^ (n - i))
          = choose n i * (2 ^ i * (2 ^ (n - i) * M ^ (n - i))) := by rw [Nat.mul_assoc]
      _ = choose n i * (2 ^ i * 2 ^ (n - i) * M ^ (n - i)) := by rw [hinner]
      _ = choose n i * (2 ^ n * M ^ (n - i)) := by rw [h2]
      _ = choose n i * 2 ^ n * M ^ (n - i) := by rw [← Nat.mul_assoc]
  have hMexp : i + (n - i) = n := by rw [Nat.add_comm, Nat.sub_add_cancel hi]
  have hright : M ^ i * (2 ^ (n - i) * M ^ (n - i)) = 2 ^ (n - i) * M ^ n := by
    calc
      M ^ i * (2 ^ (n - i) * M ^ (n - i))
          = M ^ i * 2 ^ (n - i) * M ^ (n - i) := by rw [← Nat.mul_assoc]
      _ = 2 ^ (n - i) * M ^ i * M ^ (n - i) := by rw [Nat.mul_comm (M ^ i)]
      _ = 2 ^ (n - i) * (M ^ i * M ^ (n - i)) := by rw [Nat.mul_assoc]
      _ = 2 ^ (n - i) * M ^ n := by rw [← pow_add, hMexp]
  rw [hleft, hright] at hmul
  exact hmul

theorem sum_bound (n M : Nat) (hM : 2 * n ≤ M) : ∀ cut, cut ≤ n + 1 →
    2 ^ n * sumTerms n M cut ≤ powSum n cut * M ^ n := by
  intro cut
  induction cut with
  | zero =>
    intro _
    rw [sumTerms, powSum, Nat.mul_zero, Nat.zero_mul]
    exact Nat.le_refl _
  | succ cut ih =>
    intro hcut
    have ih' := ih (by omega)
    have hle : cut ≤ n := by omega
    have hsum : sumTerms n M (cut + 1) =
        sumTerms n M cut + choose n cut * M ^ (n - cut) := by
      have hform : sumTerms n M (cut + 1) =
          sumTerms n M cut +
            (if cut ≤ n then choose n cut * M ^ (n - cut) else 0) := rfl
      rw [hform, if_pos hle]
    have hpow : powSum n (cut + 1) = powSum n cut + 2 ^ (n - cut) := by
      have hform : powSum n (cut + 1) =
          powSum n cut + (if cut ≤ n then 2 ^ (n - cut) else 0) := rfl
      rw [hform, if_pos hle]
    have hterm := term_le n cut M hle hM
    have hadd := Nat.add_le_add ih' hterm
    have hsplit : 2 ^ n * sumTerms n M (cut + 1) =
        2 ^ n * sumTerms n M cut + choose n cut * 2 ^ n * M ^ (n - cut) := by
      rw [hsum, Nat.mul_add]
      calc
        2 ^ n * sumTerms n M cut + 2 ^ n * (choose n cut * M ^ (n - cut))
            = 2 ^ n * sumTerms n M cut + 2 ^ n * choose n cut * M ^ (n - cut) := by
              rw [← Nat.mul_assoc]
        _ = 2 ^ n * sumTerms n M cut + choose n cut * 2 ^ n * M ^ (n - cut) := by
              rw [Nat.mul_comm (2 ^ n) (choose n cut)]
    have hjoin : powSum n cut * M ^ n + 2 ^ (n - cut) * M ^ n =
        powSum n (cut + 1) * M ^ n := by
      rw [hpow, Nat.add_mul]
    rw [hsplit]
    exact Nat.le_trans hadd (Nat.le_of_eq hjoin)

theorem step_le (n M : Nat) (_hn : 1 ≤ n) (hM : 2 * n ≤ M) : (M + 1) ^ n ≤ 2 * M ^ n := by
  have hbound := sum_bound n M hM (n + 1) (Nat.le_refl _)
  rw [sum_full n M, powSum_full n] at hbound
  have hloose : (2 ^ (n + 1) - 1) * M ^ n ≤ 2 ^ (n + 1) * M ^ n :=
    Nat.mul_le_mul_right _ (Nat.sub_le (2 ^ (n + 1)) 1)
  have hchain := Nat.le_trans hbound hloose
  have hident : 2 ^ (n + 1) * M ^ n = 2 ^ n * (2 * M ^ n) := by
    calc
      2 ^ (n + 1) * M ^ n = (2 ^ n * 2) * M ^ n := by rw [Nat.pow_succ]
      _ = 2 ^ n * (2 * M ^ n) := by rw [Nat.mul_assoc]
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
  exact mul_le_cancel (2 ^ n) ((M + 1) ^ n) (2 * M ^ n) hpos (by rw [← hident]; exact hchain)

theorem pow_le_four (n L : Nat) (hn : 1 ≤ n) : L ^ n ≤ (2 * n) ^ n * 4 ^ L := by
  induction L with
  | zero =>
    rw [Nat.zero_pow (by omega : 0 < n)]
    exact Nat.zero_le _
  | succ L ih =>
    if hsmall : L + 1 ≤ 2 * n then
      have hpow := Nat.pow_le_pow_left hsmall n
      have hone : 1 ≤ 4 ^ (L + 1) := Nat.one_le_pow (L + 1) 4 (by omega)
      have hmul := Nat.mul_le_mul_left ((2 * n) ^ n) hone
      rw [Nat.mul_one] at hmul
      exact Nat.le_trans hpow hmul
    else
      have hL : 2 * n ≤ L := by omega
      have hstep := step_le n L hn hL
      have htwo : 2 * ((2 * n) ^ n * 4 ^ L) ≤ (2 * n) ^ n * 4 ^ (L + 1) := by
        have h24 : 2 * 4 ^ L ≤ 4 * 4 ^ L := Nat.mul_le_mul_right _ (by omega : (2 : Nat) ≤ 4)
        have h4 : 4 * 4 ^ L = 4 ^ (L + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hassoc : 2 * ((2 * n) ^ n * 4 ^ L) = (2 * n) ^ n * (2 * 4 ^ L) := by
          calc
            2 * ((2 * n) ^ n * 4 ^ L) = 2 * (2 * n) ^ n * 4 ^ L := by rw [← Nat.mul_assoc]
            _ = (2 * n) ^ n * 2 * 4 ^ L := by rw [Nat.mul_comm 2 ((2 * n) ^ n)]
            _ = (2 * n) ^ n * (2 * 4 ^ L) := by rw [Nat.mul_assoc]
        have hmul := Nat.mul_le_mul_left ((2 * n) ^ n) h24
        rw [hassoc]
        rw [h4] at hmul
        exact hmul
      calc
        (L + 1) ^ n ≤ 2 * L ^ n := hstep
        _ ≤ 2 * ((2 * n) ^ n * 4 ^ L) := Nat.mul_le_mul_left 2 ih
        _ ≤ (2 * n) ^ n * 4 ^ (L + 1) := htwo

theorem div2_lt (n b : Nat) (_hb : 0 < b) (h : n < 2 * b) : n / 2 < b := by
  if hge : b ≤ n / 2 then
    have hmul : 2 * b ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 hge
    exact False.elim (Nat.not_le_of_gt h (Nat.le_trans hmul (Nat.mul_div_le n 2)))
  else
    exact Nat.lt_of_not_ge hge

theorem n_lt_two_pow (n : Nat) (hn : 1 ≤ n) : n < 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    if h0 : n = 0 then
      subst h0
      omega
    else
      have ih' := ih (by omega)
      have h1 : n + 1 < 2 ^ n + 1 := Nat.succ_lt_succ ih'
      have h2 : 2 ^ n + 1 ≤ 2 ^ n + 2 ^ n :=
        Nat.add_le_add_left (Nat.one_le_pow n 2 (by omega)) (2 ^ n)
      have h3 : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by
        rw [← Nat.two_mul, Nat.pow_succ, Nat.mul_comm]
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_of_eq h3))

theorem log2Aux_spec : ∀ fuel n, 1 ≤ n → n < 2 ^ fuel →
    2 ^ log2Aux fuel n ≤ n ∧ n < 2 ^ (log2Aux fuel n + 1)
  | 0, _, hn, hfuel => by
    rw [Nat.pow_zero] at hfuel
    omega
  | fuel + 1, n, hn, hfuel => by
    if hsmall : n ≤ 1 then
      have h1 : n = 1 := by omega
      subst h1
      simp [log2Aux, Nat.pow_zero, Nat.pow_one]
    else
      have hdiv1 : 1 ≤ n / 2 := by omega
      have hfuel' : n / 2 < 2 ^ fuel := by
        have hpow : n < 2 * 2 ^ fuel := by
          rw [Nat.mul_comm]
          rw [← Nat.pow_succ]
          exact hfuel
        exact div2_lt n (2 ^ fuel) (Nat.pow_pos (by omega)) hpow
      have ih := log2Aux_spec fuel (n / 2) hdiv1 hfuel'
      simp [log2Aux, hsmall]
      let L := log2Aux fuel (n / 2)
      have hlow : 2 ^ (L + 1) ≤ n := by
        have hmul : 2 * 2 ^ L ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 ih.1
        have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by
          rw [Nat.pow_succ]
          rw [Nat.mul_comm]
        exact Nat.le_trans (Nat.le_of_eq hpow) (Nat.le_trans hmul (Nat.mul_div_le n 2))
      have hhigh : n < 2 ^ (L + 1 + 1) := by
        have hhalf : n / 2 + 1 ≤ 2 ^ (L + 1) := Nat.succ_le_of_lt ih.2
        have hsub : n / 2 ≤ 2 ^ (L + 1) - 1 := by
          have hback : n / 2 = n / 2 + 1 - 1 := by rw [Nat.add_sub_cancel]
          rw [hback]
          exact Nat.sub_le_sub_right hhalf 1
        have hmod : n % 2 ≤ 1 := by
          rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
          · rw [h0]
            exact Nat.zero_le _
          · rw [h1]
            exact Nat.le_refl _
        have hsplit : n ≤ 2 * (n / 2) + 1 := by
          have heq : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
          calc
            n = 2 * (n / 2) + n % 2 := heq
            _ ≤ 2 * (n / 2) + 1 := Nat.add_le_add (Nat.le_refl _) hmod
        have hmul := Nat.mul_le_mul_left 2 hsub
        have hnum : 2 * (2 ^ (L + 1) - 1) + 1 < 2 * 2 ^ (L + 1) := by omega
        have htwo : 2 * 2 ^ (L + 1) = 2 ^ (L + 1 + 1) := by
          rw [Nat.mul_comm]
          exact (Nat.pow_succ 2 (L + 1)).symm
        have hlt : 2 * (2 ^ (L + 1) - 1) + 1 < 2 ^ (L + 1 + 1) := by
          rw [htwo] at hnum
          exact hnum
        exact Nat.lt_of_le_of_lt (Nat.le_trans hsplit (Nat.add_le_add_right hmul 1)) hlt
      exact ⟨hlow, hhigh⟩

theorem log2_bounds (n : Nat) (hn : 1 ≤ n) :
    2 ^ log2 n ≤ n ∧ n < 2 ^ (log2 n + 1) :=
  log2Aux_spec n n hn (n_lt_two_pow n hn)

theorem four_eq_sq (L : Nat) : 4 ^ L = (2 ^ L) ^ 2 := by
  have h22 : 2 ^ 2 = 4 := by rw [Nat.pow_succ, Nat.pow_one]
  calc
    4 ^ L = (2 ^ 2) ^ L := by rw [← h22]
    _ = 2 ^ (2 * L) := by rw [← Nat.pow_mul]
    _ = 2 ^ (L * 2) := by rw [Nat.mul_comm]
    _ = (2 ^ L) ^ 2 := by rw [Nat.pow_mul]

theorem log_pow_le (k x : Nat) (hk : 1 ≤ k) (hx : 1 ≤ x) :
    log2 x ^ (2 * k) ≤ (4 * k) ^ (2 * k) * x ^ 2 := by
  have hspec := log2_bounds x hx
  have hfour := pow_le_four (2 * k) (log2 x) (by omega)
  have hsq : 4 ^ log2 x ≤ x ^ 2 := by
    rw [four_eq_sq]
    exact Nat.pow_le_pow_left hspec.1 2
  have hmul := Nat.mul_le_mul_left ((2 * (2 * k)) ^ (2 * k)) hsq
  have hcoeff : 2 * (2 * k) = 4 * k := by omega
  calc
    log2 x ^ (2 * k) ≤ (2 * (2 * k)) ^ (2 * k) * 4 ^ log2 x := hfour
    _ ≤ (2 * (2 * k)) ^ (2 * k) * x ^ 2 := hmul
    _ = (4 * k) ^ (2 * k) * x ^ 2 := by rw [hcoeff]

/-- `x (log₂ x) ^ 2` raised to `k` fits in the integer clearing of `x ^ (1 + 2/k)`. -/
theorem diagonal_fits (k x : Nat) (hk : 1 ≤ k) (hx : 1 ≤ x) :
    (x * log2 x ^ 2) ^ k ≤ ((4 * k) ^ 2) ^ k * x ^ (k + 2) := by
  have h := log_pow_le k x hk hx
  have hmul := Nat.mul_le_mul_left (x ^ k) h
  have hleft : x ^ k * log2 x ^ (2 * k) = (x * log2 x ^ 2) ^ k := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hright : x ^ k * ((4 * k) ^ (2 * k) * x ^ 2) =
      ((4 * k) ^ 2) ^ k * x ^ (k + 2) := by
    calc
      x ^ k * ((4 * k) ^ (2 * k) * x ^ 2)
          = x ^ k * (4 * k) ^ (2 * k) * x ^ 2 := by rw [← Nat.mul_assoc]
      _ = (4 * k) ^ (2 * k) * x ^ k * x ^ 2 := by rw [Nat.mul_comm (x ^ k)]
      _ = (4 * k) ^ (2 * k) * (x ^ k * x ^ 2) := by rw [Nat.mul_assoc]
      _ = ((4 * k) ^ 2) ^ k * x ^ (k + 2) := by
            rw [← Nat.pow_mul, ← pow_add]
  rw [hleft, hright] at hmul
  exact hmul

end GRH.DiagonalBudget

#print axioms GRH.DiagonalBudget.log_pow_le
#print axioms GRH.DiagonalBudget.diagonal_fits
#print axioms GRH.DiagonalBudget.log2_bounds
