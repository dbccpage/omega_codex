import Init

set_option autoImplicit false

/-!
Why the same remainder is counted `m` times while the error budget is paid once.

This file is Core Lean 4.33.0 (`import Init`). It does not inhabit the five frozen
endpoints in `lean4/grh-compact/src/Main.lean`. Those stay at contest score 49372.
-/

namespace GRH.ErrorPaidOnce

abbrev Difference (X R : Type) := X → X → R
abbrev ZeroRelation (R : Type) := R → Prop

/-- Repository meaning of `E(x,y) = Z(d(x,y))`, as `GrokSwarmCosmos.g02SamenessIsZero`. -/
def Sameness {X R : Type} (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop :=
  Z (D x y)

theorem sameness_eq_zero {X R : Type} (D : Difference X R) (Z : ZeroRelation R) (x y : X) :
    Sameness D Z x y = Z (D x y) := rfl

/-- Two inputs with one description and two required answers admit no decoder. -/
theorem no_decoder_of_collision {Inp Desc Ans : Type} (F : Inp → Ans) (q : Inp → Desc)
    (x y : Inp) (hq : q x = q y) (hF : F x ≠ F y) :
    ¬ ∃ decode : Desc → Ans, ∀ z, decode (q z) = F z := by
  intro h
  obtain ⟨decode, hdecode⟩ := h
  exact hF (by rw [← hdecode x, ← hdecode y, hq])

/-! ## The cycle at `s = 3/4`

`16 = 2^4`, so `16^(3/4) = 8`. The primitive-cycle zeta is the rational function
`(1 - 8/q) / (1 - 16/q)` at `q = 8`. The full shift on the same alphabet is
`1 / (1 - 16/q)`. The description records the same two Boolean flags for both examples.
The zero tests below use the values of these rational functions.
-/

def cycleZ (q : Rat) : Rat := (1 - 8 / q) / (1 - 16 / q)
def fullZ (q : Rat) : Rat := 1 / (1 - 16 / q)

theorem cycleZ_at_three_quarters : cycleZ 8 = 0 := by
  unfold cycleZ
  grind

theorem fullZ_at_three_quarters : fullZ 8 = -1 := by
  unfold fullZ
  grind

theorem fullZ_ne_zero : fullZ 8 ≠ 0 := by
  rw [fullZ_at_three_quarters]
  decide

structure RecoveryDesc where
  exactRecovery : Bool
  costPreservingReversal : Bool
  deriving DecidableEq

def sharedRecovery : RecoveryDesc := ⟨true, true⟩

theorem recovery_does_not_determine_vanishing :
    ¬ ∃ decode : RecoveryDesc → Bool,
      decode sharedRecovery = true ∧ decode sharedRecovery = false := by
  intro h
  obtain ⟨_, ht, hf⟩ := h
  exact Bool.noConfusion (ht.symm.trans hf)

/-! ## The budget is paid once

The record for this step keeps the total charge across the lifts. See
`AggregateLiftBudget.aggregate_lift_budget`. Equal shares are one certificate
of that total: every lift is charged `k * (logB * piece - direction)`, with
`m * (k * piece) = errorUnit`. -/

theorem error_paid_once (m k piece errorUnit logB direction : Int)
    (hPiece : m * (k * piece) = errorUnit) :
    m * (k * (logB * piece - direction)) =
      logB * errorUnit - m * (k * direction) := by
  have hmul : m * (k * (logB * piece)) = logB * (m * (k * piece)) := by
    simp only [Int.mul_left_comm, Int.mul_comm]
  have hsub : m * (k * (logB * piece - direction)) =
      m * (k * (logB * piece)) - m * (k * direction) := by
    simp only [Int.mul_sub]
  rw [hsub, hmul, hPiece]

/-- If `m` divides the budget, `m` copies of one remainder cost at most that one budget. -/
theorem square_root_scale_exact (m remainder budget : Int) (hm : 0 < m)
    (hDiv : m ∣ budget) (hStar : m * remainder ≤ budget) :
    remainder ≤ budget / m := by
  obtain ⟨q, hq⟩ := hDiv
  have hq0 : budget / m = q := by
    rw [hq]
    exact Int.mul_ediv_cancel_left q (Int.ne_of_gt hm)
  rw [hq0]
  have : m * remainder ≤ m * q := by rwa [← hq]
  exact Int.le_of_mul_le_mul_left this hm

inductive Record | cycle | fullShift

def recordDesc : Record → RecoveryDesc
  | Record.cycle => sharedRecovery
  | Record.fullShift => sharedRecovery

def recordZ : Record → Rat → Rat
  | Record.cycle => cycleZ
  | Record.fullShift => fullZ

def recordVanishes (record : Record) : Bool := decide (recordZ record 8 = 0)

theorem cycle_and_shift_share_a_description :
    recordDesc Record.cycle = recordDesc Record.fullShift := rfl

theorem cycle_and_shift_differ :
    recordVanishes Record.cycle ≠ recordVanishes Record.fullShift := by
  simp [recordVanishes, recordZ, cycleZ_at_three_quarters, fullZ_ne_zero]

theorem recovery_does_not_decode_vanishing :
    ¬ ∃ decode : RecoveryDesc → Bool, ∀ z, decode (recordDesc z) = recordVanishes z :=
  no_decoder_of_collision recordVanishes recordDesc Record.cycle Record.fullShift
    cycle_and_shift_share_a_description cycle_and_shift_differ

/-! ## `H ≥ 0` lets the missing-rank term go. A negative height does not. -/

theorem missing_rank_nonpos (d n H : Int) (hH : 0 ≤ H) (hn : n ≤ d) :
    (d - n) * (-H) ≤ 0 := by
  have hdn : 0 ≤ d - n := (Int.sub_nonneg_of_le hn)
  have hneg : -H ≤ 0 := Int.neg_nonpos_of_nonneg hH
  exact Int.mul_nonpos_of_nonneg_of_nonpos hdn hneg

theorem integral_forms_direct_star (d n m R H L delta V : Int)
    (hLong : d * (H - 3 * L) ≤ V + 2 * delta)
    (hV : V ≤ n * (H - m * R + L)) :
    n * (m * R) ≤ (n + 3 * d) * L + 2 * delta + (d - n) * (-H) := by
  have h1 : d * (H - 3 * L) = d * H - 3 * (d * L) := by
    rw [Int.mul_sub, Int.mul_left_comm]
  have h2 : n * (H - m * R + L) = n * H - n * (m * R) + n * L := by
    rw [Int.mul_add, Int.mul_sub]
  have h3 : (n + 3 * d) * L = n * L + 3 * (d * L) := by
    rw [Int.add_mul, Int.mul_assoc]
  have h4 : (d - n) * (-H) = n * H - d * H := by
    rw [Int.sub_mul, Int.mul_neg, Int.mul_neg, Int.sub_neg, Int.add_comm, ← Int.sub_eq_add_neg]
  rw [h1] at hLong
  rw [h2] at hV
  rw [h3, h4]
  omega

theorem star_without_crude_term (d n m R H L delta V : Int)
    (hLong : d * (H - 3 * L) ≤ V + 2 * delta)
    (hV : V ≤ n * (H - m * R + L))
    (hH : 0 ≤ H) (hn : n ≤ d) :
    n * (m * R) ≤ (n + 3 * d) * L + 2 * delta := by
  have h := integral_forms_direct_star d n m R H L delta V hLong hV
  have hterm := missing_rank_nonpos d n H hH hn
  calc n * (m * R) ≤ (n + 3 * d) * L + 2 * delta + (d - n) * (-H) := h
    _ ≤ (n + 3 * d) * L + 2 * delta + 0 := Int.add_le_add_left hterm _
    _ = (n + 3 * d) * L + 2 * delta := Int.add_zero _

/-- `H = -1` makes the term `(d - n) * (-H)` necessary. Same hypotheses, no crude bound. -/
theorem negative_height_needs_the_term :
    let d : Int := 2
    let n : Int := 1
    let m : Int := 1
    let R : Int := 1
    let H : Int := -1
    let L : Int := 0
    let delta : Int := 0
    let V : Int := -2
    d * (H - 3 * L) ≤ V + 2 * delta ∧
      V ≤ n * (H - m * R + L) ∧
      n * (m * R) ≤ (n + 3 * d) * L + 2 * delta + (d - n) * (-H) ∧
      ¬ n * (m * R) ≤ (n + 3 * d) * L + 2 * delta := by
  decide

/-- Jet above the prime sum: the interval fact used by `mainAmount_nonneg`. -/
theorem jet_above_prime (y logB jet prime : Int)
    (hy : 0 ≤ y) (hlog : 0 ≤ logB)
    (hjetLo : 20 * y * logB ≤ jet) (_hjetHi : jet ≤ 25 * y * logB)
    (_hpLo : 0 ≤ prime) (hpHi : prime ≤ y * logB) :
    y * logB ≤ jet - prime ∧ 0 ≤ jet - prime := by
  have hgap : 20 * y * logB - y * logB ≤ jet - prime := Int.sub_le_sub hjetLo hpHi
  have hyl : 0 ≤ y * logB := Int.mul_nonneg hy hlog
  have h19 : y * logB ≤ 19 * (y * logB) := by
    have h1 : (1 : Int) * (y * logB) ≤ 19 * (y * logB) :=
      Int.mul_le_mul_of_nonneg_right (by decide : (1 : Int) ≤ 19) hyl
    simpa using h1
  have hsplit : 20 * y * logB - y * logB = 19 * (y * logB) := by
    have h20 : (20 : Int) * (y * logB) - y * logB = 19 * (y * logB) := by
      have hcoef : (20 : Int) - 1 = 19 := by decide
      calc (20 : Int) * (y * logB) - y * logB
          = 20 * (y * logB) - 1 * (y * logB) := by rw [Int.one_mul]
        _ = (20 - 1) * (y * logB) := by rw [Int.sub_mul]
        _ = 19 * (y * logB) := by rw [hcoef]
    have hassoc : 20 * y * logB = 20 * (y * logB) := by rw [Int.mul_assoc]
    have hassoc' : y * logB = 1 * (y * logB) := by rw [Int.one_mul]
    rw [hassoc]
    exact h20
  have hmain : y * logB ≤ jet - prime := by
    rw [hsplit] at hgap
    exact Int.le_trans h19 hgap
  refine ⟨hmain, ?_⟩
  exact Int.le_trans hyl hmain

end GRH.ErrorPaidOnce
