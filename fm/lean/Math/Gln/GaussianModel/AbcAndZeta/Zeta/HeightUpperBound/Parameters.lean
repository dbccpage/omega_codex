import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.UniformPoints
later_mathlib

open Function Set NumberField ModP FiltrationCone ModP.DigitProfile LatticeBox
open Fintype (card)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

structure HeightBoundParameters (L : Type) [Field L] [NumberField L] where
  Q : ℕ+
  w : ℕ
  n : ℕ
  ϖ : ℝ≥0
  I : 𝓞 L
  I_sq : I ^ 2 = -1
  prime : Nat.Prime Q
  not_dvd : ¬(Q : ℤ) ∣ discr L
  ϖ_pos : 0 < ϖ
  le_Q : (1000 : ℝ) ≤ Q
  two_le_w : 2 ≤ w
  mul_log_le : (2 * w + 5) * Real.log Q ≤ Q
  pow_le_n : Q ^ (6 * w) ≤ n

namespace HeightBoundParameters

variable {L : Type} [Field L] [NumberField L] (S : HeightBoundParameters L)

theorem one_le_Q_pow (j : ℕ) : (1 : ℝ) ≤ S.Q ^ j := one_le_pow₀ (by linarith [S.le_Q])

theorem one_le_log_Q : 1 ≤ Real.log S.Q :=
  (Real.le_log_iff_exp_le (by positivity)).2 (by linarith [Real.exp_one_lt_three, S.le_Q])

theorem n_pos : 0 < S.n := S.pow_le_n.trans_lt' (by positivity)

def δ : ℝ := (S.Q ^ S.w : ℝ)⁻¹

theorem δ_pos : 0 < S.δ := by
  unfold δ
  positivity

theorem δ_mul_sq_le_one : S.δ * S.Q ^ 2 ≤ 1 :=
  inv_mul_le_one_of_le₀ (pow_le_pow_right₀ (mod_cast S.Q.pos) S.two_le_w) (by positivity)

theorem mul_δ_le_one : 4000 * S.δ ≤ 1 := by
  have pos := S.δ_pos
  grw [← S.δ_mul_sq_le_one, ← S.le_Q]
  linarith

theorem le_sq_mul_n : 4000 ^ 2 ≤ (S.δ ^ 2) ^ 2 * S.n :=
  calc (4000 ^ 2 : ℝ) = (4000 * S.δ) ^ 2 * ((S.δ ^ 2) ^ 2 * (S.Q ^ (6 * S.w) : ℕ)) := by
        push_cast [δ]
        field
    _ ≤ _ := by
        grw [S.mul_δ_le_one, S.pow_le_n, one_pow, one_mul]
        positivity [S.δ_pos]

abbrev R : ℕ := 2 * S.w * S.n

abbrev cubeSide (b : ℕ) : ℕ := S.Q ^ (S.R + b * S.n)

abbrev N : ℕ := S.cubeSide 4

def heightPerWeight : ℝ := S.R * Real.log S.Q

theorem n_le_R : S.n ≤ S.R := Nat.le_mul_of_pos_left _ (by linarith [S.two_le_w])

theorem heightPerWeight_pos : 0 < S.heightPerWeight :=
  mul_pos (mod_cast S.n_pos.trans_le S.n_le_R) (one_pos.trans_le S.one_le_log_Q)

theorem mul_log_le_mul {m : ℕ} (le : m ≤ S.R + 5 * S.n) : m * Real.log S.Q ≤ S.n * S.Q := by
  grw [le]
  push_cast
  linear_combination (S.n : ℝ) * S.mul_log_le

abbrev upperEnd : ℝ≥0 := 3 * S.ϖ

abbrev supportLowerEnd : ℝ := S.upperEnd / S.Q

abbrev fullWindowLowerEnd : ℝ := S.upperEnd / S.Q ^ (2 * S.w + 4)

abbrev fullWindow : DigitProfile := window S.n S.fullWindowLowerEnd S.upperEnd

abbrev supportWindow : DigitProfile := window S.n S.supportLowerEnd S.upperEnd

def linearProfile : DigitProfile :=
  onLowDigits S.n ((S.R : ℝ≥0) • .ramp S.upperEnd * S.supportWindow 0)

theorem fullWindow_apply (μ : ℝ) :
    S.fullWindow 0 μ = if μ ∈ Ioc S.fullWindowLowerEnd S.upperEnd then 1 else 0 := by
  simp only [window_apply, S.n_pos, true_and]

theorem box_le_smul_fullWindow {k : ℕ} {γ : Profile} {ϱ : ℝ≥0} (hk : k ≤ S.n)
    (le : γ ≤ ϱ • S.fullWindow 0) :
    onLowDigits k γ ≤ ϱ • S.fullWindow := le_def.2 fun j μ => by
  by_cases hj : j < k
  · simpa [window_apply, hj, hj.trans_le hk, S.n_pos] using le μ
  · simp [hj]

theorem fullWindowLowerEnd_pos : 0 < S.fullWindowLowerEnd := by positivity [S.ϖ_pos]

theorem supportLowerEnd_pos : 0 < S.supportLowerEnd := by positivity [S.ϖ_pos]

theorem fullWindowLowerEnd_le_supportLowerEnd : S.fullWindowLowerEnd ≤ S.supportLowerEnd := by
  grw [fullWindowLowerEnd, pow_succ, ← S.one_le_Q_pow, one_mul]

theorem supportLowerEnd_le_upperEnd : S.supportLowerEnd ≤ S.upperEnd :=
  div_le_self (by positivity) (by linarith [S.le_Q])

def leastWeight : ℝ := 2 * S.w * S.supportLowerEnd

theorem supportLowerEnd_le_leastWeight : S.supportLowerEnd ≤ S.leastWeight :=
  le_mul_of_one_le_left S.supportLowerEnd_pos.le (mod_cast by linarith [S.two_le_w])

theorem leastWeight_pos : 0 < S.leastWeight :=
  S.supportLowerEnd_pos.trans_le S.supportLowerEnd_le_leastWeight

theorem fullWindowLowerEnd_le : S.fullWindowLowerEnd ≤ S.δ ^ 2 * S.leastWeight := by
  grw [← supportLowerEnd_le_leastWeight, fullWindowLowerEnd, pow_add _ (2 * S.w + 1) 3,
    ← S.one_le_Q_pow 3]
  exact le_of_eq (by unfold δ supportLowerEnd; field)

theorem mul_supportLowerEnd : S.Q * S.supportLowerEnd = S.upperEnd :=
  mul_div_cancel₀ _ (by positivity)

theorem isWindowSum_support (r : ℕ) :
    IsWindowSum S.Q (S.Q ^ r) (window r S.supportLowerEnd S.upperEnd) := by
  simpa only [pow_one, mul_one, S.mul_supportLowerEnd] using
    isWindowSum_window S.prime S.supportLowerEnd_pos r 1

theorem isWindowSum_fullWindow : IsWindowSum S.Q S.N S.fullWindow := by
  convert isWindowSum_window S.prime S.fullWindowLowerEnd_pos S.n (2 * S.w + 4) using 2
  · ring
  · exact (mul_div_cancel₀ _ (by positivity)).symm

theorem linearProfile_apply (j μ) : S.linearProfile j μ =
    S.R * μ.toNNReal * S.supportWindow j μ := by
  simp +contextual
    [linearProfile, window_apply, DFunLike.ite_apply, Profile.ramp, Real.toNNReal_le_iff_le_coe,
    S.n_pos, ite_and]

theorem linearProfile_le : S.linearProfile ≤ (S.R * S.upperEnd : ℝ≥0) • S.supportWindow :=
    le_def.2 fun j μ => le_of_not_gt fun lt => lt.not_ge <| by
  rw [linearProfile_apply] at lt ⊢
  grw [(isSupportedIn_window _ _ _ (right_ne_zero_of_mul lt.ne_zero)).2.2, Real.toNNReal_coe]
  rfl

theorem isCompactlySupported_linearProfile : S.linearProfile.IsCompactlySupported :=
  ((isCompactlySupported_window _ S.supportLowerEnd_pos _).smul _).of_le S.linearProfile_le

theorem le_fullWindow {a : DigitProfile} {ϱ : ℝ≥0} (le : a ≤ ϱ • S.supportWindow) :
    a ≤ ϱ • S.fullWindow :=
  le.trans <| smul_le_smul_of_nonneg_left
    (window_mono S.fullWindowLowerEnd_le_supportLowerEnd le_rfl) zero_le

theorem logInner_linearProfile {a : DigitProfile} {ϱ : ℝ≥0} (le : a ≤ ϱ • S.supportWindow) :
    logInner S.linearProfile a = S.R * lebesgueWeight a := by
  have inside := ((isSupportedIn_window ..).smul ϱ).of_le le
  have pointwise (j μ) : (S.linearProfile j μ * a j μ : ℝ) = S.R * (a j μ * |μ|) := by
    by_cases zero : a j μ = 0
    · simp [zero]
    have pos : 0 < μ := S.supportLowerEnd_pos.trans (inside zero).2.1
    simp [linearProfile_apply, (window_apply ..).trans (if_pos (inside zero)), pos.le,
      abs_of_pos pos, mul_assoc, mul_comm μ]
  simp only [logInner, lebesgueWeight, pointwise, MeasureTheory.integral_const_mul]

variable (κ : Type) [Fintype κ]

def lengthUnit : ℝ := √(card κ * (S.n * S.Q))

def heightErrorTerm : ℝ := S.upperEnd * (card κ * (S.n ^ 2 * Real.log S.Q))

def errorUnit : ℝ := S.δ * S.lengthUnit κ

theorem lengthUnit_nonneg : 0 ≤ S.lengthUnit κ := Real.sqrt_nonneg _

theorem lengthUnit_pos [Nonempty κ] : 0 < S.lengthUnit κ :=
  Real.sqrt_pos.2 (by positivity [S.n_pos])

theorem lengthUnit_sq : S.lengthUnit κ ^ 2 = card κ * (S.n * S.Q) := Real.sq_sqrt (by positivity)

theorem heightErrorTerm_nonneg : 0 ≤ S.heightErrorTerm κ := by
  unfold heightErrorTerm
  positivity

theorem errorUnit_nonneg : 0 ≤ S.errorUnit κ := mul_nonneg S.δ_pos.le (S.lengthUnit_nonneg κ)

theorem errorUnit_pos [Nonempty κ] : 0 < S.errorUnit κ := mul_pos S.δ_pos (S.lengthUnit_pos κ)

theorem mul_errorUnit_le_lengthUnit : 4000 * S.errorUnit κ ≤ S.lengthUnit κ := by
  grw [errorUnit, ← mul_assoc, S.mul_δ_le_one, one_mul]
  exact S.lengthUnit_nonneg κ

theorem errorUnit_sq_le : S.errorUnit κ ^ 2 ≤ card κ * S.n := by
  have small : S.δ ^ 2 * S.Q ≤ 1 := by
    nlinarith [S.δ_mul_sq_le_one, S.mul_δ_le_one, S.δ_pos, S.le_Q, mul_pos S.δ_pos S.δ_pos]
  grw [errorUnit, mul_pow, lengthUnit_sq, mul_left_comm, mul_left_comm _ (S.n : ℝ), small, mul_one]

theorem heightPerWeight_mul_le :
    S.upperEnd * S.heightPerWeight * (S.lengthUnit κ * S.errorUnit κ) ≤ S.heightErrorTerm κ := by
  have price_le : S.heightPerWeight ≤ S.n * S.Q := S.mul_log_le_mul le_self_add
  calc _ = S.upperEnd * S.heightPerWeight * (S.δ * S.lengthUnit κ ^ 2) := by
        unfold errorUnit
        ring
    _ ≤ S.upperEnd * (S.n * S.Q) * (S.δ * S.lengthUnit κ ^ 2) := by
        grw [price_le]
        positivity [S.δ_pos]
    _ = S.upperEnd * (card κ * S.n ^ 2) * (S.δ * S.Q ^ 2) := by
        rw [lengthUnit_sq]
        ring
    _ ≤ _ := by grw [S.δ_mul_sq_le_one, heightErrorTerm, ← S.one_le_log_Q, mul_one, mul_one]

theorem mul_carry_le : 2000 * (2 * √(card κ)) ≤ S.δ * S.errorUnit κ := by
  refine le_of_sq_le_sq ?_ (by positivity [S.δ_pos, S.errorUnit_nonneg κ])
  calc _ = (card κ * 4000 ^ 2 : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
    _ ≤ card κ * ((S.δ ^ 2) ^ 2 * S.n * S.Q ^ 1) := by
        grw [S.le_sq_mul_n, ← S.one_le_Q_pow, mul_one]
    _ = _ := by
        rw [errorUnit, mul_pow, mul_pow, lengthUnit_sq]
        ring

theorem mul_carry_le_errorUnit : 2000 * (2 * √(card κ)) ≤ S.errorUnit κ :=
  (S.mul_carry_le κ).trans
    (mul_le_of_le_one_left (S.errorUnit_nonneg κ) (by linarith [S.mul_δ_le_one]))

theorem two_mul_carry_le : 2 * (2 * √(card κ)) ≤ S.lengthUnit κ := by
  linarith [S.mul_carry_le_errorUnit κ, S.mul_errorUnit_le_lengthUnit κ, S.lengthUnit_nonneg κ]

theorem mul_carry_mul_le : 2000 * (2 * √(card κ) * S.lengthUnit κ) ≤
    S.errorUnit κ ^ 2 := by
  grw [← mul_assoc, S.mul_carry_le, mul_right_comm, sq, errorUnit]
  exact S.lengthUnit_nonneg κ

variable {b : ℕ}

variable (b) in
abbrev Cube : Type := κ → ZMod (S.cubeSide b)

variable (b) in
abbrev cubePoint : S.Cube κ b → κ → 𝓞 L := piIntCastHom κ L ∘ leastResidue

variable (X : FiltrationCone L) [DecidableEq κ]

theorem norm_one_le {m : ℕ} (le : m ≤ S.R + 5 * S.n) :
    ‖(1 : CenteredFamily X (κ → ZMod (S.Q ^ m)))‖ ≤ S.lengthUnit κ := by
  grw [norm_one, lengthUnit, ← S.mul_log_le_mul le]
  simp

theorem hasIsometricDigits_cubePoint : HasIsometricDigits X S.fullWindow (S.cubePoint κ 4) :=
  hasIsometricDigits_piIntCastHom S.isWindowSum_fullWindow.hasWindowModulus
    (uniformMod_leastResidue dvd_rfl)

variable {κ} in
abbrev cubeDigitFamily (a : κ → DigitProfile) : CenteredFamily X (S.Cube κ 4) :=
  digitFamily X a (S.cubePoint κ 4)

variable {X κ} in
theorem cubeDigitFamily_fullWindow : S.cubeDigitFamily X (fun _ : κ => S.fullWindow) = 1 :=
  digitFamily_window_leastResidue S.isWindowSum_fullWindow

omit [DecidableEq κ] in
theorem hasSmallCarry_cubePoint :
    HasSmallCarry (2 * √(card κ)) (S.cubePoint κ b) id (S.cubePoint κ b) :=
  hasSmallCarry_leastResidue_id.comp _

end HeightBoundParameters

end HeightUpperBound
