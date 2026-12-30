import Gln.GaussianModel.AbcAndZeta.WittVanishing.Gluing.Pullback
import Gln.GaussianModel.AbcAndZeta.WittVanishing.Interpolant.Subrings
import Gln.GaussianModel.AbcAndZeta.WittVanishing.OneDenominator.Main
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Module Real

namespace WittVanishing

open OrderWithModulus

variable (F : Type) [Field F] [NumberField F]

theorem smallInterpolantsAbove_criticalValues (n : ℕ) :
    SmallInterpolantsAbove n 1 (criticalValues F n).toSubring :=
  smallInterpolantsAbove_of_isCriticalValue one_ne_zero
    (logHouse_one.trans_le (by positivity)) (by simp [criticalValues, IsCriticalValue])

class HasSmallInterpolants : Prop where
  top (n) : SmallInterpolantsAbove n (degreeDiscrError F 2) (⊤ : Subring (𝓞 F))
  exists_order (n : ℕ) : ∃ R : OrderWithModulus F,
    R.minkowskiThreshold ≤ logDegreeRootDiscr F + n ^ 2 * logRootDiscr F ∧
      SmallInterpolantsAbove n 1 R.toSubring

instance (priority := low) : HasSmallInterpolants F where
  exists_order n :=
    ⟨_, minkowskiThreshold_criticalValues_le F n, smallInterpolantsAbove_criticalValues F n⟩
  top n S := by
    obtain ⟨m, ne, size_le, flat⟩ := (criticalValues F n).exists_ne_zero_mul_mem
    have one_le : (1 : ℝ) ≤ n ^ 2 := one_le_pow₀ (mod_cast S.depth_pos)
    replace size_le : logHouse m ≤ 16 * n ^ 2 * degreeDiscrError F 2 := by
      grw [size_le, minkowskiThreshold_criticalValues_le, logRootDiscr_le_logDegreeRootDiscr,
        logDegreeRootDiscr_le_mul_degreeDiscrError F two_pos]
      nlinarith [one_le_degreeDiscrError F 2]
    exact smallInterpolantsAbove_of_isCriticalValue ne size_le (fun x _ ↦ flat x) S

instance : HasSmallInterpolants ℚ where
  top _ := smallInterpolantsAbove_rat
  exists_order _ := ⟨top ℚ, by simp [minkowskiThreshold_top], smallInterpolantsAbove_rat⟩

def logDegreeExponent (n : ℕ) : ℕ := 2 ^ 30 * n ^ 2

variable {F} {a s n Y : ℕ} {Λ H : ℝ}

theorem exists_smallInterpolants {R : Subring (𝓞 F)} {μ : ℝ} {z Q : ℕ} (hn : 0 < n) (hμ : 0 ≤ μ)
    (supplied : SmallInterpolantsAbove n μ R) (le_z : 2 ^ 44 * n ^ 2 ≤ z) (Q_eq : Q = z ^ n)
    (large : Q * (2 * (z * (1 + log (finrank ℚ F)))) ^ (2 ^ 21 * n) ≤ H)
    (small : Q ^ 2 * μ ≤ H) (discr_le : logRootDiscr F ≤ H) (J : ℝ) (hJ : H ≤ Q * J) :
    ∃ S : DigitHeight.HeightScales F n, Nonempty (S.SmallInterpolants R) ∧ Q ≤ S.W ∧ S.J = J := by
  have z_pos : 0 < z := le_z.trans_lt' (by positivity)
  have le_Q : z ≤ Q := Q_eq ▸ Nat.le_self_pow hn.ne' z
  have cancel {x : ℝ} (le : Q * x ≤ H) : x ≤ J :=
    le_of_mul_le_mul_left (le.trans hJ) (mod_cast z_pos.trans_le le_Q)
  set ℓ := 1 + log (finrank ℚ F)
  have z_le : z ≤ z * ℓ := le_mul_of_one_le_right z.cast_nonneg (one_le_one_add_log_finrank F)
  have ℓ_le : ℓ ≤ z * ℓ := le_mul_of_one_le_left (by positivity) (mod_cast z_pos)
  obtain ⟨S, le_L, rfl⟩ := DigitHeight.exists_heightScales (F := F) hn (z_le.trans' (mod_cast le_z))
    (by linarith only [ℓ_le]) (cancel large)
  have mul_le : S.L ^ 8 * Q ≤ S.W := Q_eq ▸ S.pow_mul_pow_le_W (mod_cast z_le.trans le_L)
  replace discr_le : S.L ^ 8 * logRootDiscr F ≤ S.W * S.J := by
    have J_pos := S.J_pos
    grw [discr_le, hJ, ← mul_le, ← mul_assoc, Nat.cast_mul, Nat.cast_pow]
  replace small : 128 * n ^ 2 * μ ≤ S.J := cancel <| by
    grw [← small, sq (Q : ℝ), mul_assoc (Q : ℝ) Q,
      show (128 * n ^ 2 : ℝ) ≤ Q from mod_cast by omega]
  have L_pos : 0 < S.L := S.le_L.trans_lt' (by positivity)
  exact ⟨S, supplied S discr_le small, mul_le.trans'
    (Nat.le_mul_of_pos_left _ (by positivity)), rfl⟩

variable [HasBasesInIntervals F]
  (hn : 0 < n) (hY : 2 ^ (n + 8) ≤ Y) (ha : a ∈ Set.Ioc s Y) (hΛ : 0 ≤ Λ)
  (large : Y ^ (2 ^ 35 * ((s + 3) ^ 2 * a * n)) *
    (1 + log (finrank ℚ F)) ^ logDegreeExponent n ≤ H)
include hn hY ha hΛ large

theorem inVanishingRange {R : OrderWithModulus F} {μ : ℝ} (hμ : 1 ≤ μ)
    (supplied : SmallInterpolantsAbove n μ R.toSubring)
    (small : Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) * (Λ + μ) ≤ H)
    (defect_le : R.minkowskiThreshold ≤ H) : InVanishingRange R a s n Y Λ H := by
  obtain ⟨lt_a, a_le⟩ := ha
  have a_pos := lt_a.pos
  have Y_pos : 0 < Y := a_pos.trans_le a_le
  have le_Y : 256 * n ≤ Y := by
    grw [← hY, pow_add, ← n.lt_two_pow_self]
    omega
  let b := 2 * (s + 3) * a * n
  let z := Y ^ (2 ^ 12 * (s + 3) ^ 2 * a)
  let Q := z ^ n
  have le_b : (s + 2) * (a + 1) * n ≤ b := Nat.mul_le_mul_right n (by nlinarith only [a_pos])
  have le_degree : 2 ^ 11 * b ≤ Y ^ 15 :=
    calc _ = 2 ^ 12 * (s + 3) * a * n := by ring
      _ ≤ Y ^ 2 * Y ^ 2 * Y * Y := by
          gcongr ?_ * ?_ * ?_ * ?_ <;> nlinarith only [lt_a, a_le, le_Y, hn]
      _ = Y ^ 6 := by ring
      _ ≤ Y ^ 15 := Nat.pow_le_pow_right Y_pos (by omega)
  have dvd_z : Y ^ 15 ∣ z :=
    pow_dvd_pow Y (by nlinarith only [show 0 < (s + 3) ^ 2 * a by positivity])
  have dvd_Q : Y ^ 15 ∣ Q := dvd_z.pow hn.ne'
  have le_Q : (Y ^ 15) ^ (80 * (s + 3) * b) ≤ Q := by
    simp only [Q, z, b, ← pow_mul]
    exact Nat.pow_le_pow_right Y_pos (by linarith [((s + 3) ^ 2 * a * n).zero_le])
  have le_z : 2 ^ 44 * n ^ 2 ≤ z :=
    calc _ ≤ 256 ^ 15 * n ^ 15 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hn (by omega))
      _ ≤ z := by grw [← mul_pow, le_Y, Nat.le_of_dvd (by positivity) dvd_z]
  have one_le := one_le_one_add_log_finrank F
  set ℓ := 1 + log (finrank ℚ F)
  replace small : Q ^ 2 * (Λ + μ) ≤ H := small.trans_eq' <| by
    simp only [Q, z, Nat.cast_pow]
    ring
  replace large := calc Q * (2 * (z * ℓ)) ^ (2 ^ 21 * n)
    _ ≤ Q * (z * (z * ℓ)) ^ (2 ^ 21 * n) := by
        grw [show (2 : ℝ) ≤ z from mod_cast by nlinarith only [le_z, hn]]
    _ = Y ^ (2 ^ 12 * (1 + 2 ^ 22) * ((s + 3) ^ 2 * a * n)) * ℓ ^ (2 ^ 21 * n) := by
        simp only [Q, z, Nat.cast_pow]
        ring_nf
    _ ≤ Y ^ (2 ^ 35 * ((s + 3) ^ 2 * a * n)) * ℓ ^ (2 ^ 30 * n ^ 2) := by
        gcongr _ ^ (?_ * _) * _ ^ (?_ * ?_)
        exacts [mod_cast Y_pos, by norm_num, by norm_num, Nat.le_self_pow two_ne_zero n]
    _ ≤ H := large
  have discr_le : logRootDiscr F ≤ H := by
    grw [logRootDiscr_le_logDegreeRootDiscr, R.logDegreeRootDiscr_le_minkowskiThreshold, defect_le]
  have μ_le : Q ^ 2 * μ ≤ H := by grw [← small, ← hΛ, zero_add]
  have Λ_le : Q ^ 2 * Λ ≤ H := by grw [← small, ← hμ, ← zero_le_one, add_zero]
  have supply := exists_smallInterpolants hn (zero_le_one.trans hμ) supplied le_z rfl large μ_le
    discr_le
  have degree_le : (Y : ℝ) ^ 15 ≤ Q ^ 2 :=
    mod_cast Nat.le_of_dvd (by positivity) (dvd_Q.pow two_ne_zero)
  exact
    { vanishing := hasVanishing_of_smallInterpolants hn le_b le_degree dvd_Q le_Q Λ_le supply
      depth_pos := hn
      two_pow_le := hY
      width_le := a_le
      coeffSize_nonneg := hΛ
      coeffSize_le := by grw [degree_le, hμ, small]
      minkowskiThreshold_le := defect_le
      hasBasesInIntervals := inferInstance }

variable [HasSmallInterpolants F]

theorem inVanishingRange_top
    (small : Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) * (Λ + degreeDiscrError F 2) ≤ H) :
    InVanishingRange (.top F) a s n Y Λ H := by
  have one_le := one_le_degreeDiscrError F 2
  refine inVanishingRange hn hY ha hΛ large one_le (HasSmallInterpolants.top n) small ?_
  have eight_le : 8 ≤ Y ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) := by
    grw [← Nat.le_self_pow (by positivity [ha.1.pos]), ← hY, pow_add, ← n.one_le_two_pow]
    norm_num
  grw [minkowskiThreshold_top, logDegreeRootDiscr_le_mul_degreeDiscrError F two_pos, ← small, ← hΛ,
    zero_add, ← Nat.cast_pow, ← eight_le, Nat.cast_ofNat]

omit hY ha large in
theorem inVanishingRange_of_pow_mul_le {b y κ : ℕ} (hb : n + 8 ≤ b) (ha : a ∈ Set.Ioc s b)
    (hy : 2 ≤ y) (hκ : b ^ 18 ≤ κ) (large : y ^ κ * (Λ + degreeDiscrError F κ) ≤ H) :
    InVanishingRange (.top F) a s n ((y ^ b) ^ 2) Λ H := by
  obtain ⟨lt_a, a_le⟩ := ha
  have nine_le : 9 ≤ b := by omega
  have pow_le {c} (hc : c ≤ 2 ^ 35) :
      (((y ^ b) ^ 2 : ℕ) : ℝ) ^ (c * ((s + 3) ^ 2 * a * n)) ≤ y ^ κ := by
    rw [← pow_mul, Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (mod_cast by omega) <| calc
      _ ≤ b * 2 * (2 ^ 35 * ((2 * b) ^ 2 * b * b)) := by gcongr <;> omega
      _ ≤ 9 ^ 13 * b ^ 5 := by linarith [(b ^ 5).zero_le]
      _ ≤ κ := by grw [Nat.pow_le_pow_left nine_le, ← pow_add, hκ]
  have exponent_le : logDegreeExponent n ≤ κ :=
    calc 2 ^ 30 * n ^ 2 ≤ 9 ^ 16 * b ^ 2 := by gcongr ?_ * ?_ ^ 2 <;> omega
      _ ≤ κ := by grw [nine_le, ← pow_add, hκ]
  have two_le : 2 ≤ κ := (Nat.one_lt_pow (by omega) (by omega)).trans_le hκ
  have le_Y : 2 ^ b ≤ (y ^ b) ^ 2 :=
    (Nat.pow_le_pow_left hy b).trans (Nat.le_self_pow two_ne_zero _)
  have one_le := one_le_degreeDiscrError F κ
  refine inVanishingRange_top hn ((Nat.pow_le_pow_right two_pos hb).trans le_Y)
    ⟨lt_a, a_le.trans (b.lt_two_pow_self.le.trans le_Y)⟩ hΛ ?large ?small
  case large =>
    grw [← large, one_add_log_pow_le_degreeDiscrError, degreeDiscrError_mono F exponent_le,
      pow_le le_rfl, ← hΛ, zero_add]
  case small => grw [degreeDiscrError_mono F two_le, pow_le (by norm_num), large]

end WittVanishing
