import Gln.ForMathlib.Arithmetic.DivisorBound
import Gln.ForMathlib.Height.Combination
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Frobenius
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Reduction
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.RootDiscriminant
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Modular NumberField Real Module SerreUniformityQuestion.GaloisImages

namespace SerreUniformityTheory

def AbcBound (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    absLogHeight₁ x ≤ 3 * (logRadical x + logRootDiscr F) + A * √(finrank ℚ F)

variable {p k : ℕ} [Fact p.Prime] {A : ℝ}

theorem SmallImagePoint.logRadical_le (S : SmallImagePoint p) :
    logRadical S.lambda ≤ log S.badModulus := by
  refine truncatedCount_le_log_of_residueChar_dvd (NeZero.ne _) fun v hv ↦ by_contra fun good ↦
    not_and_or.2 hv ?_
  obtain ⟨O, hO⟩ := v.exists_valuationSubring_comap_eq (algebraMap _ ℂ)
  have unit := (valuation_natCast_eq_one_iff hO).2 good
  simpa only [← v.valuation_eq_one_iff_of_comap_eq hO, map_sub, map_one, S.map_lambda]
    using valuation_modularLambda (S.valuation_six_mul_badModulus unit) (S.jInvariant_mem unit)

theorem absLogHeight₁_legendreJ_le {K : Type} [Field K] [NumberField K] (l : K) :
    absLogHeight₁ (legendreJ l) ≤ 13 * absLogHeight₁ l + 300 := by
  grw [legendreJ, absLogHeight₁_div_le, absLogHeight₁_mul_le, absLogHeight₁_pow, absLogHeight₁_pow,
    absLogHeight₁_add_le, absLogHeight₁_sub_le, absLogHeight₁_mul_le, absLogHeight₁_sub_le]
  simp only [absLogHeight₁_pow, absLogHeight₁_one, absLogHeight₁_ofNat, Nat.cast_ofNat]
  linarith [log_le_self (x := 256) (by norm_num), log_le_self (x := 2) (by norm_num)]

theorem SmallImagePoint.absLogHeight₁_le (S : SmallImagePoint p) (abc : AbcBound A) :
    absLogHeight₁ (jInvariant S.P) ≤ 13 * (3 * (log S.badModulus + logRootDiscr S.lambdaField) +
      A * √(finrank ℚ S.lambdaField)) + 300 := by
  obtain ⟨ne_zero, ne_one⟩ := mul_ne_zero_iff.1 S.lambda_mul_ne_zero
  grw [← S.map_legendreJ_lambda, absLogHeight₁_map, absLogHeight₁_legendreJ_le,
    abc S.lambdaField _ ne_zero (sub_ne_zero.1 ne_one), S.logRadical_le]

theorem tensor_map_pow_le_exp_two_pow : (10 : ℝ) ^ 100 ≤ exp (2 ^ 104) := by
  grw [← pow_div_factorial_le_exp _ (by positivity) 4]
  norm_num [Nat.factorial]

namespace SmallImagePoint

variable (S : SmallImagePoint p)

theorem smallIsogenyCount_mul_le {x : ℝ} (large : exp (2 ^ 104) ≤ x) (hp : x ^ 256 = p)
    (hK : finrank ℚ S.lambdaField ≤ x ^ 64) :
    (1 + S.smallIsogenyCount) * (1 + log p) ^ 2 ≤ x ^ 31 := by
  have hx : 10 ^ 100 ≤ x := tensor_map_pow_le_exp_two_pow.trans large
  have pos : 0 < x := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = 96 := ⟨_, rfl⟩
  have constant_le : (2 * e : ℝ) ^ 2 ^ e ≤ x := by
    grw [(lt_add_one _).le.trans (add_one_le_exp (2 * e)), ← exp_nat_mul, ← large]
    norm_num [he]
  have few (d : ℕ) (le : d ^ 2 ≤ p ^ 3) : d.divisors.card ≤ x ^ 5 := by
    have sq_le : (d : ℝ) ^ 2 ≤ ((x ^ 4) ^ e) ^ 2 := by
      grw [← Nat.cast_pow, le, Nat.cast_pow, ← hp, he, ← pow_mul, ← pow_mul, ← pow_mul]
    grw [Nat.card_divisors_le_mul_of_le_pow (by omega) (by positivity)
      (le_of_sq_le_sq sq_le (by positivity)), constant_le, ← pow_succ']
  have count_le : S.smallIsogenyCount ≤ (x ^ 5) ^ 4 * x ^ 8 :=
    S.smallIsogenyCount_le_mul few (by positivity) (hK.trans_eq (by ring))
  have log_le : 1 + log p ≤ 257 * x := by
    grw [← hp, log_pow, log_le_self pos.le, Nat.cast_ofNat]
    linarith
  calc _ ≤ (x ^ 28 + (x ^ 5) ^ 4 * x ^ 8) * (257 * x) ^ 2 := by
        grw [count_le, log_le, ← one_le_pow₀ (a := x) (n := 28) (by linarith)]
    _ = 2 * 257 ^ 2 * x ^ 30 := by ring
    _ ≤ x * x ^ 30 := by
        gcongr
        linarith
    _ = _ := by ring

structure IsScale (k : ℕ) : Prop where
  pow_le : k ^ 8 ≤ p
  finrank_le : (finrank ℚ S.lambdaField : ℝ) ≤ k ^ 2 / 10 ^ 50
  count_le : (1 + S.smallIsogenyCount) * (1 + log p) ^ 2 ≤ k / 10 ^ 50

namespace IsScale

variable {S} (hk : S.IsScale k)
include hk

theorem one_add_count_le : (1 + S.smallIsogenyCount : ℝ) ≤ k / 10 ^ 50 := by
  grw [← hk.count_le, ← log_natCast_nonneg p]
  simp

theorem log_sq_le : (1 + log p) ^ 2 ≤ k / 10 ^ 50 := by
  grw [← hk.count_le, ← S.smallIsogenyCount.cast_nonneg]
  simp

theorem tensor_map_pow_le : (10 ^ 50 : ℝ) ≤ k := by
  linarith [hk.one_add_count_le, S.smallIsogenyCount.cast_nonneg (α := ℝ)]

theorem mul_finrank_le : (1 + log p) * finrank ℚ S.lambdaField ≤ p / 10 ^ 50 := by
  have log_le : 1 + log p ≤ k := by nlinarith [hk.log_sq_le, log_natCast_nonneg p]
  calc _ ≤ (k * (k ^ 2 / 10 ^ 50) : ℝ) := by grw [log_le, hk.finrank_le]
    _ = k ^ 3 / 10 ^ 50 := by ring
    _ ≤ _ := by
        grw [pow_le_pow_right₀ (by linarith [hk.tensor_map_pow_le]) (by norm_num : 3 ≤ 8), ← hk.pow_le,
          Nat.cast_pow]

theorem le_referenceHeight_div : k ≤ S.referenceHeight / 100 := by
  have large := hk.tensor_map_pow_le
  have size_nonneg := S.referenceHeight_nonneg
  have n_ge : 100 ≤ k ^ 2 := (Nat.le_self_pow two_ne_zero k).trans' (by rify; linarith)
  refine le_of_mul_le_mul_right (a := (k : ℝ) ^ 3) ?_ (by positivity)
  calc (k * k ^ 3 : ℝ) = (k ^ 2) ^ 2 := by ring
    _ ≤ 10 ^ 43 * S.referenceHeight * (finrank ℚ S.lambdaField + k ^ 2 * S.smallIsogenyCount) := by
        simpa only [Nat.cast_pow] using
          S.sq_le_referenceHeight n_ge (by simpa [← pow_mul] using hk.pow_le)
    _ ≤ 10 ^ 43 * S.referenceHeight * (k ^ 2 * (k / 10 ^ 50)) := by
        grw [← hk.one_add_count_le, hk.finrank_le, div_le_self (by positivity) (by norm_num),
          mul_one_add]
    _ ≤ _ := by linarith [show 0 ≤ S.referenceHeight * k ^ 3 by positivity]

theorem mul_log_badModulus_le : (1 + log p) * log S.badModulus ≤ S.referenceHeight / 1000 := by
  have size_nonneg := S.referenceHeight_nonneg
  calc _ ≤ 12 * ((1 + S.smallIsogenyCount) * (1 + log p) ^ 2) +
          (1 + log p) * finrank ℚ S.lambdaField / p * (79 * S.referenceHeight) := by
        grw [S.log_badModulus_le]
        exact le_of_eq (by ring)
    _ ≤ 12 * (k / 10 ^ 50) + p / 10 ^ 50 / p * (79 * S.referenceHeight) := by
        grw [hk.count_le, hk.mul_finrank_le]
    _ = 12 * (k / 10 ^ 50) + 79 / 10 ^ 50 * S.referenceHeight := by field [NeZero.ne p]
    _ ≤ _ := by linarith [hk.le_referenceHeight_div]

theorem logRootDiscr_le_referenceHeight :
    logRootDiscr S.lambdaField ≤ S.referenceHeight / 100 := by
  have size_nonneg := S.referenceHeight_nonneg
  have log_nonneg := log_natCast_nonneg p
  have pos : (0 : ℝ) < k := by linarith [hk.tensor_map_pow_le]
  have degree_le : (finrank ℚ S.lambdaField : ℝ) ≤ p := by nlinarith [hk.mul_finrank_le]
  have wild_le : (1 + Nat.log 2 (finrank ℚ S.lambdaField) : ℝ) ≤ 2 * (1 + log p) := by
    grw [natLog_le_logb, logb, Nat.cast_ofNat, degree_le, ← log_two_gt_d9]
    · norm_num
      linarith
    · exact_mod_cast finrank_pos
  calc logRootDiscr S.lambdaField
      ≤ 10 ^ 40 * S.referenceHeight * (12 * (k ^ 2 / 10 ^ 50 / k ^ 2 + k / 10 ^ 50 * (12 / k))) +
          2 * (1 + log p) * log S.badModulus := by
        grw [S.logRootDiscr_le (mod_cast pos) hk.pow_le, wild_le, hk.finrank_le]
        gcongr
        linarith [hk.one_add_count_le]
    _ = 156 / 10 ^ 10 * S.referenceHeight + 2 * ((1 + log p) * log S.badModulus) := by field
    _ ≤ _ := by linarith [hk.mul_log_badModulus_le]

theorem lt_mul_of_abcBound (abc : AbcBound A) : k < A * √(finrank ℚ S.lambdaField) := by
  by_contra! error_le
  let b := log S.badModulus
  let δ := logRootDiscr S.lambdaField
  let H := S.referenceHeight
  have k_le : k ≤ H / 100 := hk.le_referenceHeight_div
  have bad_le : b ≤ H / 1000 :=
    (le_mul_of_one_le_left (by positivity) (by linarith [log_natCast_nonneg p])).trans
      hk.mul_log_badModulus_le
  have discr_le : δ ≤ H / 100 := hk.logRootDiscr_le_referenceHeight
  refine lt_irrefl H ?_
  calc S.referenceHeight ≤ 13 * (3 * (b + δ) + k) + k + k + b := by
        grw [referenceHeight, S.absLogHeight₁_le abc, error_le, hk.log_sq_le]
        linarith [hk.tensor_map_pow_le]
    _ < H := by linarith [hk.tensor_map_pow_le]

end IsScale

theorem exists_isScale (large : exp (2 ^ 104) ≤ A) {d : ℕ} (hp : A ^ 256 * d ^ 4 ≤ p)
    (degree_le : finrank ℚ S.lambdaField ≤ 16 * d) :
    ∃ k, S.IsScale k ∧ A * √(finrank ℚ S.lambdaField) ≤ k := by
  have hA : 10 ^ 100 ≤ A := tensor_map_pow_le_exp_two_pow.trans large
  have one_le : 1 ≤ d := by grind [finrank_pos (R := ℚ) (M := S.lambdaField)]
  set D := finrank ℚ S.lambdaField
  obtain ⟨x, hx, root⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ^ 256 = p :=
    ⟨_, by positivity, rpow_inv_natCast_pow p.cast_nonneg (by norm_num)⟩
  have root_le : A ^ 64 * d ≤ x ^ 64 :=
    le_of_pow_le_pow_left₀ four_ne_zero (pow_nonneg hx 64) (by
      rw [mul_pow, ← pow_mul, ← pow_mul, show 64 * 4 = 256 from rfl, root]; exact hp)
  have A_le : A ≤ x := le_of_pow_le_pow_left₀ (n := 64) (by norm_num) hx <| by
    grw [← root_le, ← one_le, Nat.cast_one, mul_one]
  have one_le_x : 1 ≤ x := by linarith
  let k := ⌊x ^ 32⌋₊
  have k_le : k ≤ x ^ 32 := Nat.floor_le (by positivity)
  have le_k : x ^ 32 ≤ 2 * k := by linarith [Nat.div_two_lt_floor (one_le_pow₀ (n := 32) one_le_x)]
  have small {i} (hi : i < 32) : x ^ i ≤ k / 10 ^ 50 := by
    have le : 10 ^ 100 * x ^ i ≤ x ^ 32 := by
      grw [hA, A_le, ← pow_succ', pow_le_pow_right₀ one_le_x hi]
    linarith [k.cast_nonneg (α := ℝ)]
  have sq_le : A ^ 2 * D ≤ k ^ 2 := by
    have le : 64 ≤ A ^ 62 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    calc A ^ 2 * D ≤ 64 * A ^ 2 * d / 4 := by
          grw [degree_le, Nat.cast_mul, Nat.cast_ofNat]
          linarith
      _ ≤ (x ^ 32) ^ 2 / 4 := by grw [le, ← pow_add, root_le, ← pow_mul]
      _ ≤ k ^ 2 := by
          grw [le_k]
          linarith
  have hD : (D : ℝ) ≤ k ^ 2 / 10 ^ 50 := by
    grw [← sq_le, ← hA]
    linarith [D.cast_nonneg (α := ℝ)]
  refine ⟨k, ⟨?pow, hD, ?count⟩, le_of_sq_le_sq (by simpa [mul_pow]) k.cast_nonneg⟩
  case pow =>
    rify
    grw [k_le, ← root, ← pow_mul]
  case count =>
    grw [S.smallIsogenyCount_mul_le (large.trans A_le) root, small (by norm_num)]
    grw [hD, k_le, ← pow_mul, div_le_self (by positivity) (by norm_num)]

end SmallImagePoint

theorem hasLargeImage_of_abcBound {F : Type} [Field F] [NumberField F]
    {W : WeierstrassCurve F} [W.IsElliptic] (hW : WithoutComplexMultiplication W) (abc : AbcBound A)
    (large : exp (2 ^ 104) ≤ A) (hp : A ^ 256 * finrank ℚ F ^ 4 ≤ p) : HasLargeImage W p := by
  by_contra small
  have hA : 10 ^ 100 ≤ A := tensor_map_pow_le_exp_two_pow.trans large
  have one_le : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have mul_le : (10 ^ 100 * finrank ℚ F : ℝ) ≤ p := by
    grw [← hp, hA, ← le_self_pow₀ one_le four_ne_zero, ← le_self_pow₀ (by linarith) (by norm_num)]
  obtain ⟨S, degree_le⟩ := exists_smallImagePoint (by rify; linarith) (by rify; linarith) hW small
  obtain ⟨k, scale, error_le⟩ := S.exists_isScale large hp degree_le
  exact (scale.lt_mul_of_abcBound abc).not_ge error_le

end SerreUniformityTheory
