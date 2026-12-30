import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.LogTermNorms

namespace AbsoluteGrothendieck.SenOperatorRankOne.A

theorem mul_levelRadius_pow_le_pow_succ (p : ℕ) (hp3 : 3 ≤ p) (n k : ℕ) :
    (k : ℝ) * AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n ^ k ≤ (p : ℝ) ^ (n + 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set Q : ℝ := ((p ^ (n + 1) : ℕ) : ℝ) with hQ
  have hQ0 : 0 < Q := by rw [hQ]; exact_mod_cast pow_pos (show 0 < p by omega) _
  have hQe : Q = (p : ℝ) ^ (n + 1) := by rw [hQ]; push_cast; ring
  set y : ℝ := (k : ℝ) / Q with hy
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hQ0.le
  have hr : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n ^ k = (p : ℝ) ^ (-y) := by
    unfold AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, hy]
    congr 1
    ring
  have hlog : 1 ≤ Real.log p := by
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have he : Real.exp 1 ≤ p := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h3
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have hpy : y ≤ (p : ℝ) ^ y := by
    rw [Real.rpow_def_of_pos hp0]
    have := Real.add_one_le_exp (Real.log p * y)
    nlinarith
  have hk : (k : ℝ) = y * Q := by rw [hy]; field_simp
  rw [hr, hk, ← hQe]
  have hpos : 0 < (p : ℝ) ^ (-y) := Real.rpow_pos_of_pos hp0 _
  calc y * Q * (p : ℝ) ^ (-y) = Q * (y * (p : ℝ) ^ (-y)) := by ring
    _ ≤ Q * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hQ0.le
        rw [Real.rpow_neg hp0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hp0 _)]
        exact hpy
    _ = Q := mul_one Q

end AbsoluteGrothendieck.SenOperatorRankOne.A
