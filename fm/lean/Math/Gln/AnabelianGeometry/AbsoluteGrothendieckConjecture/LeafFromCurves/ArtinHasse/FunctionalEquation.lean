import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasse.DworkCriterion

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open PowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]

theorem coeff_p_pow_pTypicalLog (c : ℕ → K) (k : ℕ) :
    coeff (p ^ k) (lg p c) = c k / (p : K) ^ k := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [lg, coeff_mk, Nat.log_pow hp1, if_pos rfl]

theorem coeff_pTypicalLog_eq_zero_of_ne_p_pow (c : ℕ → K) {m : ℕ} (hm : ∀ k : ℕ, m ≠ p ^ k) :
    coeff m (lg p c) = 0 := by
  rw [lg, coeff_mk, if_neg (hm _)]

theorem constantCoeff_pTypicalLog (c : ℕ → K) : constantCoeff (lg p c) = 0 := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact coeff_pTypicalLog_eq_zero_of_ne_p_pow c fun k h => (pow_pos hp0 k).ne' h.symm

theorem C_p_mul_artinHasseLog_eq_add_subst_X_pow [CharZero K] :
    C (p : K) * lg p (fun _ : ℕ => (1 : K)) =
      C (p : K) * X + (lg p fun _ : ℕ => (1 : K)).subst (X ^ p : PowerSeries K) := by
  have hpp : p.Prime := Fact.out
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  ext m
  rw [coeff_C_mul, map_add, coeff_C_mul, coeff_X, coeff_subst_X_pow hpp.ne_zero]
  by_cases hm : ∃ k, m = p ^ k
  · obtain ⟨k, rfl⟩ := hm
    rw [coeff_p_pow_pTypicalLog]
    rcases k with _ | k
    · simp [Nat.Prime.not_dvd_one hpp]
    · have h1 : p ^ (k + 1) ≠ 1 := (Nat.one_lt_pow (by omega) hpp.one_lt).ne'
      have hq : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hpp.pos]
      rw [if_neg h1, if_pos (dvd_pow_self p (by omega)), hq, coeff_p_pow_pTypicalLog]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      field_simp
      ring
  · push Not at hm
    rw [coeff_pTypicalLog_eq_zero_of_ne_p_pow _ hm, mul_zero, if_neg (by simpa using hm 0), mul_zero, zero_add]
    split_ifs with hd
    · obtain ⟨q, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ hpp.pos, coeff_pTypicalLog_eq_zero_of_ne_p_pow, map_zero]
      intro j hj
      exact hm (j + 1) (by rw [hj, pow_succ, mul_comm])
    · rfl

theorem artinHasse_pow_eq_subst_mul_exp [CharZero K] :
    ex1 (lg p fun _ : ℕ => (1 : K)) ^ p =
      (ex1 (lg p fun _ : ℕ => (1 : K))).subst (X ^ p : PowerSeries K) * rescale (p : K) (exp K) := by
  have hpp : p.Prime := Fact.out
  have hL0 := constantCoeff_pTypicalLog (p := p) (fun _ : ℕ => (1 : K))
  have hs : HasSubst (X ^ p : PowerSeries K) := HasSubst.X_pow hpp.ne_zero
  rw [← ex1_nsmul hL0 p, nsmul_eq_mul, ← map_natCast (C (R := K)) p, C_p_mul_artinHasseLog_eq_add_subst_X_pow,
    ex1_add (by simp) (by rw [constantCoeff_subst_X_pow hpp.ne_zero]; simpa using hL0),
    formalExp_C_mul_X_eq_rescale_exp, ex1_subst hs hL0, mul_comm]

theorem exp_p [IsUltrametricDist K] [CharZero K] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) (m : ℕ) :
    ‖coeff m (rescale (p : K) (exp K) - 1)‖ ≤ (p : ℝ)⁻¹ := by
  rw [map_sub, coeff_rescale, coeff_exp, coeff_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [if_neg hm.ne', sub_zero, map_div₀, map_one, map_natCast, norm_mul, norm_div, norm_one,
    norm_pow, hp, norm_natCast_eq_inv_pow_padicValNat₃ hp (Nat.factorial_ne_zero m)]
  have hv := padicValNat_factorial_lt_of_ne_zero p hm.ne'
  set v := padicValNat p m.factorial
  have hb0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hb1 : (p : ℝ)⁻¹ ≤ 1 := inv_prime_cast_lt_one.le
  have e : (p : ℝ)⁻¹ ^ m = (p : ℝ)⁻¹ ^ v * (p : ℝ)⁻¹ ^ (m - v) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (p : ℝ)⁻¹ ^ v * (p : ℝ)⁻¹ ^ (m - v) * (1 / (p : ℝ)⁻¹ ^ v) = (p : ℝ)⁻¹ ^ (m - v) := by
    rw [mul_comm, ← mul_assoc, one_div_mul_cancel (pow_pos hb0 v).ne', one_mul]
  rw [e, e2]
  calc (p : ℝ)⁻¹ ^ (m - v) ≤ (p : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one hb0.le hb1 (by omega)
    _ = (p : ℝ)⁻¹ := pow_one _

end

end AbsoluteGrothendieck.TiltCurvesLeaf
