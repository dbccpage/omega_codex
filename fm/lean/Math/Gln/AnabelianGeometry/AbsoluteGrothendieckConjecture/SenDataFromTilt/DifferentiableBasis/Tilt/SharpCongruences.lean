import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem cast_prime_pos_real : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem p_one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem pow_p_close {a b : ℂ_[p]} (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ ≤ (p : ℝ)⁻¹) :
    ‖a ^ p - b ^ p‖ ≤ (p : ℝ)⁻¹ * ‖a - b‖ := by
  have hp := (Fact.out : p.Prime)
  have hp0 := cast_prime_pos_real p
  have hp1 := p_one_lt p
  set t := a - b with ht
  have ha : a = t + b := by rw [ht]; ring
  have ht1 : ‖t‖ ≤ 1 := h.trans (inv_le_one_of_one_le₀ hp1.le)
  rw [ha, add_pow, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one, add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro k hk
  rw [Finset.mem_range] at hk
  have htk : ‖t ^ (k + 1)‖ ≤ ‖t‖ := by
    rw [norm_pow, pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht1)
  have hbk : ‖b ^ (p - (k + 1))‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
  rcases Nat.lt_or_ge (k + 1) p with hlt | hge
  · have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) hlt
    obtain ⟨c, hc⟩ := hdvd
    have hch : ‖((p.choose (k + 1) : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
      rw [hc, Nat.cast_mul, norm_mul, padicComplex_norm_prime₄]
      exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ c)
    calc ‖t ^ (k + 1) * b ^ (p - (k + 1)) * ((p.choose (k + 1) : ℕ) : ℂ_[p])‖
        = ‖t ^ (k + 1)‖ * ‖b ^ (p - (k + 1))‖ * ‖((p.choose (k + 1) : ℕ) : ℂ_[p])‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖t‖ * 1 * (p : ℝ)⁻¹ := by gcongr
      _ = (p : ℝ)⁻¹ * ‖t‖ := by ring
  · have hk' : k + 1 = p := by omega
    rw [hk', Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, norm_pow]
    have hp2 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have e : ‖t‖ ^ p = ‖t‖ ^ (p - 1) * ‖t‖ := by
      rw [← pow_succ]; congr 1; omega
    rw [e]
    have : ‖t‖ ^ (p - 1) ≤ (p : ℝ)⁻¹ := by
      calc ‖t‖ ^ (p - 1) ≤ ‖t‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) ht1 hp2
        _ = ‖t‖ := pow_one _
        _ ≤ _ := h
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

theorem norm_pow_prime_pow_sub_le_inv_pow_mul {a b : ℂ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : ‖a - b‖ ≤ (p : ℝ)⁻¹) (j : ℕ) :
    ‖a ^ (p ^ j) - b ^ (p ^ j)‖ ≤ ((p : ℝ)⁻¹) ^ j * ‖a - b‖ := by
  have hp1 := p_one_lt p
  have hpi : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  induction j with
  | zero => simp
  | succ j ih =>
    have hbj : ‖b ^ (p ^ j)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
    have hj : ‖a ^ (p ^ j) - b ^ (p ^ j)‖ ≤ (p : ℝ)⁻¹ := by
      refine ih.trans ?_
      calc ((p : ℝ)⁻¹) ^ j * ‖a - b‖ ≤ 1 * (p : ℝ)⁻¹ := by
            gcongr
            exact pow_le_one₀ (by positivity) hpi
        _ = _ := one_mul _
    have e1 : a ^ (p ^ (j + 1)) = (a ^ (p ^ j)) ^ p := by rw [pow_succ, pow_mul]
    have e2 : b ^ (p ^ (j + 1)) = (b ^ (p ^ j)) ^ p := by rw [pow_succ, pow_mul]
    rw [e1, e2]
    calc ‖(a ^ (p ^ j)) ^ p - (b ^ (p ^ j)) ^ p‖ ≤ (p : ℝ)⁻¹ * ‖a ^ (p ^ j) - b ^ (p ^ j)‖ :=
          pow_p_close p hbj hj
      _ ≤ (p : ℝ)⁻¹ * (((p : ℝ)⁻¹) ^ j * ‖a - b‖) := by gcongr
      _ = ((p : ℝ)⁻¹) ^ (j + 1) * ‖a - b‖ := by ring

section Tilt

variable {p}
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

omit [IsUltrametricDist Cb] [CompleteSpace Cb] [MulSemiringAction (baseGaloisGroup p) Cb] in
theorem iterateFrobeniusEquiv_symm_pow_prime_pow (N : ℕ) (x : Cb) :
    ((iterateFrobeniusEquiv Cb p N).symm x) ^ (p ^ N) = x := by
  have := (iterateFrobeniusEquiv Cb p N).apply_symm_apply x
  rwa [iterateFrobeniusEquiv_def] at this

omit [IsUltrametricDist Cb] [CompleteSpace Cb] [MulSemiringAction (baseGaloisGroup p) Cb] in
theorem norm_iterateFrobeniusEquiv_symm (N : ℕ) (x : Cb) :
    ‖(iterateFrobeniusEquiv Cb p N).symm x‖ = ‖x‖ ^ (((p : ℝ) ^ N)⁻¹) := by
  have hp0 := cast_prime_pos_real p
  conv_rhs => rw [← iterateFrobeniusEquiv_symm_pow_prime_pow N x]
  rw [norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  have : ((p ^ N : ℕ) : ℝ) * ((p : ℝ) ^ N)⁻¹ = 1 := by
    push_cast; exact mul_inv_cancel₀ (by positivity)
  rw [this, Real.rpow_one]

theorem norm_sharpRoot_eq_rpow (TD : CyclotomicTiltData p Cb) : normSharpRootEq p TD := by
  intro N x
  rw [sharpRoot, TD.sharp_norm, norm_iterateFrobeniusEquiv_symm]

theorem sharp_close1 (TD : CyclotomicTiltData p Cb) {x y : Cb} (hy : ‖y‖ ≤ 1)
    (h : ‖x - y‖ ≤ (p : ℝ)⁻¹) : ‖TD.sharp x - TD.sharp y‖ ≤ (p : ℝ)⁻¹ := by
  have hp1 := p_one_lt p
  have hpi : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  set t := x - y
  have hx : x = y + t := by simp [t]
  have ht1 : ‖t‖ ≤ 1 := h.trans hpi
  have key := TD.sharp_add y t hy ht1
  rw [← hx] at key
  have e : TD.sharp x - TD.sharp y = (TD.sharp x - TD.sharp y - TD.sharp t) + TD.sharp t := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le key ?_)
  rw [TD.sharp_norm]; exact h

theorem norm_sharp_sub_le_of_close (TD : CyclotomicTiltData p Cb) : SharpCongruenceModPowP p TD := by
  intro j x y hx hy hxy
  have hp0 := cast_prime_pos_real p
  have hp1 := p_one_lt p
  set xj := (iterateFrobeniusEquiv Cb p j).symm x
  set yj := (iterateFrobeniusEquiv Cb p j).symm y
  have hxj : ‖xj‖ ≤ 1 := by
    rw [norm_iterateFrobeniusEquiv_symm]; exact Real.rpow_le_one (norm_nonneg _) hx (by positivity)
  have hyj : ‖yj‖ ≤ 1 := by
    rw [norm_iterateFrobeniusEquiv_symm]; exact Real.rpow_le_one (norm_nonneg _) hy (by positivity)
  have hd : ‖xj - yj‖ ≤ (p : ℝ)⁻¹ := by
    have : xj - yj = (iterateFrobeniusEquiv Cb p j).symm (x - y) := by simp [xj, yj, map_sub]
    rw [this, norm_iterateFrobeniusEquiv_symm]
    calc ‖x - y‖ ^ (((p : ℝ) ^ j)⁻¹) ≤ ((p : ℝ) ^ (-((p : ℝ) ^ j))) ^ (((p : ℝ) ^ j)⁻¹) :=
          Real.rpow_le_rpow (norm_nonneg _) hxy (by positivity)
      _ = (p : ℝ)⁻¹ := by
          rw [← Real.rpow_mul hp0.le, neg_mul, mul_inv_cancel₀ (by positivity), Real.rpow_neg_one]
  have h1 := sharp_close1 TD hyj hd
  have hsx : TD.sharp x = (TD.sharp xj) ^ (p ^ j) := by
    rw [← map_pow, iterateFrobeniusEquiv_symm_pow_prime_pow]
  have hsy : TD.sharp y = (TD.sharp yj) ^ (p ^ j) := by
    rw [← map_pow, iterateFrobeniusEquiv_symm_pow_prime_pow]
  rw [hsx, hsy]
  have hsxj : ‖TD.sharp xj‖ ≤ 1 := by rw [TD.sharp_norm]; exact hxj
  have hsyj : ‖TD.sharp yj‖ ≤ 1 := by rw [TD.sharp_norm]; exact hyj
  refine (norm_pow_prime_pow_sub_le_inv_pow_mul p hsxj hsyj h1 j).trans ?_
  calc ((p : ℝ)⁻¹) ^ j * ‖TD.sharp xj - TD.sharp yj‖ ≤ ((p : ℝ)⁻¹) ^ j * (p : ℝ)⁻¹ := by gcongr
    _ = (p : ℝ) ^ (-((j : ℝ) + 1)) := by
      rw [← pow_succ, inv_pow, Real.rpow_neg hp0.le, ← Real.rpow_natCast]; push_cast; rfl

end Tilt

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
