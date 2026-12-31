import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.StoneVonNeumann

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tropical
open Matrix Family Reduction.Fock Filter Topology Real

variable {K : Type} [NormedField K] (ι : ℂ →+* K) {g k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem theta_neg (x : Fin (g + g) → ℝ) : theta Ω (-x) = theta Ω x := by
  rw [theta, ← (Equiv.neg _).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [dotProduct, mulVec, Finset.mul_sum]
  congr 4 <;> ext i
  · exact Finset.sum_congr rfl fun j _ => by simp; ring
  · simp
    ring

theorem thetaAbs_neg (x : Fin (g + g) → ℚ) : thetaAbs ι Ω (-x) = thetaAbs ι Ω x := by
  rw [thetaAbs, map_neg, theta_neg, thetaAbs]

theorem exists_theta_ne_zero (hΩ : IsPeriodMatrix Ω) (x : Fin (g + g) → ℝ) (y : Fin (g + g) → ℚ) :
    ∃ (k : ℕ) (n : Fin (g + g) → ℤ), theta Ω (x + toReal (((3 : ℚ) ^ (k + 1))⁻¹ • (y + Int.cast ∘ n))) ≠ 0 := by
  obtain ⟨z, hz⟩ := Reduction.exists_theta_ne_zero hΩ
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1
    ((Reduction.continuous_theta hΩ).continuousAt.eventually_ne hz)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ε⁻¹ (show (1 : ℝ) < 3 by norm_num)
  replace hk : 1 < ε * 3 ^ (k + 1) := by
    rw [inv_lt_iff_one_lt_mul₀' hε] at hk
    rw [pow_succ]
    linarith
  refine ⟨k, fun i => round (3 ^ (k + 1) * (z i - x i) - y i), H ((dist_pi_lt_iff hε).2 fun i => ?_)⟩
  have pos : (0 : ℝ) < 3 ^ (k + 1) := by positivity
  refine lt_of_mul_lt_mul_right (lt_of_eq_of_lt ?_
    ((abs_sub_round (3 ^ (k + 1) * (z i - x i) - y i)).trans_lt (by linarith))) pos.le
  conv_lhs => rw [dist_comm, Real.dist_eq, ← abs_of_pos pos, ← abs_mul, abs_of_pos pos]
  rw [Pi.add_apply, toReal_apply]
  congr 1
  simp
  field_simp
  ring

variable (Ω) in
def tropicalTheta (y : Fin (g + g) → ℚ) : ℝ := 9 * (log (thetaSup ι Ω) - log (divisionMax 3 (thetaAbs ι Ω) y))

variable [IsUltrametricDist K] (h₃ : ‖(3 : K)‖ = 1) (hΩ : IsPeriodMatrix Ω)
include h₃ hΩ

theorem exists_divisionMax_nine : ∃ C ≥ 0, ∀ x y,
    divisionMax 9 (weylAbs ι Ω x) y ^ 9 = C * divisionMax 3 (weylAbs ι Ω ((3 : ℝ) • x)) y := by
  obtain ⟨C, hC, H⟩ := ((isThetaAbs_weylAbs ι hΩ).pow 9).exists_divisionMax_eq_mul_stoneVonNeumann (m := 3) hΩ h₃
  refine ⟨C, hC, fun x y => ?_⟩
  rw [← (isPeriodic_weylAbs ι Ω x).divisionMax_pow 9 (weylAbs_nonneg ι x)]
  simpa using H x y

theorem exists_divisionMax_divisionMax : ∃ C ≥ 0, ∀ y,
    divisionMax 3 (divisionMax 3 (thetaAbs ι Ω)) y ^ 9 = C * divisionMax 3 (thetaAbs ι Ω) y :=
  (exists_divisionMax_nine ι h₃ hΩ).imp fun C H => ⟨H.1, fun y => by
    simpa [← (isPeriodic_thetaAbs ι Ω).divisionMax_mul, weylAbs_zero] using H.2 0 y⟩

theorem divisionMax_three_pos (y : Fin (g + g) → ℚ) : 0 < divisionMax 3 (thetaAbs ι Ω) y := by
  obtain ⟨C, hC, H⟩ := exists_divisionMax_divisionMax ι h₃ hΩ
  have spread (k : ℕ) (z) (hz : 0 < thetaAbs ι Ω z) : 0 < divisionMax 3 (thetaAbs ι Ω) ((3 : ℚ) ^ (k + 1) • z) := by
    induction k with
    | zero => simpa using hz.trans_le ((isPeriodic_thetaAbs ι Ω).le_divisionMax 3 z)
    | succ k ih =>
      rw [pow_succ', mul_smul]
      exact pos_of_mul_pos_right (H _ ▸ pow_pos (ih.trans_le ((isPeriodic_divisionMax 3 _).le_divisionMax 3 _)) 9) hC
  obtain ⟨k, n, hn⟩ := exists_theta_ne_zero hΩ 0 y
  rw [zero_add] at hn
  have := spread k _ (norm_pos_iff.2 ((map_ne_zero ι).2 hn))
  rwa [smul_inv_smul₀ (by positivity), isPeriodic_divisionMax] at this

theorem exists_isTriadic : ∃ c > 0, ∃ ν, IsTriadic ν ∧ ∀ y, divisionMax 3 (thetaAbs ι Ω) y = c * exp (-ν y / 9) := by
  obtain ⟨C, -, H⟩ := exists_divisionMax_divisionMax ι h₃ hΩ
  have pos := divisionMax_three_pos ι h₃ hΩ
  have per := isPeriodic_divisionMax 3 (thetaAbs ι Ω)
  generalize divisionMax 3 (thetaAbs ι Ω) = M at *
  have hC : 0 < C := pos_of_mul_pos_left (H 0 ▸ pow_pos ((pos _).trans_le (per.apply_division_le_divisionMax 3 0 0)) 9) (pos 0).le
  replace H (y) : 9 * log (divisionMax 3 M y) = log C + log (M y) := by
    simpa [log_mul hC.ne' (pos y).ne'] using congrArg log (H y)
  refine ⟨exp (log C / 8), exp_pos _, fun y => 9 * (log C / 8 - log (M y)),
    ⟨fun x n => by simp only [per x n], fun x => ?_, fun x => (per.exists_eq_divisionMax 3 x).imp fun n hn => ?_⟩,
    fun y => ?_⟩
  · have := log_le_log (pos x) (per.le_divisionMax 3 x)
    rw [Nat.cast_ofNat] at this
    linarith [H ((3 : ℚ) • x)]
  · rw [Nat.cast_ofNat] at hn
    rw [hn]
    linarith [H x]
  · rw [← exp_add]
    exact (exp_log (pos y)).symm.trans (congrArg exp (by ring))

theorem tropicalTheta_spec : 0 < thetaSup ι Ω ∧ IsLUB (Set.range (thetaAbs ι Ω)) (thetaSup ι Ω) ∧
    IsTriadic (tropicalTheta ι Ω) ∧
      ∀ y, divisionMax 3 (thetaAbs ι Ω) y = thetaSup ι Ω * exp (-tropicalTheta ι Ω y / 9) := by
  obtain ⟨c, hc, ν, hν, H⟩ := exists_isTriadic ι h₃ hΩ
  have lub : IsLUB (Set.range (thetaAbs ι Ω)) c := by
    refine ⟨Set.forall_mem_range.2 fun z => ((isPeriodic_thetaAbs ι Ω).le_divisionMax 3 z).trans ?_,
      fun B hB => not_lt.1 fun lt => ?_⟩
    · grw [H, ← hν.nonneg]
      simp
    · obtain ⟨-, y, -, -, -, hy⟩ := hν.exists_lt (sub_pos.2 lt) (c / 9) 0
      have : divisionMax 3 (thetaAbs ι Ω) y ≤ B := ciSup_le fun _ => hB ⟨_, rfl⟩
      grw [H, ← add_one_le_exp] at this
      linarith
  obtain rfl : thetaSup ι Ω = c := lub.ciSup_eq
  obtain rfl : tropicalTheta ι Ω = ν := funext fun y => by
    rw [tropicalTheta, H, log_mul hc.ne' (exp_ne_zero _), log_exp]
    ring
  exact ⟨hc, lub, hν, H⟩

theorem thetaSup_pos : 0 < thetaSup ι Ω := (tropicalTheta_spec ι h₃ hΩ).1

theorem isLUB_thetaSup : IsLUB (Set.range (thetaAbs ι Ω)) (thetaSup ι Ω) := (tropicalTheta_spec ι h₃ hΩ).2.1

theorem thetaAbs_le_thetaSup (x : Fin (g + g) → ℚ) : thetaAbs ι Ω x ≤ thetaSup ι Ω :=
  (isLUB_thetaSup ι h₃ hΩ).1 ⟨x, rfl⟩

theorem isTriadic_tropicalTheta : IsTriadic (tropicalTheta ι Ω) := (tropicalTheta_spec ι h₃ hΩ).2.2.1

theorem divisionMax_three (y : Fin (g + g) → ℚ) :
    divisionMax 3 (thetaAbs ι Ω) y = thetaSup ι Ω * exp (-tropicalTheta ι Ω y / 9) :=
  (tropicalTheta_spec ι h₃ hΩ).2.2.2 y

theorem divisionMax_three_pow (hk : k ≠ 0) (y : Fin (g + g) → ℚ) :
    divisionMax (3 ^ k) (thetaAbs ι Ω) y = thetaSup ι Ω * exp (-tropicalTheta ι Ω y / 9 ^ k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  have hν := isTriadic_tropicalTheta ι h₃ hΩ
  have hc := thetaSup_pos ι h₃ hΩ
  rw [pow_succ', (isPeriodic_thetaAbs ι Ω).divisionMax_mul, pow_succ, ← div_div, neg_div]
  refine le_antisymm (ciSup_le fun n => ?_) ?_
  · have := hν.pow_smul_le k (((3 : ℚ) ^ k)⁻¹ • (y + Int.cast ∘ n))
    rw [smul_inv_smul₀ (by positivity), hν.periodic, ← div_le_iff₀' (by positivity)] at this
    grw [divisionMax_three ι h₃ hΩ, this, Nat.cast_pow, Nat.cast_ofNat]
  · obtain ⟨n, hn⟩ := hν.exists_eq_nine_pow_mul_division k y
    refine le_of_eq_of_le ?_ ((isPeriodic_divisionMax 3 _).apply_division_le_divisionMax _ y n)
    rw [divisionMax_three ι h₃ hΩ, hn]
    simp

theorem thetaAbs_le_exp (hk : k ≠ 0) (z : Fin (g + g) → ℚ) :
    thetaAbs ι Ω z ≤ thetaSup ι Ω * exp (-tropicalTheta ι Ω ((3 : ℚ) ^ k • z) / 9 ^ k) := by
  simpa [divisionMax_three_pow ι h₃ hΩ hk] using (isPeriodic_thetaAbs ι Ω).le_divisionMax (3 ^ k) z

variable {ι} in
theorem IsThetaAbs.exists_mul_exp_le {b φ} (h : IsThetaAbs ι Ω ((3 ^ k) ^ 2) b φ) (hk : k ≠ 0)
    (z y : Fin (g + g) → ℚ) : ∃ n : Fin (g + g) → ℤ,
      φ 0 z * exp (-tropicalTheta ι Ω (y + b) / 9 ^ k) ≤ φ 0 (((3 : ℚ) ^ (k * 2))⁻¹ • (y + Int.cast ∘ n)) := by
  obtain ⟨C, hC, H⟩ := h.exists_divisionMax_eq_mul_stoneVonNeumann hΩ (by simp [h₃])
  replace H := H 0
  rw [smul_zero, weylAbs_zero] at H
  have le : φ 0 z ≤ C * thetaSup ι Ω := ((h.isPeriodic 0).le_divisionMax _ z).trans <| (H _).trans_le <|
    mul_le_mul_of_nonneg_left (ciSup_le fun _ => thetaAbs_le_thetaSup ι h₃ hΩ _) hC
  obtain ⟨n, hn⟩ := (h.isPeriodic 0).exists_eq_divisionMax ((3 ^ k) ^ 2) y
  refine ⟨n, ?_⟩
  grw [le, mul_assoc, ← divisionMax_three_pow ι h₃ hΩ hk, ← H, ← hn]
  simp [pow_mul]

end MainClauses.AnabelianReciprocity.ProP.Two.Tropical
