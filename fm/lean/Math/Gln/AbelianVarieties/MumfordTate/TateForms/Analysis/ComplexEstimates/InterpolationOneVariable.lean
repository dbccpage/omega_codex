import Mathlib

open Complex Polynomial Finset

namespace MumfordTateTateForms

theorem prod_div_succ_eq_pow_div_factorial (x : ℝ) (a : ℕ) :
    ∏ k ∈ range a, x / ((k:ℝ) + 1) = x ^ a / (a.factorial : ℝ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [prod_range_succ, ih, pow_succ, Nat.factorial_succ]
    push_cast
    have h1 : (0:ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
    have h2 : (0:ℝ) < (a:ℝ) + 1 := by positivity
    rw [div_mul_div_comm, mul_comm ((a.factorial : ℝ))]

theorem prod_div_succ_le_exp (L a : ℕ) :
    ∏ k ∈ range a, (L:ℝ) / ((k:ℝ) + 1) ≤ Real.exp L := by
  rw [prod_div_succ_eq_pow_div_factorial]
  exact Real.pow_div_factorial_le_exp _ (by positivity) a

theorem prod_erase_div_abs_sub_le_exp (L i : ℕ) (hi : i < L) :
    ∏ j ∈ (range L).erase i, (L:ℝ) / |(i:ℝ) - j| ≤ Real.exp L * Real.exp L := by
  have hsplit : (range L).erase i = range i ∪ Ico (i+1) L := by
    ext j; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range i) (Ico (i+1) L) := by
    rw [disjoint_left]; intro j h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
  rw [hsplit, prod_union hdisj]
  have e1 : ∏ j ∈ range i, (L:ℝ) / |(i:ℝ) - j| = ∏ k ∈ range i, (L:ℝ) / ((k:ℝ) + 1) := by
    refine Eq.trans ?_ (prod_range_reflect (fun k => (L:ℝ) / ((k:ℝ) + 1)) i)
    apply prod_congr rfl
    intro j hj
    simp only [mem_range] at hj
    have hk : i - 1 - j + 1 + j = i := by omega
    show (L:ℝ) / |(i:ℝ) - j| = (L:ℝ) / (((i - 1 - j : ℕ) : ℝ) + 1)
    congr 1
    rw [abs_eq (by positivity)]
    left
    have hc : ((i - 1 - j : ℕ):ℝ) = (i:ℝ) - 1 - j := by
      rw [Nat.cast_sub (show j ≤ i - 1 by omega), Nat.cast_sub (show 1 ≤ i by omega)]
      push_cast; ring
    rw [hc]; ring
  have e2 : ∏ j ∈ Ico (i+1) L, (L:ℝ) / |(i:ℝ) - j| =
      ∏ k ∈ range (L - (i+1)), (L:ℝ) / ((k:ℝ) + 1) := by
    rw [prod_Ico_eq_prod_range]
    apply prod_congr rfl
    intro k _
    congr 1
    rw [abs_eq (by positivity)]
    right
    push_cast
    ring
  rw [e1, e2]
  exact mul_le_mul (prod_div_succ_le_exp L i) (prod_div_succ_le_exp L _)
    (prod_nonneg fun k _ => by positivity) (Real.exp_pos _).le

theorem exp_nat_le_three_pow (L : ℕ) : Real.exp L ≤ 3 ^ L := by
  rw [show (L:ℝ) = L * 1 by ring, Real.exp_nat_mul]
  have h := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h ⊢; linarith) L

theorem norm_lagrange_basis_le_eighteen_pow (L : ℕ) (hL : 1 ≤ L) (i : Fin L) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖eval z (Lagrange.basis univ (fun j : Fin L => ((j:ℕ):ℂ) / L) i)‖ ≤ 18 ^ L := by
  classical
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  set F : ℕ → ℝ := fun j => if j = (i:ℕ) then 1 else (L:ℝ) / |((i:ℕ):ℝ) - j| with hF
  have step : ∀ j ∈ univ.erase i,
      ‖eval z (Lagrange.basisDivisor (((i:ℕ):ℂ) / L) (((j:ℕ):ℂ) / L))‖ ≤ 2 * F j := by
    intro j hj
    have hji : (j:ℕ) ≠ (i:ℕ) := fun h => (mem_erase.1 hj).1 (Fin.ext h)
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, hF, if_neg hji]
    rw [norm_mul, norm_inv]
    have h1 : ‖((i:ℕ):ℂ) / L - ((j:ℕ):ℂ) / L‖ = |((i:ℕ):ℝ) - j| / L := by
      rw [← sub_div, norm_div]
      congr 1
      · rw [show ((i:ℕ):ℂ) - ((j:ℕ):ℂ) = ((((i:ℕ):ℝ) - (j:ℕ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
      · simp
    have h2 : ‖z - ((j:ℕ):ℂ) / L‖ ≤ 2 := by
      have : ‖((j:ℕ):ℂ) / L‖ ≤ 1 := by
        rw [norm_div]
        simp only [Complex.norm_natCast]
        rw [div_le_one hL0]
        exact_mod_cast j.isLt.le
      calc ‖z - ((j:ℕ):ℂ) / L‖ ≤ ‖z‖ + ‖((j:ℕ):ℂ) / L‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    rw [h1, inv_div]
    have hpos : 0 < |((i:ℕ):ℝ) - j| := by
      rw [abs_pos, sub_ne_zero]; exact_mod_cast hji.symm
    calc (L:ℝ) / |((i:ℕ):ℝ) - j| * ‖z - ((j:ℕ):ℂ) / L‖ ≤ (L:ℝ) / |((i:ℕ):ℝ) - j| * 2 := by
          gcongr
      _ = 2 * ((L:ℝ) / |((i:ℕ):ℝ) - j|) := by ring
  have hprod : ‖eval z (Lagrange.basis univ (fun j : Fin L => ((j:ℕ):ℂ) / L) i)‖ ≤
      ∏ j ∈ univ.erase i, (2 * F j) := by
    rw [Lagrange.basis, eval_prod, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) step
  have hFi : F (i:ℕ) = 1 := by simp [hF]
  have hFin : ∏ j ∈ univ.erase i, F (j:ℕ) = ∏ j ∈ (range L).erase (i:ℕ), (L:ℝ) / |((i:ℕ):ℝ) - j| := by
    rw [prod_erase (f := fun j : Fin L => F (j:ℕ)) univ hFi, Fin.prod_univ_eq_prod_range F L,
      ← prod_erase (range L) hFi]
    apply prod_congr rfl
    intro j hj
    simp [hF, (mem_erase.1 hj).1]
  have hcard : (univ.erase i).card = L - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [prod_mul_distrib, prod_const, hcard, hFin] at hprod
  refine hprod.trans ?_
  have hE := prod_erase_div_abs_sub_le_exp L i i.isLt
  have h3 := exp_nat_le_three_pow L
  have h2L : (2:ℝ) ^ (L - 1) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (Nat.sub_le L 1)
  have hEn : 0 ≤ Real.exp L * Real.exp L := by positivity
  calc (2:ℝ) ^ (L - 1) * ∏ j ∈ (range L).erase (i:ℕ), (L:ℝ) / |((i:ℕ):ℝ) - j|
      ≤ 2 ^ L * (Real.exp L * Real.exp L) :=
        mul_le_mul h2L hE (prod_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ 2 ^ L * (3 ^ L * 3 ^ L) := by
        gcongr
    _ = 18 ^ L := by rw [← mul_pow, ← mul_pow]; norm_num

theorem interpolation_bound_one_variable : ∃ A : ℝ, 1 ≤ A ∧ ∀ (g : ℂ → ℂ) (L : ℕ) (R M η : ℝ),
    1 ≤ L → 4 ≤ R → (∀ z, ‖z‖ ≤ R → DifferentiableAt ℂ g z ∧ ‖g z‖ ≤ M) →
    (∀ l : Fin L, ‖g (((l:ℕ):ℂ) / L)‖ ≤ η) →
    ∀ z, ‖z‖ ≤ 1 → ‖g z‖ ≤ A ^ L * (η + M / R ^ L) := by
  classical
  refine ⟨144, by norm_num, ?_⟩
  intro g L R M η hL hR hg hnode z hz
  have hR0 : (0:ℝ) < R := by linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg 0 (by simp; linarith)).2
  have hη : 0 ≤ η := (norm_nonneg _).trans (hnode ⟨0, by omega⟩)
  set Xb : ℝ := M / R ^ L with hXb
  have hXb0 : 0 ≤ Xb := by positivity
  have hXb' : Xb = M * R⁻¹ ^ L := by rw [hXb, div_eq_mul_inv, inv_pow]
  let R' : NNReal := ⟨R, hR0.le⟩
  have hRR : (R' : ℝ) = R := rfl
  have hd : DifferentiableOn ℂ g (Metric.closedBall 0 (R' : ℝ)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact (hg w hw).1.differentiableWithinAt
  have hp := hd.hasFPowerSeriesOnBall (show (0:NNReal) < R' from hR0)
  rw [hRR] at hp
  set p := cauchyPowerSeries g 0 R with hpdef
  have hcoef : ∀ n, ‖p.coeff n‖ ≤ M * R⁻¹ ^ n := by
    intro n
    rw [← p.norm_apply_eq_norm_coef]
    refine (norm_cauchyPowerSeries_le g 0 R n).trans ?_
    have hint : (∫ θ in (0:ℝ)..2 * Real.pi, ‖g (circleMap 0 R θ)‖) ≤ M * (2 * Real.pi) := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
      · intro θ _
        rw [norm_norm]
        refine (hg _ ?_).2
        rw [norm_circleMap_zero, abs_of_pos hR0]
      · rw [sub_zero, abs_of_pos (by positivity)]
    rw [abs_of_pos hR0]
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2 : (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) = M := by
      rw [mul_comm M, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    calc (2 * Real.pi)⁻¹ * (∫ θ in (0:ℝ)..2 * Real.pi, ‖g (circleMap 0 R θ)‖) * R⁻¹ ^ n
        ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) * R⁻¹ ^ n := by gcongr
      _ = M * R⁻¹ ^ n := by rw [h2]
  have hsum : ∀ y : ℂ, ‖y‖ ≤ 1 → HasSum (fun n => y ^ n • p.coeff n) (g y) := by
    intro y hy
    have hy' : y ∈ Metric.eball (0:ℂ) (R' : ENNReal) := by
      rw [Metric.mem_eball, edist_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, dist_zero_right, hRR]
      linarith
    have := hp.hasSum hy'
    simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff] at this
    exact this
  have htail : ∀ y : ℂ, ‖y‖ ≤ 1 → ‖g y - ∑ n ∈ range L, y ^ n • p.coeff n‖ ≤ 2 * Xb := by
    intro y hy
    have h1 := (hasSum_nat_add_iff' L).mpr (hsum y hy)
    have hr : R⁻¹ < 1 := by rw [inv_lt_one₀ hR0]; linarith
    have hr0 : 0 ≤ R⁻¹ := by positivity
    have h2 : HasSum (fun n : ℕ => M * R⁻¹ ^ L * R⁻¹ ^ n) (M * R⁻¹ ^ L * (1 - R⁻¹)⁻¹) :=
      (hasSum_geometric_of_lt_one hr0 hr).mul_left _
    refine (h1.norm_le_of_bounded h2 ?_).trans ?_
    · intro n
      rw [norm_smul, norm_pow]
      calc ‖y‖ ^ (n + L) * ‖p.coeff (n + L)‖ ≤ 1 * (M * R⁻¹ ^ (n + L)) :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) hy) (hcoef _) (norm_nonneg _) zero_le_one
        _ = M * R⁻¹ ^ L * R⁻¹ ^ n := by ring
    · rw [hXb']
      have h4 : R⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hR
      have h5 : (1 - R⁻¹)⁻¹ ≤ 2 := by
        calc (1 - R⁻¹)⁻¹ ≤ (1/2)⁻¹ := inv_anti₀ (by norm_num) (by norm_num at h4 ⊢; linarith)
          _ = 2 := by norm_num
      have hm : 0 ≤ M * R⁻¹ ^ L := by positivity
      calc M * R⁻¹ ^ L * (1 - R⁻¹)⁻¹ ≤ M * R⁻¹ ^ L * 2 := mul_le_mul_of_nonneg_left h5 hm
        _ = 2 * (M * R⁻¹ ^ L) := by ring
  set Q : ℂ[X] := ∑ i : Fin L, C (p.coeff i) * X ^ (i:ℕ) with hQdef
  have hQeval : ∀ y, Q.eval y = ∑ n ∈ range L, y ^ n • p.coeff n := by
    intro y
    simp only [hQdef, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul]
    exact (Fin.sum_univ_eq_sum_range (fun n => p.coeff n * y ^ n) L).trans
      (sum_congr rfl fun n _ => mul_comm _ _)
  set v : Fin L → ℂ := fun j => ((j:ℕ):ℂ) / L with hv
  have hLc : (L:ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hinj : Set.InjOn v (univ : Finset (Fin L)) := by
    intro a _ b _ hab
    simp only [hv] at hab
    rw [div_left_inj' hLc] at hab
    exact Fin.ext (by exact_mod_cast hab)
  have hQ := Lagrange.eq_interpolate (f := Q) hinj
    (by rw [card_univ, Fintype.card_fin]; exact degree_sum_fin_lt (fun i : Fin L => p.coeff i))
  have hQz : Q.eval z = ∑ i : Fin L, Q.eval (v i) * eval z (Lagrange.basis univ v i) := by
    conv_lhs => rw [hQ]
    simp only [Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C]
  have hvn : ∀ i : Fin L, ‖v i‖ ≤ 1 := by
    intro i
    simp only [hv, norm_div, Complex.norm_natCast]
    rw [div_le_one (by exact_mod_cast (show 0 < L by omega))]
    exact_mod_cast i.isLt.le
  have hnodeQ : ∀ i : Fin L, ‖Q.eval (v i)‖ ≤ η + 2 * Xb := by
    intro i
    have h1 := htail (v i) (hvn i)
    rw [← hQeval] at h1
    calc ‖Q.eval (v i)‖ = ‖g (v i) - (g (v i) - Q.eval (v i))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖g (v i)‖ + ‖g (v i) - Q.eval (v i)‖ := norm_sub_le _ _
      _ ≤ η + 2 * Xb := add_le_add (hnode i) h1
  have hQb : ‖Q.eval z‖ ≤ L * (18 ^ L * (η + 2 * Xb)) := by
    rw [hQz]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin L, ‖Q.eval (v i) * eval z (Lagrange.basis univ v i)‖
        ≤ ∑ _i : Fin L, (18 ^ L * (η + 2 * Xb)) := by
          refine sum_le_sum fun i _ => ?_
          rw [norm_mul, mul_comm]
          exact mul_le_mul (norm_lagrange_basis_le_eighteen_pow L hL i z hz) (hnodeQ i) (norm_nonneg _)
            (by positivity)
      _ = L * (18 ^ L * (η + 2 * Xb)) := by simp
  have hgz : ‖g z‖ ≤ ‖Q.eval z‖ + 2 * Xb := by
    have h1 := htail z hz
    rw [← hQeval] at h1
    calc ‖g z‖ = ‖Q.eval z + (g z - Q.eval z)‖ := by congr 1; ring
      _ ≤ ‖Q.eval z‖ + ‖g z - Q.eval z‖ := norm_add_le _ _
      _ ≤ ‖Q.eval z‖ + 2 * Xb := add_le_add le_rfl h1
  have hS : 0 ≤ η + Xb := by linarith
  have h18 : (1:ℝ) ≤ 18 ^ L := one_le_pow₀ (by norm_num)
  have h2p : (1:ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have h4 : (4:ℝ) ≤ 4 ^ L := by
    calc (4:ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ L := pow_le_pow_right₀ (by norm_num) hL
  have h144 : (144:ℝ) ^ L = 4 ^ L * 2 ^ L * 18 ^ L := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have hL2 : (L:ℝ) ≤ 2 ^ L := by exact_mod_cast L.lt_two_pow_self.le
  have hA : (L:ℝ) * 18 ^ L ≤ 2 ^ L * 18 ^ L := mul_le_mul_of_nonneg_right hL2 (by positivity)
  have hT : (1:ℝ) ≤ 2 ^ L * 18 ^ L := by nlinarith
  have hB : (L:ℝ) * 18 ^ L * (η + 2 * Xb) ≤ 2 ^ L * 18 ^ L * (2 * (η + Xb)) :=
    mul_le_mul hA (by linarith) (by positivity) (by positivity)
  have hC : 2 * Xb ≤ 2 ^ L * 18 ^ L * (2 * (η + Xb)) := by nlinarith
  have hD : 4 * (2 ^ L * 18 ^ L * (η + Xb)) ≤ 4 ^ L * (2 ^ L * 18 ^ L * (η + Xb)) :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  rw [h144]
  calc ‖g z‖ ≤ L * (18 ^ L * (η + 2 * Xb)) + 2 * Xb := by linarith
    _ ≤ 4 * (2 ^ L * 18 ^ L * (η + Xb)) := by nlinarith
    _ ≤ 4 ^ L * (2 ^ L * 18 ^ L * (η + Xb)) := hD
    _ = 4 ^ L * 2 ^ L * 18 ^ L * (η + Xb) := by ring

end MumfordTateTateForms
