import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules

namespace AbsoluteGrothendieck.SenOperatorRankOne.A

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def coeffNormBoundIdeal (k : ℕ) : Ideal (padicIntSeries p) where
  carrier := {f | ∀ I : Fin 1 →₀ ℕ, ‖coeff I f‖ ≤ (p : ℝ) ^ (-((k - I 0 : ℕ) : ℤ))}
  zero_mem' := by intro I; simp
  add_mem' := by
    intro a b ha hb I
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha I) (hb I))
  smul_mem' := by
    intro c f hf I
    rw [smul_eq_mul, coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
    rw [norm_mul]
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hb : x.2 0 ≤ I 0 := by rw [← hx']; simp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    calc ‖coeff x.1 c‖ * ‖coeff x.2 f‖ ≤ 1 * (p : ℝ) ^ (-((k - x.2 0 : ℕ) : ℤ)) :=
          mul_le_mul (PadicInt.norm_le_one _) (hf _) (norm_nonneg _) zero_le_one
      _ ≤ (p : ℝ) ^ (-((k - I 0 : ℕ) : ℤ)) := by
          rw [one_mul]
          exact zpow_le_zpow_right₀ hp1 (by omega)

theorem coeffNormBoundIdeal_zero : (⊤ : Ideal (padicIntSeries p)) ≤ coeffNormBoundIdeal p 0 := by
  intro f _ I
  simpa using PadicInt.norm_le_one _

theorem mul_C_p_mem_coeffNormBoundIdeal_succ {k : ℕ} {x : padicIntSeries p} (hx : x ∈ coeffNormBoundIdeal p k) :
    x * MvPowerSeries.C (p : ℤ_[p]) ∈ coeffNormBoundIdeal p (k + 1) := by
  intro I
  rw [coeff_mul_C, norm_mul]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hnp : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p
  rw [hnp]
  calc ‖coeff I x‖ * (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-((k - I 0 : ℕ) : ℤ)) * (p : ℝ) ^ (-1 : ℤ) := by
        rw [zpow_neg_one]
        exact mul_le_mul_of_nonneg_right (hx I) (by positivity)
    _ = (p : ℝ) ^ (-((k - I 0 : ℕ) : ℤ) + -1) := (zpow_add₀ hp0.ne' _ _).symm
    _ ≤ (p : ℝ) ^ (-((k + 1 - I 0 : ℕ) : ℤ)) := zpow_le_zpow_right₀ hp1 (by omega)

theorem mul_X_mem_coeffNormBoundIdeal_succ {k : ℕ} {x : padicIntSeries p} (hx : x ∈ coeffNormBoundIdeal p k) :
    x * MvPowerSeries.X 0 ∈ coeffNormBoundIdeal p (k + 1) := by
  intro I
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [X_def, coeff_mul_monomial]
  split_ifs with h
  · rw [mul_one]
    refine (hx _).trans (zpow_le_zpow_right₀ hp1 ?_)
    have h0 : 1 ≤ I 0 := by simpa using h 0
    have : ((I - Finsupp.single 0 1 : Fin 1 →₀ ℕ) 0) = I 0 - 1 := by simp
    rw [this]
    omega
  · simp

theorem padicSeriesMaxIdeal_pow_le (k : ℕ) : padicSeriesMaxIdeal p ^ k ≤ coeffNormBoundIdeal p k := by
  induction k with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact coeffNormBoundIdeal_zero p
  | succ k ih =>
    rw [pow_succ]
    refine Ideal.mul_le.mpr fun x hx y hy => ?_
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hy
    have hx' := ih hx
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm x c, mul_comm x d, mul_assoc, mul_assoc]
    exact add_mem (Ideal.mul_mem_left _ _ (mul_C_p_mem_coeffNormBoundIdeal_succ p hx')) (Ideal.mul_mem_left _ _ (mul_X_mem_coeffNormBoundIdeal_succ p hx'))

theorem prod_fin1 (r : ℝ) (I : Fin 1 →₀ ℕ) :
    I.prod (fun (_ : Fin 1) (e : ℕ) => r ^ e) = r ^ (I 0) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero r), Fin.prod_univ_one]

theorem gaussNorm_le_max_pow_of_mem_maxIdeal_pow {k : ℕ} {f : padicIntSeries p} (hf : f ∈ padicSeriesMaxIdeal p ^ k) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (MvPowerSeries.map (rankOneBaseCp p).ι f) ≤
      (max r (p : ℝ)⁻¹) ^ k := by
  have hf' := padicSeriesMaxIdeal_pow_le p k hf
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  set ρ := max r (p : ℝ)⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hr0
  have hρ1 : ρ ≤ 1 := max_le hr1 (inv_le_one_of_one_le₀ hp1)
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  refine ciSup_le fun I => ?_
  have hI : ‖(rankOneBaseCp p).ι (coeff I f)‖ = ‖coeff I f‖ := by
    show ‖(padicComplexGaloisData p).ιq ((coeff I f : ℤ_[p]) : ℚ_[p])‖ = _
    rw [(padicComplexGaloisData p).ιq_norm, PadicInt.norm_def]
  simp only [coeff_map]
  rw [prod_fin1 r I, hI]
  have h1 : ‖coeff I f‖ ≤ ρ ^ (k - I 0) := by
    refine (hf' I).trans ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
  have h2 : r ^ (I 0) ≤ ρ ^ (I 0) := pow_le_pow_left₀ hr0 (le_max_left _ _) _
  calc ‖coeff I f‖ * r ^ (I 0) ≤ ρ ^ (k - I 0) * ρ ^ (I 0) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ρ ^ (k - I 0 + I 0) := (pow_add _ _ _).symm
    _ ≤ ρ ^ k := pow_le_pow_of_le_one hρ0 hρ1 (by omega)

end

end AbsoluteGrothendieck.SenOperatorRankOne.A
