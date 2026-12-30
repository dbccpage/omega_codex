import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.Generation

namespace AbsoluteGrothendieck.W72.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p : ℕ} [Fact p.Prime]

theorem norm_natCast_prime_of_isometry {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) : ‖(p : CC)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast io p, hio, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]

theorem one_le_norm_natCast_of_coprime₂ (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) {m : ℕ} (hm : Nat.Coprime p m) : 1 ≤ ‖(m : CC)‖ := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hm
  have hc : (a : CC) * (p : CC) + (b : CC) * (m : CC) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → CC) hab
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h1 := IsUltrametricDist.norm_add_le_max ((a : CC) * (p : CC)) ((b : CC) * (m : CC))
  rw [hc, norm_one, norm_mul, norm_mul, hp] at h1
  have ha := IsUltrametricDist.norm_intCast_le_one CC a
  have hb := IsUltrametricDist.norm_intCast_le_one CC b
  by_contra hlt
  push Not at hlt
  have e1 : ‖(a : CC)‖ * (p : ℝ)⁻¹ < 1 := (mul_le_of_le_one_left (by positivity) ha).trans_lt hp1
  have e2 : ‖(b : CC)‖ * ‖(m : CC)‖ < 1 := (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt hlt
  have := max_lt e1 e2
  linarith

theorem expConvergenceRadius_pow_pred_le_norm_factorial (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) {n : ℕ} (hn : 1 ≤ n) :
    expConvergenceRadius p ^ (n - 1) ≤ ‖((n.factorial : ℕ) : CC)‖ := by
  have hpr : p.Prime := Fact.out
  set m := n.factorial with hmdef
  have hm0 : m ≠ 0 := Nat.factorial_ne_zero n
  set v := m.factorization p with hv
  have hsplit : p ^ v * (m / p ^ v) = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : Nat.Coprime p (m / p ^ v) := Nat.coprime_ordCompl hpr hm0
  have hnorm : ‖(m : CC)‖ = (p : ℝ)⁻¹ ^ v * ‖((m / p ^ v : ℕ) : CC)‖ := by
    conv_lhs => rw [← hsplit]
    rw [Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, hp]
  have hv' : v = padicValNat p m := by rw [hv, Nat.factorization_def m hpr]
  have hleg : (p - 1) * v < n := by
    rw [hv']; exact sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega)
  have hpR : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlegR : ((p : ℝ) - 1) * (v : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have : (p - 1) * v ≤ n - 1 := by omega
    have h2 : (((p - 1 : ℕ) : ℝ)) * (v : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub hpr.one_le, Nat.cast_one] at h2
  have hom : expConvergenceRadius p ^ (n - 1) ≤ (p : ℝ)⁻¹ ^ v := by
    unfold expConvergenceRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le hpR.le ?_
    rw [neg_div, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, one_mul, le_div_iff₀ hp1]
    linarith
  rw [hnorm]
  calc expConvergenceRadius p ^ (n - 1) ≤ (p : ℝ)⁻¹ ^ v := hom
    _ = (p : ℝ)⁻¹ ^ v * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_norm_natCast_of_coprime₂ hp hcop) (by positivity)

theorem expConvergenceRadius_le_one₃ (p : ℕ) [Fact p.Prime] : expConvergenceRadius p ≤ 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  unfold expConvergenceRadius
  refine Real.rpow_le_one_of_one_le_of_nonpos hp.le ?_
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)

theorem expConvergenceRadius_pow_le_norm_factorial (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (n : ℕ) : expConvergenceRadius p ^ n ≤ ‖((n.factorial : ℕ) : CC)‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (pow_le_pow_of_le_one (generation_expConvergenceRadius_pos p).le (expConvergenceRadius_le_one₃ p) (Nat.sub_le n 1)).trans (expConvergenceRadius_pow_pred_le_norm_factorial hp hn)

theorem coeff_es_eq_pow_div_factorial (y : CC) (k : ℕ) : PowerSeries.coeff k (es y) = y ^ k / (k.factorial : CC) := by
  simp [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

theorem exponentialBound_constantCoeff_es (y : CC) : PowerSeries.constantCoeff (es y) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_es_eq_pow_div_factorial]; simp

theorem norm_coeff_exp_le (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (y : CC) (k : ℕ) :
    ‖PowerSeries.coeff k (es y)‖ ≤ (‖y‖ / expConvergenceRadius p) ^ k := by
  rw [coeff_es_eq_pow_div_factorial, norm_div, norm_pow, div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (generation_expConvergenceRadius_pos p) k) (expConvergenceRadius_pow_le_norm_factorial hp k)

theorem norm_coeff_exp_mul_pow_le (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) {r : ℝ} (hr : 0 ≤ r) (y : CC) (k : ℕ) :
    ‖PowerSeries.coeff k (es y)‖ * r ^ k ≤ (r * ‖y‖ / expConvergenceRadius p) ^ k := by
  calc _ ≤ (‖y‖ / expConvergenceRadius p) ^ k * r ^ k := mul_le_mul_of_nonneg_right (norm_coeff_exp_le hp y k) (pow_nonneg hr k)
    _ = _ := by rw [← mul_pow]; congr 1; ring

theorem bd_one_es_of_le_expConvergenceRadius (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) {r : ℝ} {y : CC} (hr : 0 ≤ r) (hy : r * ‖y‖ ≤ expConvergenceRadius p) :
    Bd r 1 (es y) := fun k =>
  (norm_coeff_exp_mul_pow_le hp hr y k).trans (pow_le_one₀ (by have := generation_expConvergenceRadius_pos p; positivity) ((div_le_one (generation_expConvergenceRadius_pos p)).2 hy))

theorem es1_bd (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) {r : ℝ} {y : CC} (hr : 0 ≤ r) (hy : r * ‖y‖ ≤ expConvergenceRadius p) :
    Bd r (r * ‖y‖ / expConvergenceRadius p) (es y - 1) := fun k => by
  have hx0 : 0 ≤ r * ‖y‖ / expConvergenceRadius p := by have := generation_expConvergenceRadius_pos p; positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [map_sub, coeff_es_eq_pow_div_factorial, PowerSeries.coeff_one, if_pos rfl]; simpa using hx0
  · rw [map_sub, PowerSeries.coeff_one, if_neg hk.ne', sub_zero]
    exact (norm_coeff_exp_mul_pow_le hp hr y k).trans (pow_le_of_le_one hx0 ((div_le_one (generation_expConvergenceRadius_pos p)).2 hy) hk.ne')
end

end
end AbsoluteGrothendieck.W72.Mult
