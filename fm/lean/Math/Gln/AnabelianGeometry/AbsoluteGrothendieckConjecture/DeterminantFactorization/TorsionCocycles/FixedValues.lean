import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.Units
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.LogarithmOfFactor
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.Convergence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.NormBounds.MagnusHomomorphismBound
namespace AbsoluteGrothendieck.DeterminantFactorization.TorsionCocycles
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem to_log_cont : ContinuousOn (padicLogSeries p) {u | ‖u - 1‖ < 1} := by
  intro u0 h0
  have hp : (0 : ℝ) < (p : ℝ) ^ (-2 : ℤ) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min ε ((p : ℝ) ^ (-2 : ℤ)), lt_min hε hp, fun u hu hd => ?_⟩
  have n0 := ne_zero_of_norm_sub_one_lt_one h0
  have e : ‖u * u0⁻¹ - 1‖ = ‖u - u0‖ := by
    rw [show u * u0⁻¹ - 1 = (u - u0) * u0⁻¹ by field_simp, norm_mul, norm_inv, norm_eq_one_of_norm_sub_one_lt_one₄ h0, inv_one, mul_one]
  rw [dist_eq_norm] at hd ⊢
  have := LogMul_thm (p := p) u u0⁻¹ hu (norm_inv_sub_one_lt_one h0)
  rw [rankOneLine_log_inv h0, ← sub_eq_add_neg] at this
  rw [← this, LogNorm_thm (p := p) _ (e ▸ (hd.trans_le (min_le_right _ _)).le), e]
  exact hd.trans_le (min_le_left _ _)

theorem to_log_prod {ι : Type} (s : Finset ι) (b : ι → ℂ_[p]) (k : ι → ℤ) (hb : ∀ i ∈ s, ‖b i - 1‖ < 1) :
    ‖∏ i ∈ s, b i ^ k i - 1‖ < 1 ∧ padicLogSeries p (∏ i ∈ s, b i ^ k i) = ∑ i ∈ s, (k i : ℂ_[p]) * padicLogSeries p (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicLogSeries_one]
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hb i (Finset.mem_insert_of_mem hi)
    obtain ⟨h3, h4⟩ := padicLogSeries_zpow (hb a (Finset.mem_insert_self _ _)) (k a)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, LogMul_thm (p := p) _ _ h3 h1, h2, h4]
    exact ⟨norm_mul_sub_one_lt_one₂ h3 h1, rfl⟩

theorem to_fermat {u : ℤ_[p]} (hu : IsUnit u) : (p : ℤ_[p]) ∣ u ^ (p - 1) - 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
    map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one (hu.map _).ne_zero, sub_self]

theorem to_lvl {n : ℕ} {η : ℂ_[p]} (h : η ^ p ^ n = 1) : ∀ i : Fin 1, (![η] : Fin 1 → ℂ_[p]) i ^ p ^ n = 1 :=
  fun i => by fin_cases i; exact h

theorem to_U (hE : GroupRingEvaluationRules p) {n : ℕ} (hn : 0 < n) {G : padicIntMvPowerSeries p 1} (hG : IsUnit G) : ∃ u : padicIntMvPowerSeries p 1,
    constantCoeff u = 1 ∧ ∀ η : ℂ_[p], IsPrimitiveRoot η (p ^ n) → ev p ![η] u = ev p ![η] G ^ (p - 1) := by
  obtain ⟨r, hr⟩ := to_fermat (hG.map (constantCoeff : padicIntMvPowerSeries p 1 →+* ℤ_[p]))
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨G ^ (p - 1) - C r * Polynomial.eval (1 + X 0) (Polynomial.cyclotomic (p ^ (k + 1)) (padicIntMvPowerSeries p 1)), ?_,
    fun η hη => ?_⟩
  · rw [map_sub, map_mul, map_pow, constantCoeff_C, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map,
      Polynomial.map_cyclotomic, map_add, map_one, constantCoeff_X, add_zero, Polynomial.eval_one_cyclotomic_prime_pow]
    linear_combination hr
  · obtain ⟨E, h1, -, h3⟩ := ((hE 1).2.2 _ _ (to_lvl hη.pow_eq_one)).1
    rw [← h1, ← h1, map_sub, map_mul, map_pow, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map,
      Polynomial.map_cyclotomic, map_add, map_one, h3, add_sub_cancel]
    have := hη.isRoot_cyclotomic (pow_pos (Fact.out : p.Prime).pos _)
    rw [show (![η] : Fin 1 → ℂ_[p]) 0 = η from rfl, this.eq_zero, mul_zero, sub_zero]

theorem to_disc (hE : GroupRingEvaluationRules p) {n : ℕ} {η : ℂ_[p]} (hη : η ^ p ^ n = 1) {G : padicIntMvPowerSeries p 1} (hG : IsUnit G) :
    ‖ev p ![η] G ^ (p - 1) - 1‖ < 1 := by
  obtain ⟨r, hr⟩ := to_fermat (hG.map (constantCoeff : padicIntMvPowerSeries p 1 →+* ℤ_[p]))
  obtain ⟨E, h1, -, -⟩ := ((hE 1).2.2 _ _ (to_lvl hη)).1
  have h2 := ((hE 1).2.2 _ _ (to_lvl hη)).2.2.2.1 (G ^ (p - 1))
  rw [← h1, map_pow, h1] at h2
  rw [← sub_add_sub_cancel _ (padicIntToComplexPadic p (constantCoeff (G ^ (p - 1))))]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 ?_)
  rw [map_pow, ← map_one (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι, ← map_sub, hr]
  exact (AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds.norm_padicIntToComplexPadic p _).trans_lt (PadicInt.norm_lt_one_iff_dvd _ |>.2 ⟨r, rfl⟩)

theorem sum_inv_pow_mul_sub_div_telescope (f : ℕ → ℂ_[p]) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ * (f i - f (i + 1) / p) = f 0 - ((p : ℂ_[p]) ^ n)⁻¹ * f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring
theorem vec_pow_prime_pow_succ (η : ℂ_[p]) (i : ℕ) : (![η ^ p ^ i] : Fin 1 → ℂ_[p]) ^ p = ![η ^ p ^ (i + 1)] := by
  funext j; fin_cases j; simp [pow_succ, pow_mul]
theorem pow_prime_pow_pow_eq_one {n : ℕ} {η : ℂ_[p]} (h : η ^ p ^ n = 1) (i : ℕ) : (η ^ p ^ i) ^ p ^ n = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
theorem to_one : (![1] : Fin 1 → ℂ_[p]) = 1 := by funext j; fin_cases j; rfl

theorem to_fix (hE : GroupRingEvaluationRules p) {n : ℕ} {η : ℂ_[p]} (hη : η ^ p ^ n = 1) {σ : padicInertiaSubgroup p}
    (hσ : (p : ℤ_[p]) ^ n ∣ inertiaCyclotomicCharVal p σ - 1) :
    σ • η = η ∧ ∀ f : padicIntMvPowerSeries p 1, ev p ![η] (push p (tw p 1 σ) f) = ev p ![η] f := by
  have e : PadicInt.toZModPow n (inertiaCyclotomicCharVal p σ) = ((1 : ℕ) : ZMod (p ^ n)) := by
    obtain ⟨u, hu⟩ := hσ
    rw [eq_add_of_sub_eq hu, map_add, map_one, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
    simp
  have e2 : η ^ (PadicInt.toZModPow n (inertiaCyclotomicCharVal p σ)).val = η := by
    rw [e, ZMod.val_natCast, ← pow_eq_pow_mod 1 hη, pow_one]
  refine ⟨(padicCyclotomicChar_cyc n η hη σ).trans e2, fun f => ?_⟩
  rw [((hE 1).2.2 n _ (to_lvl hη)).2.2.1]
  congr 1
  funext i
  rw [((hE 1).2.2 n _ (to_lvl hη)).2.1]
  fin_cases i
  simpa [tw] using e2
end
end AbsoluteGrothendieck.DeterminantFactorization.TorsionCocycles
