import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.MatrixNorm

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts
open scoped Matrix Kronecker
variable {p : ℕ} [Fact p.Prime]
def logDifferenceQuotient (p : ℕ) [Fact p.Prime] {E : Type} [Ring E] [Module ℚ_[p] E] (a : E) (k : ℕ) : E := ((p : ℚ_[p]) ^ k)⁻¹ • (a ^ p ^ k - 1)
theorem exists_tendsto_logDifferenceQuotient {E : Type} [NormedRing E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E] (h2 : p ≠ 2) {a : E}
    (h : Tendsto (fun k : ℕ => a ^ p ^ k) atTop (𝓝 1)) : ∃ y, Tendsto (logDifferenceQuotient p a) atTop (𝓝 y) ∧ (y = 0 → ∀ᶠ k in atTop, a ^ p ^ k = 1) := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨n, hn⟩ := (h.eventually (Metric.closedBall_mem_nhds 1 (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos : (0 : ℝ) < p)))).exists
  obtain ⟨x, x1, x2⟩ := ex_onto h2 (mem_closedBall_iff_norm.1 hn)
  have e : ∀ m : ℕ, exp ((m : ℚ_[p]) • x) = exp x ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_smul, one_smul, pow_succ, ← ih]
      exact exp_add_of_commute_of_mem_ball ((Commute.refl x).smul_left _) (ex_ball h2 ((norm_smul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ m)).trans x1))) (ex_ball h2 x1)
  have d := (hasDerivAt_exp_smul_const_of_mem_ball x (0 : ℚ_[p]) (ex_ball h2 (by simp))).tendsto_slope_zero
  simp only [zero_smul, exp_zero, one_mul, zero_add] at d
  have t : Tendsto (fun m : ℕ => (p : ℚ_[p]) ^ m) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one, .of_forall fun m => pow_ne_zero m p0⟩
  refine ⟨((p : ℚ_[p]) ^ n)⁻¹ • x, (tendsto_add_atTop_iff_nat n).1 (((d.comp t).const_smul _).congr fun m => ?_), fun z => ?_⟩
  · rw [Function.comp, logDifferenceQuotient, ← Nat.cast_pow p m, e, x2, smul_smul, ← pow_mul, ← pow_add, add_comm m, Nat.cast_pow, pow_add (p : ℚ_[p]), mul_inv]
  · rw [(smul_eq_zero_iff_right (inv_ne_zero (pow_ne_zero n p0))).1 z, exp_zero] at x2
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [← Nat.add_sub_cancel' hk, pow_add, pow_mul, ← x2, one_pow]
theorem tendsto_logDifferenceQuotient_limUnder_matrix {ι : Type} [Fintype ι] [DecidableEq ι] (h2 : p ≠ 2) {a : Matrix ι ι ℚ_[p]} (h : Tendsto (fun k : ℕ => a ^ p ^ k) atTop (𝓝 1)) :
    Tendsto (logDifferenceQuotient p a) atTop (𝓝 (limUnder atTop (logDifferenceQuotient p a))) ∧ (limUnder atTop (logDifferenceQuotient p a) = 0 → ∀ᶠ k in atTop, a ^ p ^ k = 1) := by
  obtain ⟨y, y1, y2⟩ : ∃ y, Tendsto (logDifferenceQuotient p a) atTop (𝓝 y) ∧ (y = 0 → ∀ᶠ k in atTop, a ^ p ^ k = 1) := exists_tendsto_logDifferenceQuotient (E := Mx ι ℚ_[p]) h2 h
  rw [y1.limUnder_eq]
  exact ⟨y1, y2⟩
theorem baseChange_mul_log_eq_log_mul_baseChange {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {a y : Matrix ι ι ℚ_[p]} {b z : Matrix κ κ ℚ_[p]} (A : Matrix κ ι ℚ_[p])
    (hy : Tendsto (logDifferenceQuotient p a) atTop (𝓝 y)) (hz : Tendsto (logDifferenceQuotient p b) atTop (𝓝 z)) (h : ∀ᶠ k : ℕ in atTop, A * a ^ p ^ k = b ^ p ^ k * A) : SurfaceGroupOuterActions.bc A * SurfaceGroupOuterActions.bc y = SurfaceGroupOuterActions.bc z * SurfaceGroupOuterActions.bc A := by
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  congr 1
  refine tendsto_nhds_unique_of_eventuallyEq (((continuous_const.matrix_mul continuous_id).tendsto y).comp hy) (((continuous_id.matrix_mul continuous_const).tendsto z).comp hz) (h.mono fun k e => ?_)
  simp [logDifferenceQuotient, Matrix.mul_sub, Matrix.sub_mul, e]
theorem ln_holds₂ : LogarithmFamilyExists := by
  rintro p _ X d ⟨d1, d2, d3⟩
  have c : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]}, Continuous ρ → Tendsto (fun k : ℕ => ρ d ^ p ^ k) atTop (𝓝 1) := fun {_ _ _ ρ} o => by
    simpa only [Function.comp_def, map_pow, map_one] using (o.tendsto 1).comp d2
  refine ⟨fun ι _ _ ρ => SurfaceGroupOuterActions.bc (limUnder atTop (logDifferenceQuotient p (ρ d))), ⟨fun ρ e => ?_, fun ι κ _ _ _ _ ρ ρ' o o' => ⟨fun A e => ?_, fun r e => ?_⟩⟩, fun ι _ _ ρ o e m => ?_, fun ι _ _ ρ o z => ?_⟩
  · have u : ρ d = 1 := Matrix.ext fun _ _ => by simpa [d1] using e d
    have : logDifferenceQuotient p (ρ d) = fun _ => 0 := funext fun k => by simp [logDifferenceQuotient, u]
    simp [this, tendsto_const_nhds.limUnder_eq]
  · exact baseChange_mul_log_eq_log_mul_baseChange A (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o)).1 (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o')).1 ((d2.eventually e).mono fun k h => by simpa only [map_pow] using h)
  · have y := (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o)).1
    have z := (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o')).1
    beta_reduce
    generalize limUnder atTop (logDifferenceQuotient p (ρ d)) = a at y ⊢
    generalize limUnder atTop (logDifferenceQuotient p (ρ' d)) = b at z ⊢
    have k : Continuous fun x : Matrix ι ι ℚ_[p] × Matrix κ κ ℚ_[p] => x.1 ⊗ₖ x.2 := continuous_matrix fun i j =>
      (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2)
    have t : Tendsto (logDifferenceQuotient p (r d)) atTop (𝓝 (a ⊗ₖ 1 + 1 ⊗ₖ b)) :=
      (((k.tendsto (a, 1)).comp (y.prodMk_nhds (c o'))).add ((k.tendsto (1, b)).comp (tendsto_const_nhds.prodMk_nhds z))).congr fun n => by
        simp only [Function.comp, logDifferenceQuotient, ← map_pow, Matrix.smul_kronecker, Matrix.kronecker_smul, ← smul_add]
        congr 1
        rw [← Matrix.one_kronecker_one, e]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply]
        ring
    rw [t.limUnder_eq]
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite (algebraMap ℚ_[p] ℂ_[p])]
  · obtain ⟨q, q1, q2⟩ := d3 e m
    exact baseChange_mul_log_eq_log_mul_baseChange (ρ e) (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o.1)).1 (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o.1)).1 ((q1.eventually o.2.2).mono fun k h => by
      rw [← map_pow, ← map_mul, q2, map_mul, map_mul, h, one_mul])
  · simp only [map_pow]
    exact (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o)).2 (Matrix.ext fun i j => (map_eq_zero (algebraMap ℚ_[p] ℂ_[p])).1 (congrFun (congrFun z i) j))
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
