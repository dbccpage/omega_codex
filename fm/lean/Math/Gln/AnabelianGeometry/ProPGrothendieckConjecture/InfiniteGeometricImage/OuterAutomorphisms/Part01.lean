import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LengthBoundStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.DifferenceQuotients

noncomputable section
namespace ProPGrothendieck.SO.H
open Filter Topology Matrix ProPGrothendieck.OpenSubgroupCriterionFirstCase ProPGrothendieck.SenTheoryCharts
open ProPGrothendieck.SurfaceGroupOuterActions (bc cb)
open scoped Kronecker
variable {p : ℕ} [hp : Fact p.Prime]
theorem h1_nat {n : ℕ} (h : n ≠ 0) : ‖(n : ℚ_[p])⁻¹‖ ≤ n := by
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h), Padic.valuation_natCast, _root_.zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h) pow_padicValNat_dvd
theorem h1_bd {E : Type} [NormedRing E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] (o : ‖(1 : E)‖ ≤ 1) {u : E} (h : ‖u‖ ≤ 1) {N : ℕ} (N0 : 0 < N) (e : ‖u ^ N‖ ≤ (p : ℝ)⁻¹) (k : ℕ) : ‖logDifferenceQuotient p (u + 1) k‖ ≤ N := by
  have pw {x : E} {r : ℝ} (h : ‖x‖ ≤ r) (m : ℕ) : ‖x ^ m‖ ≤ r ^ m := m.rec (by simpa using o) fun m i => by
    rw [pow_succ, pow_succ]; exact (norm_mul_le _ _).trans (mul_le_mul i h (norm_nonneg _) ((norm_nonneg _).trans i))
  obtain ⟨M, m⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero k hp.1.ne_zero)
  rw [logDifferenceQuotient, ← Nat.cast_pow, m, (Commute.one_right u).add_pow, Finset.sum_range_succ', pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul, add_sub_cancel_right, Finset.smul_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n _ => ?_
  have c : ((M + 1 : ℕ) : ℚ_[p])⁻¹ * (M + 1).choose (n + 1) = M.choose n * ((n + 1 : ℕ) : ℚ_[p])⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.2 M.succ_ne_zero), ← mul_assoc, ← Nat.cast_mul, Nat.add_one_mul_choose_eq, Nat.cast_mul, mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 n.succ_ne_zero)]
  rw [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, c]
  have a : ‖u ^ (n + 1)‖ ≤ (p : ℝ)⁻¹ ^ ((n + 1) / N) := by
    conv_lhs => rw [← Nat.div_add_mod (n + 1) N, pow_add, pow_mul]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ((pw h _).trans_eq (one_pow _))).trans (pw e _))
  refine (norm_smul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (h1_nat n.succ_ne_zero))) a (norm_nonneg _) (by positivity)).trans ?_)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (Nat.cast_pos.2 hp.1.pos) _)]
  exact_mod_cast (Nat.lt_mul_div_succ _ N0).le.trans (Nat.mul_le_mul_left N (Nat.lt_pow_self hp.1.one_lt))
theorem h1_holds : H1 := by
  intro p hp X e d2
  replace d2 : Tendsto (fun k : ℕ => e⁻¹ ^ p ^ k) atTop (𝓝 1) := by simpa using d2.inv
  have c : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]}, Continuous ρ → Tendsto (fun k : ℕ => ρ e⁻¹ ^ p ^ k) atTop (𝓝 1) := fun {_ _ _ ρ} o => by
    simpa only [Function.comp_def, map_pow, map_one] using (o.tendsto 1).comp d2
  refine ⟨bc (limUnder atTop (logDifferenceQuotient p (of fun _ _ : Unit => ((X.χ e⁻¹ : ℤ_[p]) : ℚ_[p])))) () (), fun ι _ _ ρ => bc (limUnder atTop (logDifferenceQuotient p (ρ e⁻¹))),
    ⟨fun ρ o => ?_, fun ι κ _ _ _ _ ρ ρ' o o' => ⟨fun A a => ?_, fun r a => ?_⟩⟩, fun ι _ _ ρ φ o v => funext fun q => ?_, 1, 1, fun ι _ _ ρ N o u i j => ?_⟩
  · beta_reduce
    rw [show ρ e⁻¹ = of fun _ _ => _ from Matrix.ext fun _ _ => o _]
  · exact baseChange_mul_log_eq_log_mul_baseChange A (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o)).1 (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o')).1 ((d2.eventually a).mono fun k h => by simpa only [map_pow] using h)
  · have y := (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o)).1
    have z := (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o')).1
    beta_reduce
    generalize limUnder atTop (logDifferenceQuotient p (ρ e⁻¹)) = s at y ⊢
    generalize limUnder atTop (logDifferenceQuotient p (ρ' e⁻¹)) = b at z ⊢
    have k : Continuous fun x : Matrix ι ι ℚ_[p] × Matrix κ κ ℚ_[p] => x.1 ⊗ₖ x.2 := continuous_matrix fun i j =>
      (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2)
    have t : Tendsto (logDifferenceQuotient p (r e⁻¹)) atTop (𝓝 (s ⊗ₖ 1 + 1 ⊗ₖ b)) :=
      (((k.tendsto (s, 1)).comp (y.prodMk_nhds (c o'))).add ((k.tendsto (1, b)).comp (tendsto_const_nhds.prodMk_nhds z))).congr fun n => by
        simp only [Function.comp, logDifferenceQuotient, ← map_pow, Matrix.smul_kronecker, Matrix.kronecker_smul, ← smul_add]
        congr 1
        rw [← Matrix.one_kronecker_one, a]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply]
        ring
    rw [t.limUnder_eq]
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite (algebraMap ℚ_[p] ℂ_[p])]
  · have k : Continuous fun A : Matrix ι ι ℚ_[p] => cb φ (bc A *ᵥ v) q := continuous_finsetSum _ fun i _ => Continuous.const_smul (g := fun A : Matrix ι ι ℚ_[p] => ∑ j, bc A i j * v j) (continuous_finsetSum _ fun j _ =>
      ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp (continuous_id.matrix_elem i j)).mul continuous_const) (φ i q)
    refine (((k.tendsto _).comp (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o.1)).1).congr fun n => ?_).limUnder_eq
    have s i := (o.2 i).2 (e⁻¹ ^ p ^ n) q
    rw [inv_pow, inv_inv, ← inv_pow] at s
    simp only [Function.comp, cb, s, logDifferenceQuotient, ← map_pow, mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul, map_sub, map_sum, map_inv₀, map_pow (algebraMap ℚ_[p] ℂ_[p]), map_natCast, apply_ite (algebraMap ℚ_[p] ℂ_[p]), map_one, map_zero, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  · have o1 := Mx.one_le (n := ι) (norm_one (α := ℚ_[p])).le
    have N0 : 0 < N := Nat.pos_of_ne_zero fun z => by simpa using u.2 [] z.symm i i
    have := h1_bd (p := p) (E := Mx ι ℚ_[p]) o1 (u := (ρ e⁻¹ - 1 : Matrix ι ι ℚ_[p])) ((Mx.le_iff _ zero_le_one).2 fun i j => ((congrArg norm (sub_eq_add_neg (ρ e⁻¹ i j) _)).trans_le (IsUltrametricDist.norm_add_le_max (ρ e⁻¹ i j) (-(1 : Matrix ι ι ℚ_[p]) i j))).trans
      (max_le (u.1 _ i j) ((norm_neg _).trans_le ((Mx.ent (1 : Mx ι ℚ_[p]) i j).trans o1)))) N0 ((Mx.le_iff _ (by positivity)).2 fun i j => by
      have := u.2 (.replicate N e⁻¹) (by simp) i j
      rw [List.map_replicate, List.prod_replicate] at this
      simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one _ (-1)).2 (by rw [neg_add_cancel, zpow_zero]; exact this))
    rw [one_mul, pow_one]
    refine (norm_algebraMap' ℂ_[p] _).trans_le (le_of_tendsto' (((continuous_id.matrix_elem i j).norm.tendsto _).comp (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o)).1) fun k => (Mx.ent _ i j).trans ?_)
    exact (congrArg (fun a : Matrix ι ι ℚ_[p] => norm (E := Mx ι ℚ_[p]) (logDifferenceQuotient p a k)) (sub_add_cancel _ 1).symm).trans_le (this k)
end ProPGrothendieck.SO.H
