import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.Part01

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Matrix ProPGrothendieck.OpenSubgroupCriterionFirstCase ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SO.H
open ProPGrothendieck.SurfaceGroupOuterActions (bc cb)
open scoped Kronecker
theorem exists_logarithm_family_value_at_multiplier : SurfaceGroupOuterActions.ForAllFrattiniTrivialActions fun p _ X => ∀ e : X.E, Tendsto (fun k : ℕ => e ^ p ^ k) atTop (𝓝 1) → ∃ w Θ, Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (zC p (X.χ e) ^ p ^ k - 1)) atTop (𝓝 (-w)) ∧
    SurfaceGroupOuterActions.IsNaturalTensorDerivation X.χ w Θ ∧ SurfaceGroupOuterActions.IsInducedOperator Θ (SurfaceGroupOuterActions.ActionLogarithm e) ∧ BoundedByLength Θ := by
  intro p hp X e d1
  have d2 : Tendsto (fun k : ℕ => e⁻¹ ^ p ^ k) atTop (𝓝 1) := by simpa using d1.inv
  have c : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]}, Continuous ρ → Tendsto (fun k : ℕ => ρ e⁻¹ ^ p ^ k) atTop (𝓝 1) := fun {_ _ _ ρ} o => by
    simpa only [Function.comp_def, map_pow, map_one] using (o.tendsto 1).comp d2
  refine ⟨bc (limUnder atTop (logDifferenceQuotient p (of fun _ _ : Unit => ((X.χ e⁻¹ : ℤ_[p]) : ℚ_[p])))) () (), fun ι _ _ ρ => bc (limUnder atTop (logDifferenceQuotient p (ρ e⁻¹))), ?_,
    ⟨fun ρ o => ?_, fun ι κ _ _ _ _ ρ ρ' o o' => ⟨fun A a => ?_, fun r a => ?_⟩⟩, fun ι _ _ ρ φ o v => funext fun q => ?_, 1, 1, fun ι _ _ ρ N o u i j => ?_⟩
  · let ρ₁ : X.E →* Matrix Unit Unit ℚ_[p] := ⟨⟨fun x => of fun _ _ => ((X.χ x : ℤ_[p]) : ℚ_[p]), by ext; simp⟩, fun x y => by ext; simp [Matrix.mul_apply]⟩
    have u0 : Continuous fun x : X.E => (X.χ x : ℤ_[p]) := Units.continuous_val.comp X.con.2.1
    have uc : Continuous fun x : X.E => ((X.χ x : ℤ_[p]) : ℚ_[p]) := continuous_subtype_val.comp u0
    have o₁ : Continuous ρ₁ := continuous_matrix fun _ _ => uc
    have t1 := (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp (continuous_id.matrix_elem () ())).tendsto _).comp (tendsto_logDifferenceQuotient_limUnder_matrix X.odd (c o₁)).1
    have zc : Continuous fun x : X.E => zC p (X.χ x) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp (uc)
    have t2 : Tendsto (fun k : ℕ => zC p (X.χ (e ^ p ^ k))) atTop (𝓝 1) := by
      have := (zc.tendsto 1).comp d1
      rw [map_one, Units.val_one, map_one] at this
      exact this
    have t3 := (t1.mul t2).neg
    rw [mul_one] at t3
    refine t3.congr fun k => ?_
    have u : zC p (X.χ (e⁻¹ ^ p ^ k)) * zC p (X.χ (e ^ p ^ k)) = 1 := by rw [← map_mul, ← Units.val_mul, ← map_mul, inv_pow, inv_mul_cancel]; simp
    have v : (algebraMap ℚ_[p] ℂ_[p]) (logDifferenceQuotient p (ρ₁ e⁻¹) k () ()) = ((p : ℂ_[p]) ^ k)⁻¹ * (zC p (X.χ (e⁻¹ ^ p ^ k)) - 1) := by
      rw [logDifferenceQuotient, ← map_pow, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul, map_mul, map_inv₀, map_pow (algebraMap ℚ_[p] ℂ_[p]), map_natCast, map_sub, map_one]
      rfl
    have x : zC p (X.χ e) ^ p ^ k = zC p (X.χ (e ^ p ^ k)) := by rw [map_pow, Units.val_pow_eq_pow_val, map_pow]
    simp only [Function.comp, id]
    rw [v, x, smul_eq_mul]
    linear_combination (-((p : ℂ_[p]) ^ k)⁻¹) * u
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
end ProPGrothendieck.SO.A.U
