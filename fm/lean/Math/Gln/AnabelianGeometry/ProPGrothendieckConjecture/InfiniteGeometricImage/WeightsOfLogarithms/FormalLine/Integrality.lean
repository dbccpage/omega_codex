import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.MonicFamily

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries ProPGrothendieck.VirtuallySolubleAction Multiplicative
open scoped MvPowerSeries.WithPiTopology
theorem coeff_eq_zero_of_X_pow_dvd_aeval {K : Type} [Field K] {w : K⟦X⟧} (w0 : constantCoeff w ≠ 0) (k : ℕ) : ∀ Q : Polynomial K, X ^ k ∣ Polynomial.aeval (X * w) Q → ∀ i < k, Q.coeff i = 0 := by
  induction k with
  | zero => nofun
  | succ k I =>
    intro Q h
    rw [← Q.X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
    have z : Q.coeff 0 = 0 := by simpa [PowerSeries.algebraMap_apply] using X_dvd_iff.1 ((dvd_pow_self _ k.succ_ne_zero).trans h)
    rw [z, map_zero, add_zero, pow_succ', mul_assoc, mul_dvd_mul_iff_left X_ne_zero, (isUnit_iff_constantCoeff.2 w0.isUnit).dvd_mul_left] at h
    rintro (_ | i) l
    exacts [z, Polynomial.coeff_divX.symm.trans (I _ h i (by omega))]
theorem formalLine_integrality {p : ℕ} [Fact p.Prime] {f : Multiplicative ℤ_[p] →* MvPowerSeries Unit ℤ_[p]} (u : IsUniversalCharacterBasis (p := p) (fun _ : Unit => ofAdd (1 : ℤ_[p])) f) {x₀ : ℂ_[p]} (h0 : x₀ ≠ 0)
    {j : MvPowerSeries Unit ℤ_[p] →+* ℂ_[p]⟦X⟧} (cj : Continuous j) (hj : ∀ v, j (f v) = rescale (x₀ * zC p v.toAdd) (exp ℂ_[p])) :
    Function.Injective j ∧ ∀ (n : ℕ) (F : MvPowerSeries Unit ℤ_[p]) (c : ℂ_[p]), n ≠ 0 → j F = (n : ℂ_[p]⟦X⟧) * rescale c (exp ℂ_[p]) → ∃ τ : ℤ_[p], c = x₀ * zC p τ := by
  have D (c : ℂ_[p]) : derivative (R := _) (rescale c (exp ℂ_[p])) = c • rescale c (exp ℂ_[p]) := by
    ext i; have := i.cast_add_one_ne_zero (R := ℂ_[p]); simp [coeff_derivative, Nat.factorial_succ]; field_simp; ring
  have t : 1 + j (X : ℤ_[p]⟦X⟧) = rescale x₀ (exp ℂ_[p]) := show 1 + j (.X ()) = _ by simpa [u.2.2.2.2.1 ()] using hj (ofAdd 1)
  obtain ⟨w, e⟩ : X ∣ j (X : ℤ_[p]⟦X⟧) := X_dvd_iff.2 (by simpa using congrArg (coeff 0) t)
  have w0 : constantCoeff w ≠ 0 := by rw [e] at t; simpa [← show constantCoeff w = x₀ by simpa [coeff_one] using congrArg (coeff 1) t] using h0
  have c (a : ℤ_[p]) : j (C a : ℤ_[p]⟦X⟧) = C (zC p a) := congrFun (PadicInt.denseRange_intCast.equalizer (g := j ∘ MvPowerSeries.C) (h := MvPowerSeries.C ∘ zC p) (cj.comp MvPowerSeries.WithPiTopology.continuous_C)
    (MvPowerSeries.WithPiTopology.continuous_C.comp SurfaceActionWeightCriterion.continuous_zC) (funext fun n => by simp only [Function.comp, map_intCast])) a
  have T (F : ℤ_[p]⟦X⟧) (N : ℕ) : ∃ H, j F = X ^ N * H + Polynomial.aeval (X * w) ((trunc N F).map (zC p)) := ⟨w ^ N * j (mk fun i => coeff (i + N) F : ℤ_[p]⟦X⟧), by
    let J : ℤ_[p]⟦X⟧ →+* ℂ_[p]⟦X⟧ := j
    change J F = _ * (_ * J _) + _
    rw [← mul_assoc, ← mul_pow, ← show J X = _ from e, ← map_pow, ← map_mul, Polynomial.aeval_def, Polynomial.eval₂_map, show (algebraMap _ _).comp (zC p) = J.comp C from RingHom.ext fun a => (c a).symm, ← Polynomial.hom_eval₂,
      Polynomial.eval₂_C_X_eq_coe, ← map_add, ← eq_X_pow_mul_shift_add_trunc]⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun F z => PowerSeries.ext (R := ℤ_[p]) fun i => ?_, fun n (F : ℤ_[p]⟦X⟧) a n0 h => ?_⟩
  · obtain ⟨H, q⟩ := T F (i + 1)
    have := coeff_eq_zero_of_X_pow_dvd_aeval w0 (i + 1) _ ⟨-H, by linear_combination z - q⟩ i i.lt_succ_self
    rwa [Polynomial.coeff_map, coeff_trunc, if_pos i.lt_succ_self, ← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero] at this
  have r (m : ℕ) : x₀ * (zC p (coeff (m + 1) F) * (m + 1)) = (a - x₀ * m) * zC p (coeff m F) := by
    obtain ⟨H, q⟩ := T F (m + 2)
    have g (i) (l : i < m + 2) : ((trunc (m + 2) F).map (zC p)).coeff i = zC p (coeff i F) := by rw [Polynomial.coeff_map, coeff_trunc, if_pos l]
    generalize (trunc (m + 2) F).map (zC p) = P at q g
    have d : derivative (R := _) (j F) = a • j F := by rw [h, ← nsmul_eq_mul, map_nsmul, D, smul_comm]
    have k : derivative (R := _) (X * w) = x₀ • (1 + X * w) := by simpa [← t, e, -Derivation.leibniz] using D x₀
    rw [q, map_add, Derivation.map_aeval, k, Derivation.leibniz, Derivation.leibniz_pow, derivative_X] at d
    have := coeff_eq_zero_of_X_pow_dvd_aeval w0 (m + 1) (x₀ • (P.derivative + Polynomial.X * P.derivative) - a • P) ⟨a • X * H - X * derivative (R := _) H - (m + 2) • H, by
      simp only [map_sub, map_smul, map_add, map_mul, Polynomial.aeval_X, smul_eq_mul, smul_eq_C_mul, nsmul_eq_mul, Nat.add_one_sub_one] at d ⊢
      linear_combination d⟩ m m.lt_succ_self
    rw [← g _ (by omega), ← g _ (by omega)]
    cases m <;> simp [Polynomial.coeff_derivative] at this ⊢ <;> linear_combination this
  have f0 : zC p (coeff 0 F) = n := by
    obtain ⟨H, q⟩ := T F 1
    simpa [trunc_one_left, PowerSeries.algebraMap_apply, ← coeff_zero_eq_constantCoeff_apply (rescale _ _)] using congrArg constantCoeff (q.symm.trans h)
  have n1 : (n : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 n0
  obtain ⟨b, rfl⟩ : ∃ b : ℚ_[p], a = x₀ * algebraMap _ _ b := ⟨(coeff 1 F : ℤ_[p]) / n, by
    rw [map_div₀, map_natCast, ← mul_div_assoc, eq_div_iff n1, ← f0]; exact show _ = x₀ * zC p _ by simpa using (r 0).symm⟩
  refine ⟨⟨b, not_lt.1 fun l => ?_⟩, rfl⟩
  have g (m : ℕ) : ‖b‖ ^ m * ‖(n : ℂ_[p])‖ ≤ ‖zC p (coeff m F)‖ := by
    induction m with
    | zero => simp [← f0]
    | succ m I =>
      have := congrArg norm (mul_left_cancel₀ h0 ((r m).trans (by rw [← mul_sub, mul_assoc])))
      have s := (IsUltrametricDist.norm_natCast_le_one ℂ_[p] m).trans_lt l
      rw [← Nat.cast_succ, norm_mul, norm_mul, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using s.ne'), norm_neg, norm_algebraMap', max_eq_left s.le] at this
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left I (norm_nonneg _)).trans (this.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)))
  obtain ⟨m, o⟩ := pow_unbounded_of_one_lt (1 / ‖(n : ℂ_[p])‖) l
  exact ((div_lt_iff₀ (norm_pos_iff.2 n1)).1 o).not_ge ((g m).trans ((SenTheoryCharts.norm_zC₂ _).trans_le (PadicInt.norm_le_one _)))
end ProPGrothendieck.SO.F
