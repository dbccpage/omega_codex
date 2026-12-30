import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.LeafData.ContinuityInForms

namespace AbsoluteGrothendieck.DiscClassDeformation.ExistsDiscData
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {h : ℕ} {r : Fin 1 → ℝ} {io : ℂ_[p] →+* CC}

def st_W (y : Fin 1 → CC) : PS 0 CC := MvPowerSeries.C (y 0) * expSubOneDivLinear y

theorem X_mul_expQuotient_eq_exp_sub_one (y : Fin 1 → CC) : MvPowerSeries.X 0 * st_W y = ex y - 1 := by
  rw [← lin_mul_w, Fin.sum_univ_one, st_W]
  ring

theorem st_V (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 < r i) {y : Fin 1 → CC} (h0 : y 0 ≠ 0)
    (hy : ∀ i, 2 * r i * ‖y i‖ ≤ expConvergenceRadius p / 2 * expConvergenceRadius p) :
    st_W y * (st_W y)⁻¹ = 1 ∧ HasGaussNormLe r (st_W y)⁻¹ ‖y 0‖⁻¹ := by
  have hR : ∀ i, 0 ≤ 2 * r i := fun i => by have := hr i; positivity
  have hc : MvPowerSeries.constantCoeff (expSubOneDivLinear y) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_w, coeff_expSeries]
    simp
  obtain ⟨v, hv, hvb⟩ := exists_inv_one_sub_gaussLe_one hr (by rw [map_sub, hc, map_one, sub_self]) (gaussLe_one_sub_expSubOneDivLinear hL hR hy)
  rw [sub_sub_cancel] at hv
  have h1 : st_W y * (st_W y)⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by simp [st_W, hc, h0])
  have h2 : st_W y * (MvPowerSeries.C (y 0)⁻¹ * v) = 1 := by
    rw [st_W, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ h0, map_one, one_mul, hv]
  have h3 : (st_W y)⁻¹ = MvPowerSeries.C (y 0)⁻¹ * v := by
    linear_combination (MvPowerSeries.C (y 0)⁻¹ * v) * h1 - (st_W y)⁻¹ * h2
  refine ⟨h1, ?_⟩
  rw [h3]
  simpa using gaussLe_mul (fun i => (hr i).le) (gaussLe_C (r := r) (y 0)⁻¹) hvb

theorem st_near {β β1 : Fin 1 → (Fin h → ℤ_[p]) → CC} (a : Fin h → ℤ_[p]) (n : ℕ) {η : ℝ}
    (hb : ∀ i a, ‖β1 i a - β i a‖ ≤ η) (i : Fin 1) :
    ‖(n • fun i => β1 i a) i - (n • fun i => β i a) i‖ ≤ η := by
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]
  exact (IsUltrametricDist.norm_nsmul_le _ _).trans (hb i a)

theorem st_norm_eq {x y : CC} (hxy : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hxy.ne
  rwa [sub_add_cancel, max_eq_right hxy.le] at this

theorem isContinuousInForm_inv_expQuotient (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 < r i) {β : Fin 1 → (Fin h → ℤ_[p]) → CC} (hl : Lin io β)
    (a : Fin h → ℤ_[p]) (n : ℕ) (h0 : (n • fun i => β i a) 0 ≠ 0)
    (hy : ∀ i, 2 * r i * ‖(n • fun i => β i a) i‖ ≤ expConvergenceRadius p / 2 * expConvergenceRadius p) :
    isContinuousInForm io β r fun γ => (st_W (n • fun i => γ i a))⁻¹ := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have hom1 : expConvergenceRadius p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (div_nonpos_of_nonpos_of_nonneg (by norm_num)
      (by have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
          linarith))
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  set y0 := n • fun i => β i a with hy0
  have hn : 0 < ‖y0 0‖ := norm_pos_iff.2 h0
  have hr0 := hr 0
  refine ⟨‖y0 0‖⁻¹, fun ε hε => ?_⟩
  set κ := min (1 / 2) (ε * r 0 * ‖y0 0‖ ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨min (‖y0 0‖ / 2) (κ * expConvergenceRadius p / r 0), by positivity, fun β1 l1 hb => ?_⟩
  set y1 := n • fun i => β1 i a with hy1
  have h1 : ∀ i, ‖y1 i - y0 i‖ ≤ _ := st_near a n hb
  have h2 : ‖y1 0‖ = ‖y0 0‖ := st_norm_eq ((h1 0).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  obtain ⟨a1, a2⟩ := st_V hL hr h0 hy
  obtain ⟨b1, b2⟩ := st_V hL hr (y := y1) (norm_pos_iff.1 (h2 ▸ hn)) fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [h2]; exact hy 0
  rw [h2] at b2
  have c1 : HasGaussNormLe r (ex y0 : PS 0 CC) 1 := gaussLe_expSeries_one hL hr' fun i => by
    have := hy i
    have := mul_nonneg (hr' i) (norm_nonneg (y0 i))
    nlinarith
  have c2 : HasGaussNormLe r (ex (y1 - y0) - 1 : PS 0 CC) κ := Le_ex_sub_one hL hr' hκ0.le
    ((min_le_left _ _).trans_lt (by norm_num)) fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [mul_comm, ← le_div_iff₀ hr0]
      exact (h1 0).trans (min_le_right _ _)
  have c3 : HasGaussNormLe r (st_W y1 - st_W y0) (κ / r 0) := Le_of_X_mul hr 0 (by
    have e : MvPowerSeries.X 0 * (st_W y1 - st_W y0) = ex y0 * (ex (y1 - y0) - 1) := by
      rw [mul_sub, X_mul_expQuotient_eq_exp_sub_one, X_mul_expQuotient_eq_exp_sub_one, mul_sub, expSeries_mul_expSeries, add_sub_cancel]; ring
    rw [e, div_mul_cancel₀ _ hr0.ne']
    simpa using gaussLe_mul hr' c1 c2)
  have c4 : HasGaussNormLe r ((st_W y1)⁻¹ - (st_W y0)⁻¹) ε := by
    have e : (st_W y1)⁻¹ - (st_W y0)⁻¹ = -((st_W y0)⁻¹ * (st_W y1)⁻¹ * (st_W y1 - st_W y0)) := by
      linear_combination (st_W y0)⁻¹ * b1 - (st_W y1)⁻¹ * a1
    rw [e]
    refine gaussLe_neg (gaussLe_mono (gaussLe_mul hr' (gaussLe_mul hr' a2 b2) c3) ?_)
    have : κ ≤ ε * r 0 * ‖y0 0‖ ^ 2 := min_le_right _ _
    calc ‖y0 0‖⁻¹ * ‖y0 0‖⁻¹ * (κ / r 0) ≤ ‖y0 0‖⁻¹ * ‖y0 0‖⁻¹ * (ε * r 0 * ‖y0 0‖ ^ 2 / r 0) := by gcongr
      _ = ε := by field_simp
  have e0 : ∀ γ : Fin 1 → (Fin h → ℤ_[p]) → CC, Lin io γ → br γ 0 = 1 := fun γ hγ => by
    rw [← expSeries_zero_eq_one]
    exact congrArg ex (funext fun i => additiveForm_apply_zero (beta_add_of_lin io hγ) i)
  exact ⟨{0}, fun _ => (st_W y0)⁻¹, fun _ => (st_W y1)⁻¹, by simp [e0 β hl, hy0], by simp [e0 β1 l1, hy1],
    fun _ _ => ⟨a2, c4⟩⟩

end
end AbsoluteGrothendieck.DiscClassDeformation.ExistsDiscData
