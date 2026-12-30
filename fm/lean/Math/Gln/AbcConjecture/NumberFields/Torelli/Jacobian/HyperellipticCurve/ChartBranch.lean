import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.Sector
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.Compactification

noncomputable section

namespace AbcNumberFields.Torelli.Abel.ChartBranch

open Complex Set Filter Topology OnePoint AbcNumberFields.Torelli.Abel.Sector AbcNumberFields.Torelli.Abel.OddHyperelliptic

variable {g : ℕ} {r : ℂ}

def branchX (g : ℕ) (r y : ℂ) : ℂ := r * (1 + y ^ 2) ^ (((2 * g + 1 : ℕ) : ℂ)⁻¹)

theorem branchX_pow (hr : r ^ (2 * g + 1) = 1) (y : ℂ) : branchX g r y ^ (2 * g + 1) = 1 + y ^ 2 := by
  rw [branchX, mul_pow, hr, one_mul, pow_root (by omega)]

theorem branchX_mem (hr : r ^ (2 * g + 1) = 1) (y : ℂ) : y ^ 2 = branchX g r y ^ (2 * g + 1) - 1 := by
  rw [branchX_pow hr]; ring

theorem ne_zero_of_pow_eq_one (hr : r ^ (2 * g + 1) = 1) : r ≠ 0 := by
  rintro rfl; simp at hr

theorem one_add_sq_mem_slitPlane {y : ℂ} (hy : ‖y‖ < 1 / 2) : 1 + y ^ 2 ∈ slitPlane := by
  refine mem_slitPlane_iff.mpr (Or.inl ?_)
  have h1 : |(y ^ 2).re| ≤ ‖y ^ 2‖ := abs_re_le_norm _
  rw [norm_pow] at h1
  have h2 : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
  simp only [add_re, one_re]
  linarith [neg_abs_le (y ^ 2).re]

theorem coe_preimage_source (r : ℂ) :
    ((↑) : affine g → Points g) ⁻¹'
        {P : Points g | P ≠ ∞ ∧ ‖coordY P‖ < 1 / 2 ∧ coordX P / r ∈ sector (2 * g + 1)} =
      {p : affine g | ‖p.1.2‖ < 1 / 2 ∧ p.1.1 / r ∈ sector (2 * g + 1)} := by
  ext p
  exact ⟨fun h => h.2, fun h => ⟨coe_ne_infty p, h⟩⟩

def chartBranch (g : ℕ) (r : ℂ) (hr : r ^ (2 * g + 1) = 1) : OpenPartialHomeomorph (Points g) ℂ where
  toFun := coordY
  invFun y := point (branchX g r y) y (branchX_mem hr y)
  source := {P | P ≠ ∞ ∧ ‖coordY P‖ < 1 / 2 ∧ coordX P / r ∈ sector (2 * g + 1)}
  target := Metric.ball 0 (1 / 2)
  map_source' := fun P hP => by
    simpa only [Metric.mem_ball, dist_zero_right] using hP.2.1
  map_target' := fun y hy => by
    rw [Metric.mem_ball, dist_zero_right] at hy
    refine ⟨coe_ne_infty _, by rw [coordY_point]; exact hy, ?_⟩
    rw [coordX_point, branchX, mul_div_cancel_left₀ _ (ne_zero_of_pow_eq_one hr)]
    exact root_mem_sector (by omega) (one_add_sq_mem_slitPlane hy)
  left_inv' := fun P hP => by
    obtain ⟨hinf, -, hsec⟩ := hP
    obtain ⟨p, rfl⟩ := ne_infty_iff_exists.mp hinf
    rw [coordX_coe] at hsec
    rw [coordY_coe]
    refine ((coe_eq_point p _).mpr ⟨?_, rfl⟩).symm
    have hr0 := ne_zero_of_pow_eq_one hr
    have hpow : (p.1.1 / r) ^ (2 * g + 1) = 1 + p.1.2 ^ 2 := by
      rw [div_pow, hr, div_one, eq_of_coord p]; ring
    have := root_pow (by omega) hsec
    rw [hpow] at this
    rw [branchX, this, mul_div_cancel₀ _ hr0]
  right_inv' := fun _ _ => rfl
  open_source := by
    rw [isOpen_iff_of_notMem (fun h => h.1 rfl), coe_preimage_source]
    exact (isOpen_lt (continuous_norm.comp OddHyperelliptic.continuous_snd) continuous_const).inter
      ((isOpen_sector _).preimage (OddHyperelliptic.continuous_fst.div_const r))
  open_target := Metric.isOpen_ball
  continuousOn_toFun := fun P hP => by
    obtain ⟨p, rfl⟩ := ne_infty_iff_exists.mp hP.1
    exact (continuousAt_coe.mpr OddHyperelliptic.continuous_snd.continuousAt).continuousWithinAt
  continuousOn_invFun := fun y hy => by
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hX : ContinuousAt (branchX g r) y :=
      continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.pow 2)).cpow continuousAt_const
        (one_add_sq_mem_slitPlane hy))
    have hsub : ContinuousAt (fun y => (⟨(branchX g r y, y), branchX_mem hr y⟩ : affine g)) y :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hX.prodMk continuousAt_id)
    exact (continuous_coe.continuousAt.comp hsub).continuousWithinAt

theorem chartBranch_apply (hr : r ^ (2 * g + 1) = 1) (P : Points g) : chartBranch g r hr P = coordY P := rfl

theorem chartBranch_symm_apply (hr : r ^ (2 * g + 1) = 1) (y : ℂ) :
    (chartBranch g r hr).symm y = point (branchX g r y) y (branchX_mem hr y) := rfl

theorem chartBranch_target (hr : r ^ (2 * g + 1) = 1) : (chartBranch g r hr).target = Metric.ball 0 (1 / 2) := rfl

theorem chartBranch_source (hr : r ^ (2 * g + 1) = 1) : (chartBranch g r hr).source =
    {P | P ≠ ∞ ∧ ‖coordY P‖ < 1 / 2 ∧ coordX P / r ∈ sector (2 * g + 1)} := rfl

theorem center_mem_source (hr : r ^ (2 * g + 1) = 1) (h0 : (0 : ℂ) ^ 2 = r ^ (2 * g + 1) - 1) :
    point r 0 h0 ∈ (chartBranch g r hr).source := by
  refine ⟨coe_ne_infty _, by rw [coordY_point]; norm_num, ?_⟩
  rw [coordX_point, div_self (ne_zero_of_pow_eq_one hr)]
  exact ⟨one_mem_slitPlane, by simpa using div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 * g + 1)⟩

theorem analyticAt_coordX_symm (hr : r ^ (2 * g + 1) = 1) {z : ℂ} (hz : z ∈ (chartBranch g r hr).target) :
    AnalyticAt ℂ (coordX ∘ (chartBranch g r hr).symm) z := by
  rw [chartBranch_target, Metric.mem_ball, dist_zero_right] at hz
  exact analyticAt_const.mul ((analyticAt_const.add (analyticAt_id.pow 2)).cpow analyticAt_const
    (one_add_sq_mem_slitPlane hz))

theorem analyticAt_coordY_symm (hr : r ^ (2 * g + 1) = 1) (z : ℂ) :
    AnalyticAt ℂ (coordY ∘ (chartBranch g r hr).symm) z := analyticAt_id

theorem coordX_symm_pow (hr : r ^ (2 * g + 1) = 1) (z : ℂ) :
    (coordX ((chartBranch g r hr).symm z)) ^ (2 * g + 1) = 1 + z ^ 2 := branchX_pow hr z

theorem coordX_symm_ne_zero (hr : r ^ (2 * g + 1) = 1) {z : ℂ} (hz : z ∈ (chartBranch g r hr).target) :
    coordX ((chartBranch g r hr).symm z) ≠ 0 := by
  rw [chartBranch_target, Metric.mem_ball, dist_zero_right] at hz
  intro h
  have := coordX_symm_pow hr z
  rw [h, zero_pow (by omega)] at this
  exact slitPlane_ne_zero (one_add_sq_mem_slitPlane hz) this.symm

theorem eq_center_of_coordY_eq_zero (hr : r ^ (2 * g + 1) = 1) (h0 : (0 : ℂ) ^ 2 = r ^ (2 * g + 1) - 1)
    {P : Points g} (hP : P ∈ (chartBranch g r hr).source) (hy : coordY P = 0) : P = point r 0 h0 := by
  have := (chartBranch g r hr).left_inv hP
  rw [chartBranch_apply, hy, chartBranch_symm_apply] at this
  rw [← this]
  simp only [point, OnePoint.coe_eq_coe, Subtype.ext_iff, Prod.ext_iff]
  simp [branchX]

end AbcNumberFields.Torelli.Abel.ChartBranch
