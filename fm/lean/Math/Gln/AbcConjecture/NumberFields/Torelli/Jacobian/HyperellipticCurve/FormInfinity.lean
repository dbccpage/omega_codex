import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.ChartForm
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve.ChartInfinity

noncomputable section

namespace AbcNumberFields.Torelli.Abel.FormInfinity

open Complex Set Filter Topology OnePoint AbcNumberFields.Torelli.Abel.OddHyperelliptic AbcNumberFields.Torelli.Abel.ChartForm
  AbcNumberFields.Torelli.Abel.ChartInfinity

variable {g : ℕ}

theorem norm_lt_one_of_mem_target {s : ℂ} (hs : s ∈ (chartInfinity g).target) : ‖s‖ < 1 := by
  have : ‖s‖ < 1 / 2 := by simpa [chartInfinity_target] using hs
  linarith

theorem hasForm_chartInfinity (hg : 1 ≤ g) :
    HasForm (chartInfinity g) (fun s => -2 * s ^ (2 * g - 2) / rootAtZero g s) where
  analyticAt z hz := by
    have h1 := norm_lt_one_of_mem_target hz
    exact (analyticAt_const.mul (analyticAt_id.pow _)).div (analyticAt_rootAtZero h1)
      (rootAtZero_ne_zero h1)
  eq_deriv z hz hinf _ := by
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hinf (by rw [chartInfinity_symm_apply, inverse_zero])
    have h1 := norm_lt_one_of_mem_target hz
    have hR := rootAtZero_ne_zero (g := g) h1
    have hev : (fun v => coordX ((chartInfinity g).symm v)) =ᶠ[𝓝 z] fun v => (v⁻¹) ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with v hv
      exact coordX_symm hv
    have hd : HasDerivAt (fun v : ℂ => (v⁻¹) ^ 2) ((2 : ℕ) * (z⁻¹) ^ (2 - 1) * (-(z ^ 2)⁻¹)) z :=
      (hasDerivAt_inv hz0).pow 2
    rw [hev.deriv_eq, hd.deriv, coordY_symm hz0]
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    have hk : 2 * (k + 1) - 2 = 2 * k := by omega
    rw [hk]
    simp only [inv_pow, Nat.cast_ofNat]
    field_simp
    ring

theorem meromorphicOrderAt_form_infinity (hg : 1 ≤ g) :
    meromorphicOrderAt (fun s => -2 * s ^ (2 * g - 2) / rootAtZero g s) 0 = ((2 * g - 2 : ℕ) : ℤ) := by
  have h0 : (0 : ℂ) ∈ (chartInfinity g).target := by simp [chartInfinity_target]
  have ha := (hasForm_chartInfinity hg).analyticAt 0 h0
  rw [meromorphicOrderAt_eq_int_iff ha.meromorphicAt]
  have h1 : ‖(0 : ℂ)‖ < 1 := by simp
  refine ⟨fun s => -2 / rootAtZero g s, analyticAt_const.div (analyticAt_rootAtZero h1)
    (rootAtZero_ne_zero h1), ?_, Eventually.of_forall fun s => ?_⟩
  · show -2 / rootAtZero g 0 ≠ 0
    rw [rootAtZero_zero]; norm_num
  · simp only [sub_zero, zpow_natCast, smul_eq_mul]
    ring

theorem form_infinity_ne_zero {s : ℂ} (hs : s ∈ (chartInfinity g).target) (h0 : s ≠ 0) :
    -2 * s ^ (2 * g - 2) / rootAtZero g s ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h0)) (rootAtZero_ne_zero (norm_lt_one_of_mem_target hs))

end AbcNumberFields.Torelli.Abel.FormInfinity
