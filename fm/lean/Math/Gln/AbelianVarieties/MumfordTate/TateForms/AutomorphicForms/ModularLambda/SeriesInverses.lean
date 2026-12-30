import Gln.AbelianVarieties.MumfordTate.TateForms.AutomorphicForms.ModularLambda.SeriesTails

open Matrix Topology Filter Complex
open UpperHalfPlane hiding I
open PowerSeries hiding exp sin cos
open scoped MatrixGroups Real
noncomputable section
namespace MumfordTateTateForms.Q.Le
open MumfordTateTateForms.V (UniversalCover₂)
variable {K : IntermediateField ℚ ℂ} {n : ℕ}

theorem series_eq_zero_of_values_zero {p : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r) (a : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → At p z 0) : p = 0 := by
  set r0 := r / 2 with hr0
  have r0p : 0 < r0 := by positivity
  have r0r : r0 < r := by linarith
  have hs : Summable fun j => ‖coeff j p‖ * r0 ^ j := by
    have := summable_norm_of_series_converges_at (a (r0 : ℂ) (by exact_mod_cast r0p.ne') (by simpa [abs_of_pos r0p] using r0r))
    refine this.congr fun j => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0p]
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    let A : ℂ⟦X⟧ := .mk fun m => coeff (m + n) p
    have hsA : Summable fun j => ‖coeff j A‖ * r0 ^ j := by
      have := (summable_nat_add_iff n).2 hs
      refine (this.div_const (r0 ^ n)).congr fun j => ?_
      simp only [A, coeff_mk, pow_add]; field_simp
    have hA : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → At A z 0 := by
      intro z hz hzr
      have h := (hasSum_nat_add_iff' n).2 (a z hz hzr)
      have e0 : ∑ i ∈ Finset.range n, coeff i p * z ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.1 hi)]; simp
      rw [e0, sub_zero] at h
      have := h.div_const (z ^ n)
      rw [zero_div] at this
      unfold At
      convert this using 1
      funext j
      simp only [A, coeff_mk, pow_add]
      field_simp
    set T := ∑' j, ‖coeff (j + 1) A‖ * r0 ^ j
    have hT : 0 ≤ T := tsum_nonneg fun j => by positivity
    have key : ∀ ε : ℝ, 0 < ε → ε ≤ r0 → ‖coeff n p‖ ≤ ε * T := by
      intro ε hε hεr
      have := power_series_tail_estimate hsA (q := (ε : ℂ)) (by simp [abs_of_pos hε, hεr])
        (hA _ (by exact_mod_cast hε.ne') (by simp [abs_of_pos hε]; linarith))
      have e : constantCoeff A = coeff n p := by
        rw [← coeff_zero_eq_constantCoeff_apply]; simp [A]
      rw [e, zero_sub, norm_neg] at this
      simpa [abs_of_pos hε] using this
    rw [map_zero]
    by_contra hne
    have hc : 0 < ‖coeff n p‖ := norm_pos_iff.2 hne
    have hε : 0 < min r0 (‖coeff n p‖ / (2 * (T + 1))) := lt_min r0p (by positivity)
    have h1 := key _ hε (min_le_left _ _)
    have h2 : min r0 (‖coeff n p‖ / (2 * (T + 1))) * T < ‖coeff n p‖ := by
      calc min r0 (‖coeff n p‖ / (2 * (T + 1))) * T ≤ ‖coeff n p‖ / (2 * (T + 1)) * T :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hT
        _ < ‖coeff n p‖ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith

theorem series_value_one (z : ℂ) : At 1 z 1 := by
  have := hasSum_single (f := fun j => coeff j (1 : ℂ⟦X⟧) * z ^ j) 0 (fun j hj => by simp [coeff_one, hj])
  simpa [At] using this

theorem series_value_sub {A B : ℂ⟦X⟧} {z a b : ℂ} (hA : At A z a) (hB : At B z b) : At (A - B) z (a - b) := by
  simpa [At, sub_mul] using hA.sub hB

theorem log_div_pi_mul_I_im_pos_and_exp {t : ℂ} (t0 : t ≠ 0) (ht : ‖t‖ < 1) :
    0 < (log t / (π * I)).im ∧ exp (π * I * (log t / (π * I)) / ((1 : ℕ) : ℂ)) = t := by
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  refine ⟨?_, ?_⟩
  · rw [im_div_pi_mul_I, Complex.log_re]
    exact div_pos (by linarith [Real.log_neg (norm_pos_iff.2 t0) ht]) Real.pi_pos
  · have e : π * I * (log t / (π * I)) = log t := by field_simp
    rw [Nat.cast_one, div_one, e, Complex.exp_log t0]

theorem series_value_invOfUnit {p : ℤ⟦X⟧} (hR : Rad (zs p)) (h1 : constantCoeff p = 1)
    (hne : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → ∑' j, coeff j (zs p) * q ^ j ≠ 0) :
    ∀ q : ℂ, ‖q‖ < 1 → At (zs (invOfUnit p 1)) q (∑' j, coeff j (zs p) * q ^ j)⁻¹ := by
  set f : ℂ → ℂ := fun w => ∑' j, coeff j (zs p) * w ^ j with hf
  have hsf : ∀ w : ℂ, ‖w‖ < 1 → At (zs p) w (f w) := fun w hw => (hR w hw).hasSum
  have hc : constantCoeff (zs p) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [coeff_map, h1]
  have f0 : f 0 = 1 := by
    have := power_series_tail_estimate (summable_of_radius_one hR le_rfl zero_lt_one) (q := 0) (by simp) (hsf 0 (by simp))
    rw [hc] at this
    simpa [sub_eq_zero] using this
  have fne : ∀ w : ℂ, ‖w‖ < 1 → f w ≠ 0 := fun w hw => by
    by_cases w0 : w = 0
    · rw [w0, f0]; exact one_ne_zero
    · exact hne w w0 hw
  have fd : ∀ w : ℂ, ‖w‖ < 1 → DifferentiableAt ℂ f w := by
    intro w hw
    have hR0 : 0 ≤ (‖w‖ + 1) / 2 := by positivity
    have hR1 : (‖w‖ + 1) / 2 < 1 := by linarith
    have hwR : w ∈ Metric.ball (0 : ℂ) ((‖w‖ + 1) / 2) := by simp; linarith
    have hd := differentiableOn_tsum_of_summable_norm (summable_of_radius_one hR hR0 hR1)
      (F := fun j v => coeff j (zs p) * v ^ j) (U := Metric.ball (0 : ℂ) ((‖w‖ + 1) / 2))
      (fun j => ((differentiable_const _).mul (differentiable_pow j)).differentiableOn) Metric.isOpen_ball
      (fun j v hv => by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by rw [Metric.mem_ball, dist_zero_right] at hv; exact le_of_lt hv) j)
          (norm_nonneg _))
    exact (hd w hwR).differentiableAt (Metric.isOpen_ball.mem_nhds hwR)
  have hp' : zs p * zs (invOfUnit p 1) = 1 := by
    rw [← map_mul, mul_invOfUnit p 1 (by simp [h1]), map_one]
  intro q hq
  let R' : NNReal := ⟨(‖q‖ + 1) / 2, by positivity⟩
  have hR'1 : (R' : ℝ) < 1 := by show (‖q‖ + 1) / 2 < 1; linarith
  have hqR' : ‖q‖ < R' := by show ‖q‖ < (‖q‖ + 1) / 2; linarith
  have hR'0 : 0 < R' := by
    have : (0 : ℝ) < R' := by show (0 : ℝ) < (‖q‖ + 1) / 2; positivity
    exact_mod_cast this
  have gd : DifferentiableOn ℂ (fun w => (f w)⁻¹) (Metric.closedBall 0 R') := fun w hw => by
    have hw1 : ‖w‖ < 1 := lt_of_le_of_lt (by simpa using hw) hR'1
    exact ((fd w hw1).inv (fne w hw1)).differentiableWithinAt
  have hP := gd.hasFPowerSeriesOnBall hR'0
  let B : ℂ⟦X⟧ := .mk fun n => (cauchyPowerSeries (fun w => (f w)⁻¹) 0 R').coeff n
  have hB : ∀ w : ℂ, ‖w‖ < R' → At B w (f w)⁻¹ := by
    intro w hw
    have := hP.hasSum (y := w) (by rw [Metric.mem_eball, edist_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, dist_zero_right]; exact hw)
    simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at this
    unfold At
    convert this using 2 with n
    simp [B, mul_comm]
  have hBeq : B = zs (invOfUnit p 1) := by
    have e0 : zs p * B - 1 = 0 := by
      refine series_eq_zero_of_values_zero (r := R') (by exact_mod_cast hR'0) fun z hz hzr => ?_
      have hz1 : ‖z‖ < 1 := hzr.trans hR'1
      have k := series_value_cauchy_product (hsf z hz1) (hB z hzr)
      rw [mul_inv_cancel₀ (fne z hz1)] at k
      simpa using series_value_sub k (series_value_one z)
    have e : zs p * B = 1 := sub_eq_zero.1 e0
    calc B = (zs (invOfUnit p 1) * zs p) * B := by rw [mul_comm (zs (invOfUnit p 1)), hp', one_mul]
      _ = zs (invOfUnit p 1) * (zs p * B) := mul_assoc _ _ _
      _ = zs (invOfUnit p 1) := by rw [e, mul_one]
  rw [← hBeq]; exact hB q hqR'

end MumfordTateTateForms.Q.Le
