import Gln.GaussianModel.FormsAsCovers.Boundary.Leaf.GaussianSums

noncomputable section

namespace FormsAsCovers.Boundary.Leaf

open Real Set MeasureTheory Grand Grand.𝔸 FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch
open scoped SchwartzMap ComplexConjugate

theorem integral_bell {l : ℝ} (pl : 0 < l) (v p : ℂ) : ∫ ζ : ℂ, exp (-π * ‖ζ‖ ^ 2) * exp (-π * (l * ‖v + ζ * p‖ ^ 2)) =
    (1 + l * ‖p‖ ^ 2)⁻¹ * exp (-π * (l * ‖v‖ ^ 2 / (1 + l * ‖p‖ ^ 2))) := by
  have pX : 0 < 1 + l * ‖p‖ ^ 2 := by positivity
  have (ζ : ℂ) : exp (-π * ‖ζ‖ ^ 2) * exp (-π * (l * ‖v + ζ * p‖ ^ 2)) =
      exp (-(π * (1 + l * ‖p‖ ^ 2)) * ‖ζ + (l / (1 + l * ‖p‖ ^ 2)) • (v * conj p)‖ ^ 2) * exp (-π * (l * ‖v‖ ^ 2 / (1 + l * ‖p‖ ^ 2))) := by
    rw [← exp_add, ← exp_add]; congr 1
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, smul_eq_mul, ← sq] at pX ⊢
    field_simp; ring
  rw [funext this, integral_mul_const, integral_add_right_eq_self (fun ζ : ℂ => exp (-(π * (1 + l * ‖p‖ ^ 2)) * ‖ζ‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  congr 1; simp [div_mul_cancel_left₀]

variable {n : ℕ} {K : Complexify n 1} {b : BlurredBall n n} {x : Point 1} {F : 𝓢(Euc (Fin n), ℝ)} {μ : ℝ}

theorem hasSum_cell (h : Represents K b.toBallForms x) {f : ℂ → ℝ} (cont : Continuous f) (hF : ∀ v, F v = f (K.e v 0)) :
    HasSum (fun t : Atom 1 => exp (-π * ‖x.2.2 0 * t 0‖ ^ 2) * ∫ ζ : ℂ, exp (-π * ‖ζ‖ ^ 2) * f (x.1 0 0 * t 0 + ζ * x.2.1 0))
      (∫ y, Test.cell F 0 1 y ∂b.measure) := by
  classical
  have inj : Function.Injective fun (t : Atom 1) i => (K.f.symm t i : ℚ) := fun _ _ e => K.f.symm.injective (by simpa only [funext_iff, Int.cast_inj] using e)
  refine ((inj.hasSum_iff fun t no => ?_).2 (b.hasSum_integral (Test.cell F 0 1))).congr_fun fun t => ?_
  · refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => (Test.cell_apply _ _ one_ne_zero _).trans (ite_eq_right fun m => no ?_)))
    obtain ⟨a, rfl⟩ := b.fin_mem_lattice.1 (sub_zero (b.fin t) ▸ m)
    exact ⟨K.f a, by simp⟩
  simp only [Function.comp_apply, BallForms.m, Rat.cast_intCast, h.quad, K.comm]
  congr 1
  · simp [atomVec, dotProduct]
  refine (h.integral_blur (F := fun w => f (x.1 0 0 * t 0 + w 0)) (by fun_prop)).symm.trans
    (integral_congr_ae (.of_forall fun v => .symm ((Test.cell_apply _ _ one_ne_zero _).trans ((ite_eq_left ?_).trans ?_))))
  · rw [sub_zero]; exact b.fin_mem_lattice.2 ⟨K.f.symm t, by simp⟩
  rw [hF]; refine congrArg f ?_
  simp only [real_vec, BallForms.pos_apply, WithLp.ofLp_add, map_add, h.pos, K.comm]
  simp [Matrix.mulVec, dotProduct, atomVec]

theorem integral_seed (h : Represents K b.toBallForms x) (pμ : 0 < μ) (hF : ∀ v, F v = radial (μ * ‖K.e v 0‖ ^ 2)) (ne : x.2.2 0 ≠ 0) :
    ∫ y, Test.cell F 0 1 y ∂b.measure = mass (μ * (‖x.1 0 0‖ ^ 2 + ‖x.2.1 0 * x.2.2 0‖ ^ 2)) (‖x.2.2 0‖ ^ 2) (μ * ‖x.2.1 0‖ ^ 2) := by
  have one {l : ℝ} (pl : 0 < l) : HasSum (fun t : Atom 1 => exp (-π * ‖x.2.2 0 * t 0‖ ^ 2) *
      ∫ ζ : ℂ, exp (-π * ‖ζ‖ ^ 2) * exp (-π * (l * ‖x.1 0 0 * t 0 + ζ * x.2.1 0‖ ^ 2)))
      (bell (1 + l * ‖x.2.1 0‖ ^ 2) (‖x.2.2 0‖ ^ 2 + l * (‖x.1 0 0‖ ^ 2 + ‖x.2.1 0 * x.2.2 0‖ ^ 2))) :=
    ((hasSum_jacobi (by positivity)).mul_left _).congr_fun fun t => by
      rw [integral_bell pl, mul_left_comm, ← exp_add]; congr 2
      simp only [norm_mul]; field_simp; ring
  have int {l : ℝ} (pl : 0 < l) (v p : ℂ) : Integrable fun ζ : ℂ => exp (-π * ‖ζ‖ ^ 2) * exp (-π * (l * ‖v + ζ * p‖ ^ 2)) :=
    .of_integral_ne_zero (by rw [integral_bell pl]; positivity)
  have p₁ : 0 < 4⁻¹ * μ := by positivity
  have p₂ : 0 < 4 * μ := by positivity
  refine ((hasSum_cell h (f := fun w => radial (μ * ‖w‖ ^ 2)) (by unfold radial; fun_prop) hF).unique
    ((((one p₁).add ((one p₂).mul_left 4)).sub ((one pμ).mul_left 5)).congr_fun fun t => ?_)).trans (by simp only [mass, mul_assoc])
  rw [mul_left_comm (4 : ℝ) (exp _), mul_left_comm (5 : ℝ), ← mul_add, ← mul_sub, ← integral_const_mul (4 : ℝ), ← integral_const_mul (5 : ℝ),
    ← integral_add (int p₁ _ _) ((int p₂ _ _).const_mul 4), ← integral_sub ((int p₁ _ _).fun_add ((int p₂ _ _).const_mul 4)) ((int pμ _ _).const_mul 5)]
  congr with ζ
  simp only [radial, mul_assoc]; ring

theorem exists_le_unit (pμ : 0 < μ) (hF : ∀ v, F v = radial (μ * ‖K.e v 0‖ ^ 2)) (zero : ∫ v, F v = 0) (R : ℝ) :
    ∃ C, ∀ {c : Chain n} {b : BlurredBall n n} {x}, c.IsSmoothedChain b → Represents K b.toBallForms x → c.z ≤ R * c.mirror.z → c.mirror.z ≤ R * c.z →
      c.z * -log ‖x.2.1 0 * x.2.2 0‖ ≤ C * (max (c.G (Test.cell F 0 1)) 0 + c.z) := by
  obtain l | pR := le_or_gt R 0
  · exact ⟨0, fun {c _ _} hb _ h => (hb.z_pos.not_ge (h.trans (mul_nonpos_of_nonpos_of_nonneg l c.mirror.z_nonneg))).elim⟩
  obtain ⟨m, pm, C, low⟩ := exists_le_mass (R := max (μ * R) (R / μ)) (by positivity)
  refine ⟨max 1 (2 * C + m * log μ / 2) / m, fun {c b x} hb h lo hi => ?_⟩
  have z := hb.z_pos
  have z' := pos_of_mul_pos_right (z.trans_le lo) pR.le
  have pp : 0 < ‖x.2.1 0‖ := by simpa [funext_iff] using (h.tame hb).p_ne
  have pa : 0 < ‖x.2.2 0‖ := by simpa [alphaAt, atomVec, dotProduct] using (h.tame hb).alpha_ne 1 one_ne_zero
  have length : ‖x.1 0 0‖ ^ 2 + ‖x.2.1 0 * x.2.2 0‖ ^ 2 = c.z / c.mirror.z := by
    simp [← h.length hb, detAt, detSigma, ← Complex.sq_norm, dotProduct, mul_comm]
  obtain ⟨r₁, e₁⟩ : ∃ r, r = c.z / 2 * log (‖x.2.2 0‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨r₂, e₂⟩ : ∃ r, r = -(c.z / 2 * log (μ * ‖x.2.1 0‖ ^ 2)) := ⟨_, rfl⟩
  have mem : μ * (c.z / c.mirror.z) ∈ Icc (max (μ * R) (R / μ))⁻¹ (max (μ * R) (R / μ)) :=
    ⟨(inv_anti₀ (by positivity) (le_max_right ..)).trans (by field_simp; linarith), le_max_of_le_left (by field_simp; linarith)⟩
  have key (r : ℝ) : (Icc r₁ r₂).indicator (fun _ => m) r ≤
      c.mass 1 r (Test.cell F 0 1) + C * exp (-|r - r₁| / (c.z / 2)) + C * exp (-|r - r₂| / (c.z / 2)) := by
    have a : exp ((r₁ - r) / (c.z / 2)) = (exp (-(r / c.z)) * ‖x.2.2 0‖) ^ 2 := by
      rw [mul_pow, ← exp_log (pow_pos pa 2), ← exp_nat_mul, ← exp_add, e₁]; congr 1; push_cast; field_simp; ring
    have s : exp ((r - r₂) / (c.z / 2)) = μ * (exp (r / c.z) * ‖x.2.1 0‖) ^ 2 := by
      rw [mul_pow, mul_left_comm, ← exp_log (mul_pos pμ (pow_pos pp 2)), ← exp_nat_mul, ← exp_add, e₂]; congr 1; push_cast; field_simp; ring
    have e : exp (r / c.z) * ‖x.2.1 0‖ * (exp (-(r / c.z)) * ‖x.2.2 0‖) = ‖x.2.1 0 * x.2.2 0‖ := by rw [norm_mul, exp_neg]; field_simp
    have := low _ mem ((r₁ - r) / (c.z / 2)) ((r - r₂) / (c.z / 2)) (le_trans (by
      rw [a, s, ← length, ← e]; linarith [mul_nonneg pμ.le (sq_nonneg ‖x.1 0 0‖)]) mem.2)
    rw [c.mass_apply, hb.measure_eq, integral_seed (b := b.flow (r / c.z)) (h.flow (r / c.z)) pμ hF (by simpa [rescale] using pa)]
    simp only [rescale, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, norm_eq_abs, abs_exp]
    rw [e, length, ← a, ← s]
    simpa only [abs_div, abs_of_pos (half_pos z), abs_sub_comm r₁, neg_div, div_le_iff₀ (half_pos z), zero_mul, sub_nonpos, indicator_apply, mem_Icc] using this
  have T := (Entry.hasTotal_mass c 1 (φ := Test.cell F 0 1) (by simp [Test.integral_cell, zero])).add ((Entry.hasTotal_peak (half_pos z) r₁).mul C)
  have := (Entry.hasTotal_integral ((integrableOn_const (C := m) (measure_Icc_lt_top (a := r₁) (b := r₂)).ne).integrable_indicator measurableSet_Icc)).le_peak
    (T.congr (fun _ => rfl) (by simp [Test.cell_apply, hF, radial]; norm_num) rfl) (half_pos z) key
  rw [integral_indicator_const _ measurableSet_Icc, volume_real_Icc, hb.tailPart_eq_zero, LinearMap.zero_apply, smul_eq_mul] at this
  have e : c.z * -log ‖x.2.1 0 * x.2.2 0‖ = r₂ - r₁ + c.z / 2 * log μ := by
    simp (disch := positivity) only [e₁, e₂, norm_mul, log_mul, log_pow]; push_cast; ring
  rw [e, div_mul_eq_mul_div _ m, le_div_iff₀ pm]
  linarith [mul_le_mul_of_nonneg_right (le_max_left (r₂ - r₁) 0) pm.le, le_max_left (c.G (Test.cell F 0 1)) 0,
    mul_le_mul_of_nonneg_right (le_max_left 1 (2 * C + m * log μ / 2)) (le_max_right (c.G (Test.cell F 0 1)) 0),
    mul_le_mul_of_nonneg_right (le_max_right 1 (2 * C + m * log μ / 2)) z.le]

end FormsAsCovers.Boundary.Leaf
