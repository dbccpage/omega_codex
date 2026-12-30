import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.CuspidalRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
section
open Complex MeasureTheory intervalIntegral
open scoped ComplexConjugate Real
noncomputable section
namespace ArchimedeanWeilGroup.HolomorphicQuotientFourier
theorem core (α β : ℂ) (hab : ‖β‖ < ‖α‖) (p q k : ℕ) (hq : q = p + k + 1) (M : ℤ) (hM : M ≤ k) :
    ∫ θ in (0 : ℝ)..2 * π, (α * exp (θ * I) + β * exp (-(θ * I))) ^ p /
      (conj α * exp (-(θ * I)) + conj β * exp (θ * I)) ^ q * exp (-(M * θ * I)) = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = k - M := ⟨(k - M).toNat, Int.toNat_of_nonneg (by omega)⟩
  let G : ℂ → ℂ := fun z => z ^ N * (α * z ^ 2 + β) ^ p / (conj α + conj β * z ^ 2) ^ q
  have den : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, conj α + conj β * z ^ 2 ≠ 0 := fun z hz e => by
    have h1 : ‖z‖ ≤ 1 := by simpa using hz
    have h2 : ‖conj α‖ = ‖conj β * z ^ 2‖ := by rw [eq_neg_of_add_eq_zero_left e, norm_neg]
    rw [norm_mul, norm_pow, RCLike.norm_conj, RCLike.norm_conj] at h2
    have h3 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
    nlinarith [norm_nonneg β]
  have dG : DifferentiableOn ℂ G (Metric.closedBall 0 1) := by
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz => pow_ne_zero _ (den z hz)
  have h0 : (∮ z in C(0, 1), G z) = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one Set.countable_empty dG.continuousOn
      fun z hz => (dG.differentiableAt (Metric.closedBall_mem_nhds_of_mem (by simpa using hz.1)))
  rw [circleIntegral] at h0
  have key : ∀ θ : ℝ, deriv (circleMap 0 1) θ • G (circleMap 0 1 θ) = I * ((α * exp (θ * I) + β * exp (-(θ * I))) ^ p /
      (conj α * exp (-(θ * I)) + conj β * exp (θ * I)) ^ q * exp (-(M * θ * I))) := fun θ => by
    have hz : exp (θ * I) ≠ 0 := exp_ne_zero _
    have e1 : exp (-(θ * I)) = (exp (θ * I))⁻¹ := exp_neg _
    have e2 : exp (-(M * θ * I)) = exp (θ * I) ^ (N : ℤ) / exp (θ * I) ^ (k : ℤ) := by
      rw [← zpow_sub₀ hz, hN, ← exp_int_mul]; congr 1; push_cast; ring
    simp only [deriv_circleMap, circleMap_zero, ofReal_one, one_mul, smul_eq_mul, G, e1, e2, zpow_natCast]
    generalize exp (θ * I) = z at hz
    have a1 : α * z ^ 2 + β = z * (α * z + β * z⁻¹) := by field_simp
    have a2 : conj α + conj β * z ^ 2 = z * (conj α * z⁻¹ + conj β * z) := by field_simp
    rw [a1, a2, mul_pow, mul_pow, hq]
    generalize α * z + β * z⁻¹ = W
    generalize conj α * z⁻¹ + conj β * z = Y
    simp only [div_eq_mul_inv, mul_inv, pow_add, pow_one, pow_succ]
    field_simp
  simp only [key, intervalIntegral.integral_const_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left I_ne_zero
end ArchimedeanWeilGroup.HolomorphicQuotientFourier
end
end
section
open Complex MeasureTheory intervalIntegral Matrix
open scoped ComplexConjugate Real
noncomputable section
namespace ArchimedeanWeilGroup.DiscreteSeriesFourierRotation
open AutomorphicRepresentationsGL (chR)
abbrev G2 := GL (Fin 2) ℝ
def rG (θ : ℝ) : G2 := ⟨!![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ], !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ],
  by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [Real.sin_sq_add_cos_sq θ],
  by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [Real.sin_sq_add_cos_sq θ]⟩
theorem det_rG_eq_one (θ : ℝ) : (rG θ).val.det = 1 := by
  simp [rG, Matrix.det_fin_two]; nlinarith [Real.sin_sq_add_cos_sq θ]
def wv (μ : G2) : ℂ := ⟨μ.val 1 1, -μ.val 1 0⟩
theorem bottomRowComplex_ne_zero (μ : G2) : wv μ ≠ 0 := fun e => by
  have h1 : μ.val 1 1 = 0 := congrArg Complex.re e
  have h2 : μ.val 1 0 = 0 := by simpa [wv] using congrArg Complex.im e
  exact μ.det_ne_zero (by rw [Matrix.det_fin_two, h1, h2]; simp)
theorem exists_iwasawa_decomposition_gl_two (μ : G2) : ∃ b : G2, b.val.BlockTriangular id ∧ μ = b * rG (arg (wv μ)) ∧ b.val 1 1 = ‖wv μ‖ ∧
    b.val 0 0 = μ.val.det / ‖wv μ‖ := by
  have hw := bottomRowComplex_ne_zero μ
  have hρ : 0 < ‖wv μ‖ := norm_pos_iff.2 hw
  have c1 : Real.cos (arg (wv μ)) = μ.val 1 1 / ‖wv μ‖ := Complex.cos_arg hw
  have c2 : Real.sin (arg (wv μ)) = -μ.val 1 0 / ‖wv μ‖ := Complex.sin_arg (wv μ)
  have hs : ‖wv μ‖ ^ 2 = μ.val 1 1 ^ 2 + μ.val 1 0 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [wv]; ring
  set ρ := ‖wv μ‖ with hρd
  set ψ := arg (wv μ) with hψ
  let b : G2 := μ * (rG ψ)⁻¹
  have bv : ∀ i j, b.val i j = μ.val i 0 * (rG ψ)⁻¹.val 0 j + μ.val i 1 * (rG ψ)⁻¹.val 1 j := fun i j => by
    simp [b, Matrix.mul_apply, Fin.sum_univ_two]
  have iv : (rG ψ)⁻¹.val = !![Real.cos ψ, -Real.sin ψ; Real.sin ψ, Real.cos ψ] := rfl
  have b10 : b.val 1 0 = 0 := by
    rw [bv, iv]; simp; rw [c1, c2]; field_simp; ring
  have b11 : b.val 1 1 = ρ := by
    rw [bv, iv]; simp; rw [c1, c2]; field_simp; linear_combination -hs
  refine ⟨b, fun i j h => ?_, by simp [b], b11, ?_⟩
  · have : i = 1 ∧ j = 0 := by
      simp only [id] at h; revert h; fin_cases i <;> fin_cases j <;> simp
    rw [this.1, this.2, b10]
  · have d1 : b.val.det = μ.val.det := by
      have : b.val.det = μ.val.det * (rG ψ)⁻¹.val.det := by simp [b, Matrix.det_mul]
      rw [this, iv, Matrix.det_fin_two]; simp
      linear_combination (μ.val 0 0 * μ.val 1 1 - μ.val 0 1 * μ.val 1 0) * Real.sin_sq_add_cos_sq ψ
    rw [← d1, Matrix.det_fin_two, b10, b11]; field_simp; ring
theorem cp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) (k : ℕ) :
    ((a / b : ℝ) : ℂ) ^ (s + (k + 1)) * (b : ℂ) ^ s = (a : ℂ) ^ (s + (k + 1)) / (b : ℂ) ^ (k + 1) := by
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have e1 : ((a / b : ℝ) : ℂ) ^ (s + (k + 1)) = (a : ℂ) ^ (s + (k + 1)) * (((b⁻¹ : ℝ) : ℂ) ^ (s + (k + 1))) := by
    rw [div_eq_mul_inv, ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le (inv_nonneg.2 hb.le)]
  have e2 : ((b⁻¹ : ℝ) : ℂ) ^ (s + (k + 1)) = ((b : ℂ) ^ (s + (k + 1)))⁻¹ := by
    rw [ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hb.le]; exact Real.pi_pos.ne)]
  have e3 : (b : ℂ) ^ (s + (k + 1)) = (b : ℂ) ^ s * (b : ℂ) ^ (k + 1) := by
    rw [Complex.cpow_add _ _ hb0]; congr 1
    rw [← Complex.cpow_natCast]; push_cast; rfl
  have e4 : (b : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hb0]; exact exp_ne_zero _
  rw [e1, e2, e3]; field_simp
variable {h : G2 → ℂ} {e₁ e₂ : ℕ} {s : ℂ} {k p : ℕ} {A B : ℂ}
def cD (e : ℕ) (s : ℂ) (D : ℝ) : ℂ := ((SignType.sign D : ℝ) : ℂ) ^ e * ((|D| : ℝ) : ℂ) ^ s
theorem discrete_series_function_formula (hB : ∀ b g : G2, b.val.BlockTriangular id → h (b * g) = chR e₁ (s + (k + 1)) (b.val 0 0) * chR e₂ s (b.val 1 1) * h g)
    (hR : ∀ θ, h (rG θ) = A * exp (((2 * p + k + 1 : ℕ) : ℂ) * θ * I) + B * exp (-(((2 * p + k + 1 : ℕ) : ℂ) * θ * I))) (μ : G2) :
    h μ = cD e₁ (s + (k + 1)) μ.val.det * (A * (wv μ ^ p / conj (wv μ) ^ (p + k + 1)) + B * (conj (wv μ) ^ p / wv μ ^ (p + k + 1))) := by
  obtain ⟨b, hb, e, b1, b0⟩ := exists_iwasawa_decomposition_gl_two μ
  have hw := bottomRowComplex_ne_zero μ
  have hρ : 0 < ‖wv μ‖ := norm_pos_iff.2 hw
  have hD : 0 < |μ.val.det| := abs_pos.2 μ.det_ne_zero
  have hc : conj (wv μ) ≠ 0 := (map_ne_zero _).2 hw
  have hρc : ((‖wv μ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have ex : exp (arg (wv μ) * I) = wv μ / (‖wv μ‖ : ℝ) := by
    rw [eq_div_iff hρc, mul_comm]; exact Complex.norm_mul_exp_arg_mul_I _
  have ex' : exp (-(arg (wv μ) * I)) = conj (wv μ) / (‖wv μ‖ : ℝ) := by
    have : conj (exp (arg (wv μ) * I)) = exp (-(arg (wv μ) * I)) := by
      rw [← Complex.exp_conj]; simp
    rw [← this, ex, map_div₀, Complex.conj_ofReal]
  have sq : ((‖wv μ‖ : ℝ) : ℂ) ^ 2 = wv μ * conj (wv μ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have m1 : exp (((2 * p + k + 1 : ℕ) : ℂ) * (arg (wv μ) : ℝ) * I) = (wv μ / (‖wv μ‖ : ℝ)) ^ (2 * p + k + 1) := by
    rw [← ex, ← Complex.exp_nat_mul]; congr 1; ring
  have m2 : exp (-(((2 * p + k + 1 : ℕ) : ℂ) * (arg (wv μ) : ℝ) * I)) = (conj (wv μ) / (‖wv μ‖ : ℝ)) ^ (2 * p + k + 1) := by
    rw [← ex', ← Complex.exp_nat_mul]; congr 1; ring
  conv_lhs => rw [e]
  rw [hB _ _ hb, hR, m1, m2, b0, b1]
  have sg : ((SignType.sign (μ.val.det / ‖wv μ‖) : ℝ) : ℂ) = ((SignType.sign μ.val.det : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 hρ)]; simp
  have ab : |μ.val.det / ‖wv μ‖| = |μ.val.det| / ‖wv μ‖ := by rw [abs_div, abs_of_pos hρ]
  simp only [chR, sg, ab, sign_pos hρ, abs_of_pos hρ, cD]
  simp only [SignType.coe_one, ofReal_one, one_pow, one_mul]
  have c := cp hD hρ s k
  have key : ((‖wv μ‖ : ℝ) : ℂ) ^ (k + 1) * ((‖wv μ‖ : ℝ) : ℂ) ^ (2 * p + k + 1) = wv μ ^ (p + k + 1) * conj (wv μ) ^ (p + k + 1) := by
    rw [← pow_add, show k + 1 + (2 * p + k + 1) = 2 * (p + k + 1) by ring, pow_mul, sq, mul_pow]
  have t1 : (wv μ / (‖wv μ‖ : ℝ)) ^ (2 * p + k + 1) / ((‖wv μ‖ : ℝ) : ℂ) ^ (k + 1) = wv μ ^ p / conj (wv μ) ^ (p + k + 1) := by
    rw [div_pow, div_div, mul_comm (((‖wv μ‖ : ℝ) : ℂ) ^ (2 * p + k + 1)), key, show 2 * p + k + 1 = p + (p + k + 1) by ring, pow_add]
    field_simp
  have t2 : (conj (wv μ) / (‖wv μ‖ : ℝ)) ^ (2 * p + k + 1) / ((‖wv μ‖ : ℝ) : ℂ) ^ (k + 1) = conj (wv μ) ^ p / wv μ ^ (p + k + 1) := by
    rw [div_pow, div_div, mul_comm (((‖wv μ‖ : ℝ) : ℂ) ^ (2 * p + k + 1)), key, show 2 * p + k + 1 = p + (p + k + 1) by ring, pow_add]
    field_simp
  rw [← t1, ← t2]
  rw [mul_assoc (((SignType.sign μ.val.det : ℝ) : ℂ) ^ e₁), c]
  ring
def circleQuotientIntegral (α β : ℂ) (p q : ℕ) (M : ℤ) : ℂ := ∫ θ in (0 : ℝ)..2 * π, (α * exp (θ * I) + β * exp (-(θ * I))) ^ p /
      (conj α * exp (-(θ * I)) + conj β * exp (θ * I)) ^ q * exp (-(M * θ * I))
theorem j_swap (α β : ℂ) (p q : ℕ) (M : ℤ) : circleQuotientIntegral α β p q M = circleQuotientIntegral β α p q (-M) := by
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π) (fun θ : ℝ => (α * exp (θ * I) + β * exp (-(θ * I))) ^ p /
      (conj α * exp (-(θ * I)) + conj β * exp (θ * I)) ^ q * exp (-(M * θ * I))) (2 * π)
  rw [sub_self, sub_zero] at this
  rw [circleQuotientIntegral, ← this, circleQuotientIntegral]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have e1 : exp (((2 * π - θ : ℝ) : ℂ) * I) = exp (-(θ * I)) := by
    push_cast; rw [sub_mul, sub_eq_add_neg, exp_add, exp_two_pi_mul_I, one_mul]
  have e2 : exp (-(((2 * π - θ : ℝ) : ℂ) * I)) = exp (θ * I) := by
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  have e3 : exp (-((M : ℂ) * ((2 * π - θ : ℝ) : ℂ) * I)) = exp (-(((-M : ℤ) : ℂ) * θ * I)) := by
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-M, by push_cast; ring⟩
  simp only [e1, e2, e3]
  ring_nf
theorem j_zero {α β : ℂ} (h : ‖α‖ ≠ ‖β‖) {p q : ℕ} (hq : q = p + k + 1) {M : ℤ} (hM : |M| ≤ k) : circleQuotientIntegral α β p q M = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [j_swap]; exact HolomorphicQuotientFourier.core β α h p q k hq _ (by have := abs_le.1 hM; omega)
  · exact HolomorphicQuotientFourier.core α β h p q k hq _ (by have := abs_le.1 hM; omega)
theorem fourier_coeff_rotation_eq_zero (hB : ∀ b g : G2, b.val.BlockTriangular id → h (b * g) = chR e₁ (s + (k + 1)) (b.val 0 0) * chR e₂ s (b.val 1 1) * h g)
    (hR : ∀ θ, h (rG θ) = A * exp (((2 * p + k + 1 : ℕ) : ℂ) * θ * I) + B * exp (-(((2 * p + k + 1 : ℕ) : ℂ) * θ * I)))
    (M : ℤ) (hM : |M| ≤ k) (μ : G2) : ∫ θ in (0 : ℝ)..2 * π, h (rG θ * μ) * exp (-(M * θ * I)) = 0 := by
  let α : ℂ := ⟨(μ.val 0 0 + μ.val 1 1) / 2, (μ.val 0 1 - μ.val 1 0) / 2⟩
  let β : ℂ := ⟨(μ.val 1 1 - μ.val 0 0) / 2, -(μ.val 0 1 + μ.val 1 0) / 2⟩
  have hab : ‖α‖ ≠ ‖β‖ := fun e => μ.det_ne_zero (by
    have : Complex.normSq α = Complex.normSq β := by simp only [Complex.normSq_eq_norm_sq, e]
    simp only [Complex.normSq_apply, α, β] at this
    rw [Matrix.det_fin_two]; linear_combination this)
  have ev : ∀ θ : ℝ, exp (θ * I) = ⟨Real.cos θ, Real.sin θ⟩ := fun θ => Complex.ext (by simp [exp_ofReal_mul_I_re]) (by simp [exp_ofReal_mul_I_im])
  have ev' : ∀ θ : ℝ, exp (-(θ * I)) = ⟨Real.cos θ, -Real.sin θ⟩ := fun θ => by
    rw [← neg_mul, ← ofReal_neg, ev]; simp
  have hw : ∀ θ : ℝ, wv (rG θ * μ) = α * exp (θ * I) + β * exp (-(θ * I)) := fun θ => by
    rw [ev, ev']
    apply Complex.ext <;> simp [wv, rG, α, β, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hc : ∀ θ : ℝ, conj (wv (rG θ * μ)) = conj α * exp (-(θ * I)) + conj β * exp (θ * I) := fun θ => by
    rw [hw, map_add, map_mul, map_mul, ← exp_conj, ← exp_conj]; simp [add_comm]
  have hd : ∀ θ : ℝ, (rG θ * μ).val.det = μ.val.det := fun θ => by simp [Matrix.det_mul, det_rG_eq_one]
  let C := cD e₁ (s + (k + 1)) μ.val.det
  let T1 : ℝ → ℂ := fun θ => wv (rG θ * μ) ^ p / conj (wv (rG θ * μ)) ^ (p + k + 1) * exp (-(M * θ * I))
  let T2 : ℝ → ℂ := fun θ => conj (wv (rG θ * μ)) ^ p / wv (rG θ * μ) ^ (p + k + 1) * exp (-(M * θ * I))
  have cw : Continuous fun θ : ℝ => wv (rG θ * μ) := by simp only [hw]; fun_prop
  have cc : Continuous fun θ : ℝ => conj (wv (rG θ * μ)) := by simp only [hc]; fun_prop
  have c1 : Continuous T1 := ((cw.pow _).div (cc.pow _) fun θ => pow_ne_zero _ ((map_ne_zero _).2 (bottomRowComplex_ne_zero _))).mul (by fun_prop)
  have c2 : Continuous T2 := ((cc.pow _).div (cw.pow _) fun θ => pow_ne_zero _ (bottomRowComplex_ne_zero _)).mul (by fun_prop)
  have i1 : ∫ θ in (0 : ℝ)..2 * π, T1 θ = 0 := by
    rw [← j_zero (p := p) hab rfl hM, circleQuotientIntegral]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [T1]; rw [hc, hw]
  have i2 : ∫ θ in (0 : ℝ)..2 * π, T2 θ = 0 := by
    have := j_zero (p := p) (M := -M) hab rfl (by rwa [abs_neg])
    have e := congrArg conj this
    rw [map_zero, circleQuotientIntegral, ← intervalIntegral.intervalIntegral_conj] at e
    rw [← e]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [T2]; rw [← hw θ, ← hc θ, map_mul, map_div₀, map_pow, map_pow, Complex.conj_conj, ← exp_conj]
    congr 2
    simp
  have : ∀ θ : ℝ, h (rG θ * μ) * exp (-(M * θ * I)) = C * A * T1 θ + C * B * T2 θ := fun θ => by
    rw [discrete_series_function_formula hB hR, hd]; simp only [T1, T2, C]; ring
  simp only [this]
  rw [intervalIntegral.integral_add ((c1.const_mul _).intervalIntegrable _ _) ((c2.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, i1, i2]
  simp
end ArchimedeanWeilGroup.DiscreteSeriesFourierRotation
end
end
section
open Complex MeasureTheory Matrix
open scoped ComplexConjugate Real
noncomputable section
namespace ArchimedeanWeilGroup.DiscreteSeriesTriangularConj
open AutomorphicRepresentationsGL (chR rhoB IsRot)
open AutomorphicRepresentationsGL.Loc (Four)
open ArchimedeanWeilGroup.DiscreteSeriesFourierRotation
variable {n : ℕ} {a b : Fin n}
def mat (a b : Fin n) (ν : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i = a then (if j = a then ν 0 0 else if j = b then ν 0 1 else 0)
  else if i = b then (if j = a then ν 1 0 else if j = b then ν 1 1 else 0) else if i = j then 1 else 0
theorem l_a (h : a ≠ b) (ν) (P : Matrix (Fin n) (Fin n) ℝ) (j) : (mat a b ν * P) a j = ν 0 0 * P a j + ν 0 1 * P b j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add a b h (fun x hx => by simp [mat, hx.1, hx.2])]
  simp [mat, h.symm]
theorem l_b (h : a ≠ b) (ν) (P : Matrix (Fin n) (Fin n) ℝ) (j) : (mat a b ν * P) b j = ν 1 0 * P a j + ν 1 1 * P b j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add a b h (fun x hx => by simp [mat, h.symm, hx.1, hx.2])]
  simp [mat, h.symm]
theorem l_c {c} (h1 : c ≠ a) (h2 : c ≠ b) (ν) (P : Matrix (Fin n) (Fin n) ℝ) (j) : (mat a b ν * P) c j = P c j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c (fun x _ hx => by simp [mat, h1, h2, hx.symm]) (by simp)]
  simp [mat, h1, h2]
theorem r_a (h : a ≠ b) (ν) (P : Matrix (Fin n) (Fin n) ℝ) (i) : (P * mat a b ν) i a = P i a * ν 0 0 + P i b * ν 1 0 := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add a b h (fun x hx => by simp only [mat, hx.1, hx.2, if_false]; simp [hx.1.symm])]
  simp [mat, h.symm]
theorem r_b (h : a ≠ b) (ν) (P : Matrix (Fin n) (Fin n) ℝ) (i) : (P * mat a b ν) i b = P i a * ν 0 1 + P i b * ν 1 1 := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add a b h (fun x hx => by simp only [mat, hx.1, hx.2, if_false]; simp [hx.2.symm])]
  simp [mat, h.symm]
theorem r_c {c} (h1 : c ≠ a) (h2 : c ≠ b) (ν) (P : Matrix (Fin n) (Fin n) ℝ) (i) : (P * mat a b ν) i c = P i c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c (fun x _ hx => by
    by_cases x1 : x = a
    · simp [mat, x1, h1, h2]
    · by_cases x2 : x = b
      · simp [mat, x2, h1, h2, x1, Ne.symm (x2 ▸ x1)]
      · simp [mat, x1, x2, hx]) (by simp)]
  simp [mat, h1, h2]
theorem mat_one (h : a ≠ b) : mat a b 1 = 1 := by
  ext i j
  by_cases i1 : i = a <;> by_cases i2 : i = b <;> by_cases j1 : j = a <;> by_cases j2 : j = b <;>
    simp_all [mat, Matrix.one_apply, Ne.symm h] <;> grind
theorem mat_mul (h : a ≠ b) (ν ν') : mat a b (ν * ν') = mat a b ν * mat a b ν' := by
  ext i j
  by_cases i1 : i = a
  · subst i1; rw [l_a h]
    by_cases j1 : j = i
    · subst j1; simp [mat, Matrix.mul_apply, Fin.sum_univ_two, h.symm]
    · by_cases j2 : j = b
      · subst j2; simp [mat, Matrix.mul_apply, Fin.sum_univ_two, h.symm, h]
      · simp [mat, j1, j2, h.symm]
  · by_cases i2 : i = b
    · subst i2; rw [l_b h]
      by_cases j1 : j = a
      · subst j1; simp [mat, Matrix.mul_apply, Fin.sum_univ_two, h.symm, h]
      · by_cases j2 : j = i
        · subst j2; simp [mat, Matrix.mul_apply, Fin.sum_univ_two, h.symm, h]
        · simp [mat, j1, j2, h.symm]
    · rw [l_c i1 i2]; simp [mat, i1, i2]
def em (h : a ≠ b) : G2 →* GL (Fin n) ℝ where
  toFun ν := ⟨mat a b ν.val, mat a b (ν⁻¹).val, by rw [← mat_mul h, ← Units.val_mul]; simp [mat_one h],
    by rw [← mat_mul h, ← Units.val_mul]; simp [mat_one h]⟩
  map_one' := Units.ext (by simp [mat_one h])
  map_mul' x y := Units.ext (by simp [mat_mul h])
theorem em_val (h : a ≠ b) (ν) : (em h ν).val = mat a b ν.val := rfl
theorem em_rot (h : a ≠ b) {θ} {r : GL (Fin n) ℝ} (hr : IsRot a b θ r) : r = em h (rG θ) := Units.ext (by
  ext i j
  rw [hr, em_val]
  by_cases i1 : i = a <;> by_cases i2 : i = b <;> by_cases j1 : j = a <;> by_cases j2 : j = b <;>
    simp_all [mat, rG, Ne.symm h, eq_comm])
theorem em_tri (h : a < b) {ν : G2} (hν : ν.val.BlockTriangular id) : (em h.ne ν).val.BlockTriangular id := fun i j e => by
  have e' : j < i := e
  have z : ν.val 1 0 = 0 := hν (by simp)
  simp only [em_val, mat]
  split_ifs <;> first | rfl | (exact z) | (exfalso; subst_vars; first | omega | exact absurd e' (by simp) | exact lt_irrefl _ e' | exact lt_asymm h e')
theorem em_diag (h : a ≠ b) (ν : G2) : (em h ν).val a a = ν.val 0 0 ∧ (em h ν).val b b = ν.val 1 1 ∧
    ∀ c, c ≠ a → c ≠ b → (em h ν).val c c = 1 := by
  refine ⟨by simp [em_val, mat], by simp [em_val, mat, h.symm], fun c h1 h2 => by simp [em_val, mat, h1, h2]⟩
variable {χ : Fin n → ℝ → ℂ}
open AutomorphicRepresentationsGL.BadulescuRenardClassification (cB) in
theorem borelCharacter_blockEmbedding (h : a ≠ b) (h1 : ∀ c, c ≠ a → c ≠ b → χ c 1 = 1) (ν : G2) :
    cB χ (em h ν) = (χ a (ν.val 0 0) * (‖ν.val 0 0‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB n a)) *
      (χ b (ν.val 1 1) * (‖ν.val 1 1‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB n b)) := by
  obtain ⟨d1, d2, d3⟩ := em_diag h ν
  rw [cB, Fintype.prod_eq_mul a b h (fun c hc => by simp [d3 c hc.1 hc.2, h1 c hc.1 hc.2]), d1, d2]
theorem conj_tri (hab : a.val + 1 = b.val) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.BlockTriangular id)
    (p1 : P a a = 1) (p2 : P b b = 1) (p3 : P a b = 0) (θ : ℝ) :
    (mat a b (rG θ).val * P * mat a b (rG θ)⁻¹.val).BlockTriangular id ∧
    ∀ c, (mat a b (rG θ).val * P * mat a b (rG θ)⁻¹.val) c c = P c c := by
  have h : a ≠ b := fun e => by rw [e] at hab; omega
  have ltab : a < b := by rw [Fin.lt_def]; omega
  have p4 : P b a = 0 := hP ltab
  have cs := Real.sin_sq_add_cos_sq θ
  have iv : (rG θ)⁻¹.val = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := rfl
  have rv : (rG θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl
  have z : ∀ {i j : Fin n}, j.val < i.val → P i j = 0 := fun e => hP e
  constructor
  · intro x y e
    have e' : y.val < x.val := e
    by_cases y1 : y = a
    · subst y1
      rw [r_a h]
      by_cases x2 : x = b
      · subst x2; rw [l_b h, l_b h, rv, iv]; simp [p1, p2, p3, p4]; ring
      · have x1 : x ≠ y := fun e => by rw [e] at e'; omega
        have : b.val < x.val := by
          have : x.val ≠ b.val := fun e => x2 (Fin.ext e)
          omega
        rw [l_c x1 x2, l_c x1 x2, z e', z this]; simp
    · by_cases y2 : y = b
      · subst y2
        have x1 : x ≠ a := fun e => by rw [e] at e'; omega
        have x2 : x ≠ y := fun e => by rw [e] at e'; omega
        rw [r_b h, l_c x1 x2, l_c x1 x2, z e', z (show a.val < x.val by omega)]; simp
      · rw [r_c y1 y2]
        have ya : y.val ≠ a.val := fun e => y1 (Fin.ext e)
        have yb : y.val ≠ b.val := fun e => y2 (Fin.ext e)
        by_cases x1 : x = a
        · subst x1; rw [l_a h, z e', z (show y.val < b.val by omega)]; simp
        · by_cases x2 : x = b
          · subst x2; rw [l_b h, z e', z (show y.val < a.val by omega)]; simp
          · rw [l_c x1 x2, z e']
  · intro c
    by_cases c1 : c = a
    · subst c1; rw [r_a h, l_a h, l_a h, p1, rv, iv]; simp [p1, p2, p3, p4]; nlinarith
    · by_cases c2 : c = b
      · subst c2; rw [r_b h, l_b h, l_b h, p2, rv, iv]; simp [p1, p2, p3, p4]; nlinarith
      · rw [r_c c1 c2, l_c c1 c2]
open LocalHarmonicAnalysis.Lr in
theorem fourier_vanishing_of_rotation_type (hab : a.val + 1 = b.val) {f : GL (Fin n) ℝ → ℂ} (hf : Eqv χ f) (h1 : ∀ c, c ≠ a → c ≠ b → χ c 1 = 1)
    {e₁ e₂ κ p : ℕ} {s : ℂ}
    (ha : ∀ x, x ≠ 0 → χ a x * (‖x‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB n a) = chR e₁ (s + (κ + 1)) x)
    (hb : ∀ x, x ≠ 0 → χ b x * (‖x‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB n b) = chR e₂ s x)
    (hK : ∀ (h : a ≠ b), ∀ k ∈ MaximalCompactGL ℝ n, ∃ A B : ℂ, ∀ θ : ℝ, f (em h (rG θ) * k) =
      A * exp (((2 * p + κ + 1 : ℕ) : ℂ) * θ * I) + B * exp (-(((2 * p + κ + 1 : ℕ) : ℂ) * θ * I))) :
    Four a b κ f := fun r hr M g hM => by
  have h : a ≠ b := fun e => by rw [e] at hab; omega
  have ltab : a < b := by rw [Fin.lt_def]; omega
  obtain ⟨b₀, k₀, hk, hb₀, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ g
  have x0 := AutomorphicRepresentationsGL.Loc.tri_ne hb₀ a
  have z0 := AutomorphicRepresentationsGL.Loc.tri_ne hb₀ b
  let ν₀ : G2 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![b₀.val a a, b₀.val a b; 0, b₀.val b b]
    (by rw [Matrix.det_fin_two]; simpa using ⟨x0, z0⟩)
  have v0 : ν₀.val = !![b₀.val a a, b₀.val a b; 0, b₀.val b b] := rfl
  have tν : ν₀.val.BlockTriangular id := fun i j e => by
    have e' : j < i := e
    have : i = 1 ∧ j = 0 := by revert e'; fin_cases i <;> fin_cases j <;> simp
    rw [this.1, this.2, v0]; simp
  let P : GL (Fin n) ℝ := b₀ * (em h ν₀)⁻¹
  have hP : P * em h ν₀ = b₀ := by simp [P]
  have tP : P.val.BlockTriangular id := hb₀.mul (AutomorphicRepresentationsGL.Loc.tri_inv (em_tri ltab tν)).1
  have hv : P.val * mat a b ν₀.val = b₀.val := congrArg Units.val hP
  have ea := r_a h ν₀.val P.val a
  have eb := r_b h ν₀.val P.val a
  have ec := r_b h ν₀.val P.val b
  rw [hv, v0] at ea eb ec
  simp at ea eb ec
  have p4 : P.val b a = 0 := tP ltab
  have p1 : P.val a a = 1 := by
    have : b₀.val a a = P.val a a * b₀.val a a := ea
    field_simp at this; linarith
  have p3 : P.val a b = 0 := by
    rw [p1] at eb
    have : P.val a b * b₀.val b b = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right z0
  have p2 : P.val b b = 1 := by
    rw [p4] at ec
    have : b₀.val b b = P.val b b * b₀.val b b := by linarith
    field_simp at this; linarith
  let H : G2 → ℂ := fun ν => f (em h ν * k₀)
  have hB : ∀ x g : G2, x.val.BlockTriangular id → H (x * g) = chR e₁ (s + (κ + 1)) (x.val 0 0) * chR e₂ s (x.val 1 1) * H g := fun x g e => by
    simp only [H, map_mul, mul_assoc]
    rw [hf _ _ (em_tri ltab e), borelCharacter_blockEmbedding h h1, ha _ (AutomorphicRepresentationsGL.Loc.tri_ne e 0), hb _ (AutomorphicRepresentationsGL.Loc.tri_ne e 1)]
    ring
  obtain ⟨A, B, hR⟩ := hK h k₀ hk
  have main := fourier_coeff_rotation_eq_zero (h := H) (k := κ) (p := p) (A := A) (B := B) hB hR M hM ν₀
  have ptw : ∀ θ : ℝ, f (r θ * (b₀ * k₀)) * exp (-(M * θ * I)) = AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χ P * (H (rG θ * ν₀) * exp (-(M * θ * I))) := fun θ => by
    obtain ⟨t1, t2⟩ := conj_tri hab tP p1 p2 p3 θ
    let R := em h (rG θ)
    let Q : GL (Fin n) ℝ := R * P * R⁻¹
    have vQ : Q.val = mat a b (rG θ).val * P.val * mat a b (rG θ)⁻¹.val := rfl
    have e1 : r θ * (b₀ * k₀) = Q * (em h (rG θ * ν₀) * k₀) := by
      rw [em_rot h (hr θ), ← hP, map_mul]; simp only [Q, R]; group
    have e2 : AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χ Q = AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χ P := by
      simp only [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, vQ, t2]
    rw [e1, hf _ _ (vQ ▸ t1), e2, mul_assoc]
  simp only [ptw]
  rw [intervalIntegral.integral_const_mul, main, mul_zero]
end ArchimedeanWeilGroup.DiscreteSeriesTriangularConj
end
end
section
open Matrix
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ArchimedeanWeilGroup.DiscreteSeriesPolynomialVectors
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc SymplecticTransfer
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def Pol (F : G 𝕜 n → ℂ) : Prop := SmoothG F ∧ ∃ U : Submodule ℂ (MaximalCompactGL 𝕜 n → ℂ), U.FG ∧
  ∀ k : MaximalCompactGL 𝕜 n, (fun x : MaximalCompactGL 𝕜 n => F ((x : G 𝕜 n) * (k : G 𝕜 n))) ∈ U
theorem Pol.const (c : ℂ) : Pol (fun _ : G 𝕜 n => c) :=
  ⟨smoothG_const c, Submodule.span ℂ {fun _ => c}, Submodule.fg_span (Set.finite_singleton _), fun _ => Submodule.subset_span rfl⟩
theorem Pol.add {F F' : G 𝕜 n → ℂ} (h : Pol F) (h' : Pol F') : Pol fun g => F g + F' g := by
  obtain ⟨s, U, u, hU⟩ := h
  obtain ⟨s', U', u', hU'⟩ := h'
  exact ⟨smoothG_add₂ s s', U ⊔ U', u.sup u', fun k => Submodule.add_mem_sup (hU k) (hU' k)⟩
theorem Pol.mul {F F' : G 𝕜 n → ℂ} (h : Pol F) (h' : Pol F') : Pol fun g => F g * F' g := by
  obtain ⟨s, U, u, hU⟩ := h
  obtain ⟨s', U', u', hU'⟩ := h'
  exact ⟨smoothG_mul s s', U * U', u.mul u', fun k => Submodule.mul_mem_mul (hU k) (hU' k)⟩
theorem Pol.pow {F : G 𝕜 n → ℂ} (h : Pol F) (m : ℕ) : Pol fun g => F g ^ m := by
  induction m with
  | zero => simpa using Pol.const 1
  | succ m ih => simpa [pow_succ] using ih.mul h
theorem Pol.prod {ι : Type} (s : Finset ι) {F : ι → G 𝕜 n → ℂ} (h : ∀ i, Pol (F i)) : Pol fun g => ∏ i ∈ s, F i g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pol.const 1
  | insert a s ha ih => simpa [Finset.prod_insert ha] using (h a).mul ih
theorem Pol.ent (L : 𝕜 →+* ℂ) (hL : ContDiff ℝ ∞ L) (i j : Fin n) : Pol fun g : G 𝕜 n => L (g.val i j) := by
  refine ⟨⟨fun x => L (x i j), (hL.comp (contDiff_apply_apply ℝ 𝕜 i j)).contDiffOn, fun _ => rfl⟩,
    Submodule.span ℂ (Set.range fun l : Fin n => fun x : MaximalCompactGL 𝕜 n => L ((x : G 𝕜 n).val i l)), Submodule.fg_span (Set.finite_range _), fun k => ?_⟩
  have : (fun x : MaximalCompactGL 𝕜 n => L (((x : G 𝕜 n) * (k : G 𝕜 n)).val i j)) =
      ∑ l, L ((k : G 𝕜 n).val l j) • fun x : MaximalCompactGL 𝕜 n => L ((x : G 𝕜 n).val i l) := by
    funext x
    simp [Matrix.mul_apply, map_sum, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
theorem offDiag_eq_zero_of_triangular_compact {t : G 𝕜 n} (h : t.val.BlockTriangular id) (h' : t ∈ MaximalCompactGL 𝕜 n) {i j} (e : i ≠ j) : t.val i j = 0 := by
  rcases lt_or_gt_of_ne e with e | e
  · have h1 : (t⁻¹).val = t.val.conjTranspose := Units.inv_eq_of_mul_eq_one_left (mem_unitaryMaximalCompact.1 h')
    have h2 := (tri_inv h).1 e
    rw [h1] at h2
    simpa using h2
  · exact h e
theorem mul_diag {t : G 𝕜 n} (h : t.val.BlockTriangular id) (h' : t ∈ MaximalCompactGL 𝕜 n) (k : G 𝕜 n) (i j) :
    (t * k).val i j = t.val i i * k.val i j := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i (fun c _ hc => by rw [offDiag_eq_zero_of_triangular_compact h h' hc.symm, zero_mul]) (by simp)]
theorem exP {χ : Fin n → 𝕜 → ℂ} (hχ : ∀ a, IsQuasiCharacter₂ (χ a)) {F : G 𝕜 n → ℂ} (hF : Pol F)
    (hT : ∀ t ∈ MaximalCompactGL 𝕜 n, t.val.BlockTriangular id → ∀ k ∈ MaximalCompactGL 𝕜 n, F (t * k) = (∏ a, χ a (t.val a a)) * F k) :
    ∃ f, Eqv χ f ∧ (∀ k ∈ MaximalCompactGL 𝕜 n, f k = F k) ∧ f ∈ principalSeriesKFinite χ := by
  obtain ⟨f, e1, e2, -, e3⟩ := (LocalHarmonicAnalysis.Lr.ext (𝕜 := 𝕜) n).2.2 χ F hχ hT
  obtain ⟨s, U, u, hU⟩ := hF
  have : FiniteDimensional ℂ U := Module.Finite.iff_fg.2 u
  exact ⟨f, e1, e2, e3 s (Submodule.finiteDimensional_of_le (S₂ := U) (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hU k)))⟩
theorem contDiff_starRingEnd_complex : ContDiff ℝ ∞ (starRingEnd ℂ) := Complex.conjCLE.toContinuousLinearMap.contDiff
theorem contDiff_ringHom_id_complex : ContDiff ℝ ∞ (RingHom.id ℂ) := contDiff_id
theorem complex_principalSeries_ne_zero (l : Fin n → ℤ) (u : Fin n → ℂ) : ∃ f ∈ principalSeriesKFinite fun a => chC (l a) (u a), f ≠ 0 := by
  let Φ (a : Fin n) (g : G ℂ n) : ℂ := if 0 ≤ l a then g.val a a ^ (l a).toNat else conj (g.val a a) ^ (-l a).toNat
  have pΦ a : Pol (Φ a) := by
    by_cases h : 0 ≤ l a
    · simpa only [Φ, if_pos h, RingHom.id_apply] using (Pol.ent (RingHom.id ℂ) contDiff_ringHom_id_complex a a).pow (l a).toNat
    · simpa only [Φ, if_neg h] using (Pol.ent (starRingEnd ℂ) contDiff_starRingEnd_complex a a).pow (-l a).toNat
  obtain ⟨f, -, e2, e3⟩ := exP (χ := fun a => chC (l a) (u a)) (fun a => LocalHarmonicAnalysis.Lr.C.qcC _ _) (F := fun g => ∏ a, Φ a g)
    (Pol.prod _ fun a => pΦ a) (fun t ht tt k hk => by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      have n1 : ‖t.val a a‖ = 1 := LocalHarmonicAnalysis.Lr.B.norm_diag_eq_one_of_triangular_compact tt ht a
      have z0 : t.val a a ≠ 0 := fun e => by simp [e] at n1
      have cc : conj (t.val a a) = (t.val a a)⁻¹ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, n1]; simp
      simp only [chC, n1, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one, Φ, mul_diag tt ht]
      by_cases h : 0 ≤ l a
      · simp only [if_pos h, mul_pow]
        congr 1
        rw [← zpow_natCast, Int.toNat_of_nonneg h]
      · simp only [if_neg h, map_mul, mul_pow, cc]
        congr 1
        rw [inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), _root_.zpow_neg, inv_inv])
  refine ⟨f, e3, fun e => ?_⟩
  have := e2 1 (one_mem _)
  rw [e] at this
  simp only [Pi.zero_apply, Φ, Units.val_one, Matrix.one_apply_eq] at this
  have h1 : ∏ a : Fin n, (if 0 ≤ l a then (1 : ℂ) ^ (l a).toNat else conj (1 : ℂ) ^ (-l a).toNat) = 1 :=
    Finset.prod_eq_one fun a _ => by split_ifs <;> simp
  rw [h1] at this
  exact zero_ne_one this
end ArchimedeanWeilGroup.DiscreteSeriesPolynomialVectors
end
end
section
open Complex Matrix
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ArchimedeanWeilGroup.DiscreteSeriesWeightForm
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc SymplecticTransfer ArchimedeanWeilGroup.DiscreteSeriesFourierRotation ArchimedeanWeilGroup.DiscreteSeriesTriangularConj ArchimedeanWeilGroup.DiscreteSeriesPolynomialVectors
variable {n : ℕ}
abbrev RealGL₂ (n : ℕ) := G ℝ n
def wc (a b c : Fin n) (g : RealGL₂ n) : ℂ := (g.val a c : ℂ) - I * (g.val b c : ℂ)
def vc (a b c : Fin n) (g : RealGL₂ n) : ℂ := (g.val a c : ℂ) + I * (g.val b c : ℂ)
def pP (a b : Fin n) (κ : ℕ) (g : RealGL₂ n) : ℂ := wc a b a g ^ κ * (wc a b a g + wc a b b g)
def pQ (a b : Fin n) (κ : ℕ) (g : RealGL₂ n) : ℂ := vc a b a g ^ κ * (vc a b a g + vc a b b g)
def powerCombination (a b : Fin n) (κ : ℕ) (ς : ℂ) (g : RealGL₂ n) : ℂ := pP a b κ g + ς * pQ a b κ g
theorem contDiff_ofRealHom : ContDiff ℝ ∞ Complex.ofRealHom := Complex.ofRealCLM.contDiff
theorem pol_e (i j : Fin n) : Pol fun g : RealGL₂ n => (g.val i j : ℂ) := Pol.ent Complex.ofRealHom contDiff_ofRealHom i j
theorem pol_w (a b c : Fin n) : Pol (wc a b c) := by
  have := (pol_e a c).add ((Pol.const (-I)).mul (pol_e b c))
  refine (congrArg Pol (funext fun g => ?_)).mp this
  simp [wc, sub_eq_add_neg]
theorem pol_v (a b c : Fin n) : Pol (vc a b c) := (pol_e a c).add ((Pol.const I).mul (pol_e b c))
theorem pol_b (a b : Fin n) (κ : ℕ) (ς : ℂ) : Pol (powerCombination a b κ ς) :=
  (((pol_w a b a).pow κ).mul ((pol_w a b a).add (pol_w a b b))).add
    ((Pol.const ς).mul (((pol_v a b a).pow κ).mul ((pol_v a b a).add (pol_v a b b))))
theorem b_one {a b : Fin n} (h : a ≠ b) (κ : ℕ) {ς : ℂ} (hς : ς = 1 ∨ ς = -1) : powerCombination a b κ ς 1 ≠ 0 := by
  have e : powerCombination a b κ ς 1 = (1 - I) + ς * (1 + I) := by
    simp [powerCombination, pP, pQ, wc, vc, Matrix.one_apply, h, h.symm]; ring
  rw [e]
  rcases hς with rfl | rfl
  · intro z
    have := congrArg Complex.re z
    norm_num at this
  · intro z
    have := congrArg Complex.im z
    norm_num at this
theorem rows {a b : Fin n} (h : a ≠ b) (θ : ℝ) (g : RealGL₂ n) (c : Fin n) :
    (em h (rG θ) * g).val a c = Real.cos θ * g.val a c + Real.sin θ * g.val b c ∧
    (em h (rG θ) * g).val b c = -Real.sin θ * g.val a c + Real.cos θ * g.val b c := by
  have e := l_a h (rG θ).val g.val c
  have e' := l_b h (rG θ).val g.val c
  exact ⟨e.trans (by simp [rG]), e'.trans (by simp [rG])⟩
theorem rows_c {a b : Fin n} (h : a ≠ b) (θ : ℝ) (g : RealGL₂ n) {d : Fin n} (h1 : d ≠ a) (h2 : d ≠ b) (c : Fin n) :
    (em h (rG θ) * g).val d c = g.val d c := l_c h1 h2 _ _ _
theorem w_rot {a b : Fin n} (h : a ≠ b) (θ : ℝ) (g : RealGL₂ n) (c : Fin n) :
    wc a b c (em h (rG θ) * g) = exp (θ * I) * wc a b c g ∧ vc a b c (em h (rG θ) * g) = exp (-(θ * I)) * vc a b c g := by
  obtain ⟨e1, e2⟩ := rows h θ g c
  have x1 : exp (θ * I) = Real.cos θ + Real.sin θ * I := by rw [Complex.exp_mul_I, ofReal_cos, ofReal_sin]
  have x2 : exp (-(θ * I)) = Real.cos θ - Real.sin θ * I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_cos, ofReal_sin]; ring
  have i2 := Complex.I_sq
  simp only [wc, vc, e1, e2, x1, x2]
  push_cast
  constructor <;> linear_combination (Complex.sin θ * (g.val b c : ℂ)) * i2
theorem b_rot {a b : Fin n} (h : a ≠ b) (κ : ℕ) (ς : ℂ) (θ : ℝ) (g : RealGL₂ n) :
    powerCombination a b κ ς (em h (rG θ) * g) = pP a b κ g * exp (((2 * 0 + κ + 1 : ℕ) : ℂ) * θ * I) +
      ς * pQ a b κ g * exp (-(((2 * 0 + κ + 1 : ℕ) : ℂ) * θ * I)) := by
  have e1 : exp (((2 * 0 + κ + 1 : ℕ) : ℂ) * θ * I) = exp (θ * I) ^ (κ + 1) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : exp (-(((2 * 0 + κ + 1 : ℕ) : ℂ) * θ * I)) = exp (-(θ * I)) ^ (κ + 1) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp only [powerCombination, pP, pQ, (w_rot h θ g _).1, (w_rot h θ g _).2, e1, e2]
  ring
theorem neg_pow_mul_neg_add_neg (x y : ℂ) (κ : ℕ) : (-x) ^ κ * (-x + -y) = (-1) ^ (κ + 1) * (x ^ κ * (x + y)) := by
  rw [neg_pow x κ, pow_succ]; ring
theorem b_t {a b : Fin n} {κ Ea Eb : ℕ} (par : Even (κ + 1 + Ea + Eb)) (g g' : RealGL₂ n) {sa sb : ℝ} (ha : sa = 1 ∨ sa = -1)
    (hb : sb = 1 ∨ sb = -1) (ra : ∀ c, g'.val a c = sa * g.val a c) (rb : ∀ c, g'.val b c = sb * g.val b c) :
    powerCombination a b κ ((-1) ^ Eb) g' = (sa : ℂ) ^ Ea * (sb : ℂ) ^ Eb * powerCombination a b κ ((-1) ^ Eb) g := by
  have hσ : ((-1 : ℂ) ^ Eb) * (-1) ^ Eb = 1 := by rw [← mul_pow]; simp
  have hp : (-1 : ℂ) ^ (κ + 1) = (-1) ^ Ea * (-1) ^ Eb := by
    have : (-1 : ℂ) ^ (κ + 1 + Ea + Eb) = 1 := par.neg_one_pow
    rw [pow_add, pow_add] at this
    have hτ : ((-1 : ℂ) ^ Ea) * (-1) ^ Ea = 1 := by rw [← mul_pow]; simp
    linear_combination ((-1 : ℂ) ^ Ea * (-1) ^ Eb) * this - ((-1 : ℂ) ^ (κ + 1)) * ((-1 : ℂ) ^ Eb * (-1) ^ Eb) * hτ - ((-1 : ℂ) ^ (κ + 1)) * hσ
  simp only [powerCombination, pP, pQ]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · have e1 : ∀ c, wc a b c g' = wc a b c g := fun c => by simp [wc, ra, rb]
    have e2 : ∀ c, vc a b c g' = vc a b c g := fun c => by simp [vc, ra, rb]
    simp [e1, e2]
  · have e1 : ∀ c, wc a b c g' = vc a b c g := fun c => by simp [wc, vc, ra, rb]
    have e2 : ∀ c, vc a b c g' = wc a b c g := fun c => by simp [wc, vc, ra, rb, sub_eq_add_neg]
    simp only [e1, e2]
    push_cast
    simp only [one_pow, one_mul]
    linear_combination (-(vc a b a g ^ κ * (vc a b a g + vc a b b g))) * hσ
  · have e1 : ∀ c, wc a b c g' = -vc a b c g := fun c => by simp [wc, vc, ra, rb]; ring
    have e2 : ∀ c, vc a b c g' = -wc a b c g := fun c => by simp [wc, vc, ra, rb]; ring
    simp only [e1, e2, neg_pow_mul_neg_add_neg, hp]
    push_cast
    simp only [one_pow, mul_one]
    linear_combination ((-1 : ℂ) ^ Ea * (wc a b a g ^ κ * (wc a b a g + wc a b b g))) * hσ
  · have e1 : ∀ c, wc a b c g' = -wc a b c g := fun c => by simp [wc, ra, rb]; ring
    have e2 : ∀ c, vc a b c g' = -vc a b c g := fun c => by simp [vc, ra, rb]; ring
    simp only [e1, e2, neg_pow_mul_neg_add_neg, hp]
    push_cast
    ring
theorem em_K {a b : Fin n} (h : a ≠ b) (θ : ℝ) : em h (rG θ) ∈ MaximalCompactGL ℝ n := mem_unitaryMaximalCompact.2 (by
  have e : (em h (rG θ)).val.conjTranspose = (em h (rG θ)⁻¹).val := by
    ext i j
    simp only [conjTranspose_apply, star_trivial, map_inv]
    show (em h (rG θ)).val j i = mat a b (rG θ)⁻¹.val i j
    have iv : (rG θ)⁻¹.val = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := rfl
    rw [em_val, iv]
    by_cases i1 : i = a <;> by_cases i2 : i = b <;> by_cases j1 : j = a <;> by_cases j2 : j = b <;>
      simp_all [mat, rG, Ne.symm h, eq_comm]
  rw [e, ← Units.val_mul, ← map_mul]; simp)
end ArchimedeanWeilGroup.DiscreteSeriesWeightForm
end
end
