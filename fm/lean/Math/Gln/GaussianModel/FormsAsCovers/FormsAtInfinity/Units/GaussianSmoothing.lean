import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.RegularBumps
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Jet

noncomputable section

namespace FormsAsCovers.Infinity.Unit

open MeasureTheory Set Filter Topology Real
open scoped ContDiff RealInnerProductSpace

variable {n K : ℕ} {p : Vec n} {φ ψ : Vec n → ℝ}

def gauss (ζ : ℂ) : ℝ := exp (-π * ‖ζ‖ ^ 2)

theorem gauss_pos (ζ) : 0 < gauss ζ := exp_pos _

theorem gauss_le (ζ) : gauss ζ ≤ 1 := exp_le_one_iff.2 (by nlinarith [pi_pos, sq_nonneg ‖ζ‖])

@[simp] theorem abs_gauss (ζ) : |gauss ζ| = gauss ζ := abs_exp _

@[simp] theorem gauss_zero : gauss 0 = 1 := by simp [gauss]

@[fun_prop] theorem continuous_gauss : Continuous gauss := by unfold gauss; fun_prop

theorem blur_eq (φ : Vec n → ℝ) (v P) : blur φ v P = ∫ ζ, gauss ζ * φ (v + ζ • P) := rfl

theorem integral_gauss_mul_wave_eq_exp (w : ℂ) : ∫ ζ, gauss ζ * expMulI ⟪w, ζ⟫ = (exp (-(‖w‖ ^ 2 / (4 * π))) : ℝ) := by
  have := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := π) (by simpa using pi_pos) Complex.I w
  rw [div_self (by exact_mod_cast pi_ne_zero), Complex.one_cpow, one_mul, Complex.I_sq, neg_one_mul, neg_div] at this
  simp only [gauss, expMulI]; push_cast
  simpa only [← Complex.exp_add, mul_comm Complex.I] using this

theorem integral_gauss : ∫ ζ, gauss ζ = 1 := by
  simpa [integral_complex_ofReal] using integral_gauss_mul_wave_eq_exp 0

theorem integrable_gauss : Integrable gauss := .of_integral_ne_zero (by simp [integral_gauss])

theorem integrable_moment (N : ℕ) : Integrable fun ζ => gauss ζ * (1 + ‖ζ‖) ^ N := by
  refine ((integrable_gauss.comp_smul (R := 2⁻¹) (by norm_num)).const_mul (exp (N ^ 2))).mono' (by fun_prop) (.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (by have := gauss_pos ζ; positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (add_one_le_exp _)) N) (gauss_pos _).le).trans ?_
  simp only [gauss, ← exp_nat_mul, ← exp_add, exp_le_exp, norm_smul, norm_inv, Real.norm_ofNat]
  nlinarith [pi_gt_three, sq_nonneg ‖ζ‖, sq_nonneg (‖ζ‖ - N), sq_nonneg (N : ℝ)]

def moment (N : ℕ) : ℝ := ∫ ζ, gauss ζ * (1 + ‖ζ‖) ^ N

theorem moment_nonneg (N) : 0 ≤ moment N := integral_nonneg fun ζ => by have := gauss_pos ζ; positivity

theorem gauss_bound {f : ℂ → ℝ} (c : Continuous f) {C : ℝ} (N : ℕ) (h : ∀ ζ, |f ζ| ≤ C * (1 + ‖ζ‖) ^ N) :
    Integrable (fun ζ => gauss ζ * f ζ) ∧ |∫ ζ, gauss ζ * f ζ| ≤ C * moment N := by
  have b : ∀ᵐ ζ, ‖gauss ζ * f ζ‖ ≤ C * (gauss ζ * (1 + ‖ζ‖) ^ N) := .of_forall fun ζ => by
    rw [Real.norm_eq_abs, abs_mul, abs_gauss, mul_left_comm]; exact mul_le_mul_of_nonneg_left (h ζ) (gauss_pos ζ).le
  exact ⟨((integrable_moment N).const_mul C).mono' (by fun_prop) b,
    (norm_integral_le_of_norm_le ((integrable_moment N).const_mul C) b).trans_eq (integral_const_mul _ _)⟩

theorem exists_abs_le (h : Bump φ) : ∃ C ≥ 0, ∀ v, |φ v| ≤ C :=
  have ⟨C, b⟩ := h.2.exists_bound_of_continuous h.continuous
  ⟨C, (norm_nonneg _).trans (b 0), b⟩

theorem integrable_blur (h : Bump φ) (v P) : Integrable fun ζ : ℂ => gauss ζ * φ (v + ζ • P) :=
  have ⟨C, _, b⟩ := exists_abs_le h
  (gauss_bound (C := C) (h.continuous.comp (by fun_prop)) 0 fun _ => by simpa using b _).1

@[simp] theorem blur_zero (φ : Vec n → ℝ) (v) : blur φ v 0 = φ v := by simp [blur_eq, integral_mul_const, integral_gauss]

theorem blur_add (h : Bump φ) (k : Bump ψ) (v P) : blur (fun v => φ v + ψ v) v P = blur φ v P + blur ψ v P := by
  simp only [blur_eq, mul_add]; exact integral_add (integrable_blur h _ _) (integrable_blur k _ _)

theorem blur_shift (φ : Vec n → ℝ) (a v P) : blur (fun v => φ (v + a)) v P = blur φ (v + a) P := by simp only [blur, add_right_comm v a]

theorem blur_comp (φ : Vec n → ℝ) (B : Vec n ≃ₗ[ℂ] Vec n) (v P) : blur (fun v => φ (B v)) v P = blur φ (B v) (B P) := by simp [blur]

theorem blur_smul (φ : Vec n → ℝ) (v P) (c : ℂ) : blur φ v (c • P) = blur φ v (‖c‖ • P) := by
  rw [blur, blur, ← (rotation (Circle.exp c.arg)).measurePreserving.integral_comp (rotation _).toHomeomorph.measurableEmbedding
    fun ζ : ℂ => exp (-π * ‖ζ‖ ^ 2) * φ (v + ζ • ‖c‖ • P)]
  congr 1; ext ζ
  rw [LinearIsometryEquiv.norm_map, rotation_apply, ← Complex.coe_smul, smul_smul, smul_smul, Circle.coe_exp]
  congr 4
  linear_combination -ζ * Complex.norm_mul_exp_arg_mul_I c

theorem continuous_blur (h : Bump φ) {X : Type} [TopologicalSpace X] [FirstCountableTopology X] {v P : X → Vec n} (a : Continuous v) (b : Continuous P) :
    Continuous fun x => blur φ (v x) (P x) := by
  obtain ⟨C, _, l⟩ := exists_abs_le h
  have := h.continuous
  refine continuous_of_dominated (bound := fun ζ => gauss ζ * C) (fun _ => (integrable_blur h _ _).1) (fun _ => .of_forall fun ζ => ?_)
    (integrable_gauss.mul_const _) (.of_forall fun _ => by fun_prop)
  rw [Real.norm_eq_abs, abs_mul, abs_exp]; exact mul_le_mul_of_nonneg_left (l _) (exp_pos _).le

set_option maxSynthPendingDepth 3 in
theorem exists_taylor (h : Bump φ) : ∃ C ≥ 0, ∀ v u, |fderiv ℝ φ v u| ≤ C * ‖u‖ ∧ |fderiv ℝ (fderiv ℝ φ) v u u| ≤ C * ‖u‖ ^ 2 ∧
    |φ (v + u) - φ v - fderiv ℝ φ v u - fderiv ℝ (fderiv ℝ φ) v u u / 2| ≤ C * ‖u‖ ^ 3 := by
  have s1 : ContDiff ℝ ∞ (fderiv ℝ φ) := h.1.fderiv_right le_rfl
  choose D hD using h.exists_deriv_le
  have b1 (v) : ‖fderiv ℝ φ v‖ ≤ D 1 := by simpa using hD 1 v
  have b2 (v) : ‖fderiv ℝ (fderiv ℝ φ) v‖ ≤ D 2 := by
    have := hD 2 v; rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
  have b3 (v) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) v‖ ≤ D 3 := by
    have := hD 3 v; rwa [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
  have z (k) : 0 ≤ D k := (norm_nonneg _).trans (hD k 0)
  refine ⟨D 1 + D 2 + D 3, by linarith [z 1, z 2, z 3], fun v u => ⟨abs_apply_le (by linarith [b1 v, z 2, z 3]) _, ?_, ?_⟩⟩
  · rw [sq, ← mul_assoc]; exact abs_apply_le (ContinuousLinearMap.le_of_opNorm_le _ (by linarith [b2 v, z 1, z 3]) _) _
  have d (s : ℝ) : HasDerivAt (fun s : ℝ => φ (v + s • u) - s * fderiv ℝ φ v u - s ^ 2 * (fderiv ℝ (fderiv ℝ φ) v u u / 2))
      ((fderiv ℝ φ (v + s • u) - fderiv ℝ φ v - fderiv ℝ (fderiv ℝ φ) v (v + s • u - v)) u) s := by
    refine ((((h.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (((hasDerivAt_id s).smul_const u).const_add v)).sub
      ((hasDerivAt_id s).mul_const _)).sub ((hasDerivAt_pow 2 s).mul_const _)).congr_deriv ?_
    simp; ring
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := D 3 * ‖u‖ ^ 2 * ‖u‖) (fun s _ => (d s).hasDerivWithinAt) fun s hs => by
    refine abs_apply_le ((taylor_two convex_univ (fun x _ => s1.contDiffAt.of_le (by norm_cast)) (fun x _ => b3 x) trivial trivial).trans ?_) _
    have := z 3
    gcongr
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]; exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
  refine (le_of_eq_of_le ?_ this).trans (by nlinarith [mul_nonneg (add_nonneg (z 1) (z 2)) (pow_nonneg (norm_nonneg u) 3)])
  rw [Real.norm_eq_abs]; congr 1; simp; ring

theorem cubic_blur (h : Bump φ) : ∃ C ≥ 0, Cubic (fun y : Vec n × Vec n => blur φ y.1 y.2) C := by
  obtain ⟨C, z, b⟩ := exists_taylor h
  have s1 : ContDiff ℝ ∞ (fderiv ℝ φ) := h.1.fderiv_right le_rfl
  have c0 := h.continuous; have c1 := s1.continuous; have c2 := s1.continuous_fderiv (by simp)
  generalize fderiv ℝ (fderiv ℝ φ) = f₂ at b c2
  generalize fderiv ℝ φ = f₁ at b c1
  refine ⟨C * moment 3, mul_nonneg z (moment_nonneg _), fun y => ?_⟩
  have le (u : Vec n × Vec n) (ζ : ℂ) (k : ℕ) : C * ‖u.1 + ζ • u.2‖ ^ k ≤ C * ‖u‖ ^ k * (1 + ‖ζ‖) ^ k := by
    rw [mul_assoc, ← mul_pow]; gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]; nlinarith [norm_fst_le u, norm_snd_le u, norm_nonneg ζ]
  have i1 (u : Vec n × Vec n) := (gauss_bound (f := fun ζ => f₁ (y.1 + ζ • y.2) (u.1 + ζ • u.2)) (by fun_prop) 1
    fun ζ => ((b _ _).1.trans_eq (by rw [pow_one])).trans (le u ζ 1)).1
  have i2 (u : Vec n × Vec n) := (gauss_bound (f := fun ζ => f₂ (y.1 + ζ • y.2) (u.1 + ζ • u.2) (u.1 + ζ • u.2)) (by fun_prop) 2
    fun ζ => (b _ _).2.1.trans (le u ζ 2)).1
  refine ⟨⟨⟨fun u => ∫ ζ, gauss ζ * f₁ (y.1 + ζ • y.2) (u.1 + ζ • u.2), fun u w => ?_⟩, fun c u => ?_⟩,
    fun u => (∫ ζ, gauss ζ * f₂ (y.1 + ζ • y.2) (u.1 + ζ • u.2) (u.1 + ζ • u.2)) / 2, fun c u => ?_, fun u => ?_⟩
  · rw [← integral_add (i1 u) (i1 w)]; congr 1; ext ζ; simp; ring
  · rw [← integral_smul]; refine integral_congr_ae (.of_forall fun ζ => ?_); simp [smul_comm ζ c]; ring
  · rw [← mul_div_assoc, ← integral_const_mul]; dsimp only; congr 2; ext ζ; simp [smul_comm ζ c]; ring
  have := (gauss_bound (f := fun ζ => φ (y.1 + ζ • y.2 + (u.1 + ζ • u.2)) - φ (y.1 + ζ • y.2) - f₁ (y.1 + ζ • y.2) (u.1 + ζ • u.2) -
    f₂ (y.1 + ζ • y.2) (u.1 + ζ • u.2) (u.1 + ζ • u.2) / 2) (by fun_prop) 3 fun ζ => (b _ _).2.2.trans (le u ζ 3)).2
  refine (le_of_eq_of_le ?_ this).trans_eq (by ring)
  have j := (integrable_blur h (y + u).1 (y + u).2).sub' (integrable_blur h y.1 y.2)
  simp only [LinearMap.coe_mk, AddHom.coe_mk, blur_eq]
  rw [← integral_sub (integrable_blur h _ _) (integrable_blur h _ _), ← integral_sub j (i1 u), ← integral_div, ← integral_sub (j.sub' (i1 u)) ((i2 u).div_const 2)]
  congr 2; ext ζ
  rw [Prod.fst_add, Prod.snd_add, smul_add, add_add_add_comm]; ring

theorem cubic_blur_smul (h : Bump φ) : ∃ C ≥ 0, ∀ r E : ℝ, 0 ≤ r → r ≤ E → 1 ≤ E → Cubic (fun y : Vec n × Vec n => blur φ y.1 (r • y.2)) (C * E ^ 3) := by
  obtain ⟨C, z, c⟩ := cubic_blur h
  refine ⟨C, z, fun r E a b e => ?_⟩
  have := c.comp (K := E) z (LinearMap.prodMap (.id : Vec n →ₗ[ℝ] Vec n) (r • (.id : Vec n →ₗ[ℝ] Vec n)))
  simp only [LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.smul_apply] at this
  refine this fun v => norm_prod_le_iff.2 ⟨?_, ?_⟩
  · exact (norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg _) e)
  · change ‖r • v.2‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg a]; gcongr; exact norm_snd_le v

theorem blur_far (h : Bump φ) (N : ℕ) : ∃ R, ∃ C ≥ 0, ∀ v P, R ≤ ‖v‖ → |blur φ v P| ≤ C * (‖P‖ / ‖v‖) ^ N := by
  obtain ⟨C, z, b⟩ := exists_abs_le h
  obtain ⟨R, r, hR⟩ := h.exists_radius
  refine ⟨2 * R, C * 2 ^ N * moment N, by have := moment_nonneg N; positivity, fun v P l => ?_⟩
  refine (gauss_bound (f := fun ζ => φ (v + ζ • P)) (C := C * 2 ^ N * (‖P‖ / ‖v‖) ^ N) (h.continuous.comp (by fun_prop)) N fun ζ => ?_).2.trans_eq (by ring)
  by_cases e : φ (v + ζ • P) = 0
  · rw [e, abs_zero]; positivity
  rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
  refine (b _).trans (le_mul_of_one_le_right z (one_le_pow₀ ?_))
  have := norm_sub_le (v + ζ • P) (ζ • P)
  rw [add_sub_cancel_right, norm_smul] at this
  rw [div_mul_eq_mul_div, ← mul_div_assoc, one_le_div (by linarith)]
  nlinarith [hR _ e, norm_nonneg P]

theorem blur_early (h : Bump φ) : ∃ C ≥ 0, ∀ v P, |blur φ v P - φ v| ≤ C * ‖P‖ := by
  obtain ⟨C, l⟩ := h.1.lipschitzWith_of_hasCompactSupport h.2 (by simp)
  have := h.continuous
  refine ⟨C * moment 1, mul_nonneg C.2 (moment_nonneg 1), fun v P => ?_⟩
  have := (gauss_bound (f := fun ζ => φ (v + ζ • P) - φ v) (C := C * ‖P‖) (by fun_prop) 1 fun ζ => (l.dist_le_mul _ _).trans (by
    rw [dist_self_add_left, norm_smul, mul_assoc]; gcongr _ * ?_; nlinarith [norm_nonneg P])).2
  simp only [mul_sub] at this
  rwa [integral_sub (integrable_blur h _ _) (integrable_gauss.mul_const _), integral_mul_const, integral_gauss, one_mul, mul_right_comm] at this

theorem abs_blur_le_div_norm_sq (h : Bump φ) : ∃ C ≥ 0, ∀ v, ∀ P ≠ 0, |blur φ v P| ≤ C / ‖P‖ ^ 2 := by
  obtain ⟨C, z, b⟩ := exists_abs_le h
  obtain ⟨R, r, hR⟩ := h.exists_radius
  refine ⟨C * (2 * R) ^ 2 * π, by positivity, fun v P ne => ?_⟩
  by_cases! e : ∀ ζ : ℂ, φ (v + ζ • P) = 0
  · simp [blur, e]; positivity
  obtain ⟨w, e⟩ := e
  rw [blur_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall w (2 * R / ‖P‖))]
  · refine (norm_setIntegral_le_of_norm_le_const (f := fun ζ => gauss ζ * φ (v + ζ • P)) (C := C) measure_closedBall_lt_top fun ζ _ => ?_).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_gauss]; exact (mul_le_of_le_one_left (abs_nonneg _) (gauss_le _)).trans (b _)
    · simp only [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow]
      rw [ENNReal.toReal_ofReal (by positivity)]; simp; ring
  · intro ζ o
    by_contra k
    refine o ((le_div_iff₀ (norm_pos_iff.2 ne)).2 ?_)
    have := norm_sub_le_of_le (hR _ (right_ne_zero_of_mul k)) (hR _ e)
    rwa [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, ← two_mul, ← dist_eq_norm] at this

def gaussianFactor₂ (ξ : FrequencySpace n) (P : Vec n) : ℝ := exp (-((angle ξ P ^ 2 + angle ξ (Complex.I • P) ^ 2) / (4 * π)))

theorem gaussian_factor_pos (ξ : FrequencySpace n) (P) : 0 < gaussianFactor₂ ξ P := exp_pos _

theorem gaussianFactor_le_one (ξ : FrequencySpace n) (P) : gaussianFactor₂ ξ P ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

theorem HasSpectrum.blur {F} (h : HasSpectrum φ F) (P) : HasSpectrum (blur φ · P) fun ξ => gaussianFactor₂ ξ P * F ξ := by
  refine ⟨h.1.bdd_mul (c := 1) (by unfold gaussianFactor₂; fun_prop) (.of_forall fun ξ => by simpa [abs_of_pos (gaussian_factor_pos ξ P)] using gaussianFactor_le_one ξ P), fun v => ?_⟩
  simp only [blur_eq, ← integral_complex_ofReal, Complex.ofReal_mul, h.2, ← integral_const_mul]
  rw [integral_integral_swap]
  · congr 1; ext ξ
    have := integral_gauss_mul_wave_eq_exp ⟨angle ξ P, angle ξ (Complex.I • P)⟩
    rw [Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq] at this
    rw [gaussianFactor₂, ← this, ← integral_mul_const, ← integral_const_mul]
    congr 1; ext ζ
    have e : angle ξ (ζ • P) = ⟪(⟨angle ξ P, angle ξ (Complex.I • P)⟩ : ℂ), ζ⟫ := by
      conv_lhs => rw [← ζ.re_add_im, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
      simp
    rw [map_add, expMulI_add, e]; ring
  · refine ((integrable_gauss.ofReal.mul_prod h.1).bdd_mul (f := fun z : ℂ × FrequencySpace n => expMulI (angle z.2 (v + z.1 • P))) (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop)) (by simp)).congr (.of_forall fun z => mul_left_comm _ _ _)

theorem angle_pow_mul_gaussian_factor_le (K : ℕ) (ξ : FrequencySpace n) (q) {r : ℝ} (h : 0 < r) :
    (4 * angle ξ q ^ 2) ^ K * gaussianFactor₂ ξ (r • q) ≤ (16 * π) ^ K * K.factorial * (r ^ (2 * K))⁻¹ := by
  rw [gaussianFactor₂]
  generalize e : (angle ξ (r • q) ^ 2 + angle ξ (Complex.I • r • q) ^ 2) / (4 * π) = x
  have z : 0 ≤ x := by rw [← e]; positivity
  have l : 4 * angle ξ q ^ 2 ≤ 16 * π * x / r ^ 2 := by
    rw [div_eq_iff (by positivity), map_smul, smul_eq_mul] at e
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (angle ξ (Complex.I • r • q))]
  have := pow_div_factorial_le_exp x z K
  rw [div_le_iff₀ (by positivity)] at this
  calc _ ≤ (16 * π * x / r ^ 2) ^ K * exp (-x) := by gcongr
    _ = (16 * π) ^ K * x ^ K / r ^ (2 * K) * exp (-x) := by rw [div_pow, mul_pow, pow_mul]
    _ ≤ (16 * π) ^ K * (exp x * K.factorial) / r ^ (2 * K) * exp (-x) := by gcongr
    _ = _ := by rw [exp_neg]; field_simp

theorem chord_nonneg (θ : ℝ) : 0 ≤ 2 - 2 * cos θ := by linarith [cos_le_one θ]

theorem exists_chord_le (n : ℕ) : ∃ A ≥ 0, ∀ (ξ : FrequencySpace n) (p q), 2 - 2 * cos (angle ξ p) ≤ 4 * angle ξ q ^ 2 ∨
    2 - 2 * cos (angle ξ p) ≤ ‖q - p‖ ^ 2 * (A * (1 + ‖ξ‖) ^ 2) := by
  refine ⟨4 * ‖angle (n := n)‖ ^ 2, by positivity, fun ξ p q => ?_⟩
  have : |angle ξ (q - p)| ≤ ‖angle (n := n)‖ * (1 + ‖ξ‖) * ‖q - p‖ := abs_apply_le ((angle.le_opNorm ξ).trans (by gcongr; simp)) _
  have := pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [sq_abs, map_sub] at this
  by_contra! h
  nlinarith [one_sub_sq_div_two_le_cos (x := angle ξ p), sq_nonneg (2 * angle ξ q - angle ξ p), h.1, h.2]

theorem blur_regular (h : Regular p K φ) : ∃ C ≥ 0, ∀ v q, ∀ r > (0 : ℝ), |blur φ v (r • q)| ≤ C * ((r ^ (2 * K))⁻¹ + ‖q - p‖ ^ (2 * K)) := by
  obtain ⟨F, rapid, s⟩ := h.exists_spectrum
  obtain ⟨A, a, hA⟩ := exists_chord_le n
  let d := Module.finrank ℝ (FrequencySpace n) + 1
  obtain ⟨C, hC⟩ := rapid (2 * K + d)
  have z : 0 ≤ C := le_trans (by positivity) (hC 0)
  have int : Integrable fun ξ : FrequencySpace n => ((1 + ‖ξ‖) ^ d)⁻¹ :=
    (integrable_one_add_norm (r := d) (by exact_mod_cast Nat.lt_succ_self _)).congr (.of_forall fun ξ => by simp)
  let B := (16 * π) ^ K * K.factorial + A ^ K
  refine ⟨B * C * ∫ ξ : FrequencySpace n, ((1 + ‖ξ‖) ^ d)⁻¹, by positivity, fun v q r hr => ?_⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, (s.blur _).2, mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (int.const_mul _) (.of_forall fun ξ => ?_)
  have c := chord_nonneg (angle ξ p); have e := gaussian_factor_pos ξ (r • q)
  have : (2 - 2 * cos (angle ξ p)) ^ K * gaussianFactor₂ ξ (r • q) ≤ B * ((r ^ (2 * K))⁻¹ + ‖q - p‖ ^ (2 * K)) * (1 + ‖ξ‖) ^ (2 * K) := by
    obtain l | l := hA ξ p q
    · refine le_trans (le_trans (by gcongr) (angle_pow_mul_gaussian_factor_le K ξ q hr)) (le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))))
      exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
    · calc _ ≤ (‖q - p‖ ^ 2 * (A * (1 + ‖ξ‖) ^ 2)) ^ K * 1 := by gcongr; exact gaussianFactor_le_one _ _
        _ = (0 + A ^ K) * (0 + ‖q - p‖ ^ (2 * K)) * (1 + ‖ξ‖) ^ (2 * K) := by simp only [mul_pow, pow_mul]; ring
        _ ≤ _ := by simp only [B]; gcongr <;> positivity
  simp only [norm_mul, norm_expMulI, one_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg c, Real.norm_of_nonneg e.le]
  rw [← mul_assoc, mul_comm (gaussianFactor₂ _ _)]
  refine (mul_le_mul this ((le_div_iff₀' (by positivity)).2 (hC ξ)) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]; field_simp

end FormsAsCovers.Infinity.Unit
