import Gln.GaussianModel.AllRanks.Ball.Radii

noncomputable section
namespace Grand.Ball.HeatKernel
open Filter Topology Set MeasureTheory Real

variable {ℓ : ℕ} {s t C : ℝ} {f : Euc (Fin ℓ) → ℝ}

theorem pos (p : 0 < t) (x : Euc (Fin ℓ)) : 0 < gaussianDensity t x := by unfold gaussianDensity; positivity
@[fun_prop] theorem continuous (t) : Continuous (gaussianDensity (ℓ := ℓ) t) := by unfold gaussianDensity; fun_prop

theorem integral_eq (p : 0 < t) : ∫ x : Euc (Fin ℓ), gaussianDensity t x = 1 := by
  have := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Euc (Fin ℓ)) (b := (4 * t)⁻¹) (by positivity)
  simp only [neg_mul, inv_mul_eq_div] at this
  simp only [gaussianDensity, integral_const_mul, neg_div, this, finrank_euclideanSpace_fin]
  rw [show π / (4 * t)⁻¹ = 4 * π * t by field_simp, ← rpow_add (by positivity)]; simp

theorem integrable (p : 0 < t) : Integrable (gaussianDensity (ℓ := ℓ) t) := integrable_of_integral_eq_one (integral_eq p)

theorem scale (p : 0 < t) {c : ℝ} (n : c ≠ 0) (f : Euc (Fin ℓ) → ℝ) : ∫ x, gaussianDensity t x * f (c • x) = ∫ x, gaussianDensity (c ^ 2 * t) x * f x := by
  obtain ⟨a, k⟩ : ∃ a, ∀ f : Euc (Fin ℓ) → ℝ, ∫ x, gaussianDensity t x * f (c • x) = a * ∫ x, gaussianDensity (c ^ 2 * t) x * f x := by
    obtain ⟨a, k⟩ : ∃ a, ∀ x : Euc (Fin ℓ), gaussianDensity t x = a * gaussianDensity (c ^ 2 * t) (c • x) :=
      ⟨(4 * π * t) ^ (-(ℓ : ℝ) / 2) / (4 * π * (c ^ 2 * t)) ^ (-(ℓ : ℝ) / 2), fun x => by simp only [gaussianDensity, norm_smul, mul_pow, norm_eq_abs, sq_abs]; field_simp⟩
    exact ⟨a * |(c ^ ℓ)⁻¹|, fun f => by simp [k, mul_assoc, integral_const_mul, Measure.integral_comp_smul volume fun x => gaussianDensity (c ^ 2 * t) x * f x]⟩
  have := k 1
  simp only [Pi.one_apply, mul_one, integral_eq p, integral_eq (show 0 < c ^ 2 * t by positivity)] at this
  rw [k, ← this, one_mul]

theorem normal (p : 0 < t) (f : Euc (Fin ℓ) → ℝ) : ∫ x, gaussianDensity 1 x * f (√t • x) = ∫ x, gaussianDensity t x * f x := by
  rw [scale one_pos (sqrt_pos.2 p).ne', sq_sqrt p.le, mul_one]

theorem semigroup (a : 0 < s) (b : 0 < t) (c : Continuous f) (l : ∀ x, ‖f x‖ ≤ C) : ∫ x, gaussianDensity s x * ∫ y, gaussianDensity t y * f (x + y) = ∫ x, gaussianDensity (s + t) x * f x := by
  obtain ⟨k, e⟩ : ∃ k, ∀ x y : Euc (Fin ℓ), gaussianDensity s x * gaussianDensity t (y - x) = k * gaussianDensity (s + t) y * gaussianDensity (s * t / (s + t)) (x - (s / (s + t)) • y) := by
    refine ⟨(4 * π * s) ^ (-(ℓ : ℝ) / 2) * (4 * π * t) ^ (-(ℓ : ℝ) / 2) / ((4 * π * (s + t)) ^ (-(ℓ : ℝ) / 2) * (4 * π * (s * t / (s + t))) ^ (-(ℓ : ℝ) / 2)), fun x y => ?_⟩
    rw [mul_assoc (_ / _)]; simp only [gaussianDensity, mul_mul_mul_comm _ (rexp _), ← exp_add]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ (by positivity)]; congr 2
    simp only [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs, real_inner_comm x y]; field_simp; ring
  have key {f : Euc (Fin ℓ) → ℝ} {C} (c : Continuous f) (l : ∀ x, ‖f x‖ ≤ C) : ∫ x, gaussianDensity s x * ∫ y, gaussianDensity t y * f (x + y) = k * ∫ x, gaussianDensity (s + t) x * f x := calc
    _ = ∫ x, ∫ y, gaussianDensity s x * gaussianDensity t (y - x) * f y := by
      congr 1; ext x; rw [eq_comm, ← integral_add_left_eq_self _ x]; simp [mul_assoc, integral_const_mul]
    _ = ∫ y, ∫ x, gaussianDensity s x * gaussianDensity t (y - x) * f y := (integral_integral_swap (f := fun y x => gaussianDensity s x * gaussianDensity t (y - x) * f y)
      (((integrable a).convolution_integrand (.mul ℝ ℝ) (integrable b)).mul_bdd (c.comp continuous_fst).aestronglyMeasurable (.of_forall fun _ => l _))).symm
    _ = _ := by
      simp only [integral_mul_const, e, integral_const_mul, integral_sub_right_eq_self, integral_eq (show 0 < s * t / (s + t) by positivity)]
      simp [mul_assoc, integral_const_mul]
  have := key (f := 1) continuous_const fun _ => le_refl ‖(1 : ℝ)‖
  simp only [Pi.one_apply, mul_one, integral_eq a, integral_eq b, integral_eq (add_pos a b)] at this
  rw [key c l, ← this, one_mul]

theorem small {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) : ∀ᶠ t in 𝓝[>] 0, ∀ x : Euc (Fin ℓ), δ ≤ ‖x‖ → gaussianDensity t x ≤ ε * gaussianDensity 1 x := by
  filter_upwards [((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ℓ / 2) (δ ^ 2 / 8) (by positivity)).comp tendsto_inv_nhdsGT_zero).eventually_le_const e,
    Ioo_mem_nhdsGT one_half_pos] with t l ⟨p, lt⟩ x big
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (pos one_pos x).le)
  simp only [gaussianDensity, Function.comp, mul_mul_mul_comm _ (rexp _), ← exp_add, mul_one]
  rw [mul_rpow (by positivity) p.le, inv_rpow p.le, ← rpow_neg p.le, ← neg_div, mul_comm (t ^ _)]
  gcongr _ * rexp ?_
  have : δ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
  field_simp; nlinarith

theorem tendsto_shift (c : Continuous f) (l : ∀ x, ‖f x‖ ≤ C) (v : Euc (Fin ℓ)) :
    Tendsto (fun t => (∫ x, gaussianDensity 1 x * f (v + √t • x)) - ∫ x, gaussianDensity 1 x * f (√t • x)) atTop (𝓝 0) := by
  have i := integrable (ℓ := ℓ) one_pos
  have m : Continuous fun w : Euc (Fin ℓ) => ∫ x, min (gaussianDensity 1 (x - w)) (gaussianDensity 1 x) := continuous_of_dominated (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (fun w => .of_forall fun x => (abs_of_pos (lt_min (pos one_pos _) (pos one_pos _))).trans_le (min_le_right ..)) i (.of_forall fun _ => by fun_prop)
  have := ((((m.tendsto _).comp ((tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).smul_const v)).const_mul 2).const_sub 2).mul_const C
  simp only [zero_smul, sub_zero, min_self, integral_eq one_pos, mul_one, sub_self, zero_mul, Function.comp] at this
  refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun t p => ?_) this
  have e : √t • (√t)⁻¹ • v = v := smul_inv_smul₀ (sqrt_pos.2 p).ne' v
  generalize (√t)⁻¹ • v = w at e ⊢
  have j := i.comp_sub_right w
  have k {g : Euc (Fin ℓ) → ℝ} (i : Integrable g volume) : Integrable (fun x => g x * f (√t • x)) volume := i.mul_bdd (c.comp (continuous_const_smul √t)).aestronglyMeasurable (.of_forall fun _ => l _)
  rw [← integral_sub_right_eq_self _ w]; simp only [smul_sub, e, add_sub_cancel]
  rw [← integral_sub (k j) (k i)]
  refine (norm_integral_le_of_norm_le (((j.add i).sub ((j.inf i).const_mul 2)).mul_const C) (.of_forall fun x => ?_)).trans_eq ?_
  · rw [← sub_mul]; exact norm_mul_le_of_le (by simp; grind) (l _)
  · rw [integral_mul_const, integral_sub' (j.add i) ((j.inf i).const_mul 2), integral_add' j i, integral_sub_right_eq_self, integral_eq one_pos, integral_const_mul]; norm_num

end Grand.Ball.HeatKernel
