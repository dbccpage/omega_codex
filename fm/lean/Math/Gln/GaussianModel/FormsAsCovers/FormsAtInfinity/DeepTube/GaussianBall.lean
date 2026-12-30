import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.EntryExitFunction

noncomputable section

namespace FormsAsCovers.Infinity.Deep

open Grand Grand.Entry Tests.Flat Set Filter MeasureTheory Real WithLp
open Grand.BallForms (gauss)
open Matrix hiding vec

variable {n : ℕ} {w r x : ℝ} {g : Label n} {H q q' : Matrix (Fin n) (Fin n) ℝ}

def bell (q : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℝ) : ℝ := exp (-π * k ⬝ᵥ q *ᵥ k)

@[fun_prop] theorem continuous_bell : Continuous (bell q) := by unfold bell; fun_prop

theorem bell_mem (h : q.PosSemidef) (k) : bell q k ∈ Icc 0 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by simp [pi_nonneg]) (by simpa using h.dotProduct_mulVec_nonneg k))⟩

theorem integral_cos_gauss (h : q.PosSemidef) (k : Fin n → ℝ) (θ : ℝ) : ∫ v, cos (2 * π * k ⬝ᵥ v.ofLp + θ) ∂gauss q = bell q k * cos θ := by
  have := integral_inner_gauss h (toLp 2 k) (f := fun x => cos (2 * π * x + θ)) (by fun_prop)
  simp only [inner_eq_dot] at this
  have sq := sq_sqrt (show 0 ≤ k ⬝ᵥ q *ᵥ k by simpa using h.dotProduct_mulVec_nonneg k)
  rw [this, bell]
  generalize √(k ⬝ᵥ q *ᵥ k) = a at sq ⊢
  have e : ∫ x : ℝ, Complex.exp ((2 * π * (a * x) + θ : ℝ) * .I) ∂normal = (exp (-π * a ^ 2) : ℝ) * Complex.exp (θ * .I) := by
    have := congrArg (· * Complex.exp (θ * .I)) (ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := (2 * π)⁻¹.toNNReal) (2 * π * a))
    simp only [charFun_apply_real, ← integral_mul_const, ← Complex.exp_add, Complex.ofReal_exp] at this ⊢
    convert this using 2
    · ext; push_cast; ring_nf
    · rw [coe_toNNReal _ (by positivity)]; push_cast; field_simp; ring
  have i : Integrable (fun x : ℝ => Complex.exp ((2 * π * (a * x) + θ : ℝ) * .I)) normal :=
    .of_bound (by fun_prop) 1 (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have := integral_re i
  simpa only [e, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, sq] using this

theorem exists_sqrt (h : q.PosSemidef) : ∃ R : (Fin n → ℝ) →L[ℝ] Euc (Fin n), (∀ k, k ⬝ᵥ q *ᵥ k = ‖R k‖ ^ 2) ∧ ∀ k, ‖R k‖ ≤ n * √q.trace * ‖k‖ := by
  obtain ⟨R, e : ∀ k, k ⬝ᵥ q *ᵥ k = _⟩ := exists_root (⟨1, q, q, le_rfl, h, h, by simpa using PosDef.one.posSemidef_add h⟩ : BallForms n n)
  refine ⟨R.toContinuousLinearMap, e, fun k => ?_⟩
  have le i : ‖k i • R (Pi.single i 1)‖ ≤ ‖k‖ * √q.trace := by
    grw [norm_smul, norm_le_pi_norm k i]; gcongr
    exact le_sqrt_of_sq_le (by simpa [← e, trace] using Finset.single_le_sum (f := fun i => q i i) (fun _ _ => h.diag_nonneg) (Finset.mem_univ i))
  have := norm_sum_le_of_le .univ fun i _ => le i
  simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ'] at this
  exact this.trans_eq (by simp; ring)

theorem mul_exp_le (a : ℝ) : |a| * exp (-π * a ^ 2) ≤ 1 := by
  rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (exp_pos _)]
  nlinarith [add_one_le_exp (π * a ^ 2), sq_abs a, two_le_pi, sq_nonneg (|a| - 1), abs_nonneg a]

theorem exp_sub_le (a b : Euc (Fin n)) : |exp (-π * ‖a‖ ^ 2) - exp (-π * ‖b‖ ^ 2)| ≤ 8 * ‖a - b‖ := by
  grw [← abs_norm_sub_norm_le a b]
  refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun a : ℝ => exp (-π * a ^ 2))
    (fun a _ => ((hasDerivAt_pow 2 a).const_mul (-π)).exp.hasDerivWithinAt) (fun a _ => ?_) trivial trivial
  have := mul_exp_le a
  simp only [norm_eq_abs, abs_mul, abs_neg, abs_exp, abs_of_pos pi_pos, Nat.abs_cast, Nat.add_one_sub_one, pow_one]
  push_cast; nlinarith [pi_le_four, pi_pos]

def frequencyWeight₂ (H q q' : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℝ) : ℝ := ∫ η, bell q' ((η.ofLp + k) ᵥ* H) ∂gauss q

theorem frequencyWeight_nonneg (k) : 0 ≤ frequencyWeight₂ H q q' k := integral_nonneg fun _ => (exp_pos _).le

theorem integral_bell_cos (h : q.PosSemidef) (h' : q'.PosSemidef) (k θ) :
    ∫ v, bell q (H *ᵥ v.ofLp) * cos (2 * π * k ⬝ᵥ H *ᵥ v.ofLp + θ) ∂gauss q' = frequencyWeight₂ H q q' k * cos θ := by
  simp only [← integral_cos_gauss h, frequencyWeight₂, ← integral_mul_const, ← integral_cos_gauss h']
  rw [integral_integral_swap (integrable_of_abs_le (by unfold Function.uncurry; fun_prop) fun _ => abs_cos_le_one _)]
  refine integral_congr_ae (.of_forall fun η => integral_congr_ae (.of_forall fun v => congrArg cos ?_))
  rw [← dotProduct_mulVec, add_dotProduct, dotProduct_comm η.ofLp]; ring

variable (w g H q q') in
def level (x : ℝ) (u : Fin n → ℝ) : ℝ := ∫ v, teeth w g (fun t => bell q (exp (-x) • int t)) (u - exp x • v.ofLp) ∂gauss q'

variable (w g H q q') in
def frozen (x : ℝ) (u : Fin n → ℝ) : ℝ := ∫ v, bell q (H *ᵥ v.ofLp) * teeth w g 1 (u - exp x • v.ofLp) ∂gauss q'

theorem Fine.teeth_mem (F : Fine w g) {a} (h : ∀ t, a t ∈ Icc 0 1) (u) : teeth w g a u ∈ Icc 0 1 :=
  let ⟨_, e⟩ := F.exists_teeth u; e a ▸ unitInterval.mul_mem (h _) (β_mem F.pos _)

theorem abs_le_of_mem (h : x ∈ Icc (0 : ℝ) 1) : |x| ≤ 1 := (abs_of_nonneg h.1).trans_le h.2

theorem Fine.hasSum_frozen (F : Fine w g) (inv : ∀ v, comb g (H *ᵥ v) = v) (h : q.PosSemidef) (h' : q'.PosSemidef) (x s) :
    HasSum (fun l => frequencyWeight₂ H q q' (exp x • int l) * (coef w g l * cos (2 * π * s ⬝ᵥ int l))) (frozen w g H q q' x (comb g s)) := by
  have one : Summable (coef w g) := by simpa using (F.poisson.2 0).summable
  refine (hasSum_integral_of_dominated_convergence (μ := gauss q') (fun l _ => coef w g l)
    (F := fun l v => coef w g l * (bell q (H *ᵥ v.ofLp) * cos (2 * π * (exp x • int l) ⬝ᵥ H *ᵥ v.ofLp + -(2 * π * s ⬝ᵥ int l))))
    (fun _ => Continuous.aestronglyMeasurable (by fun_prop)) (fun l => .of_forall fun v => ?_) (.of_forall fun _ => one) (integrable_const _)
    (.of_forall fun v => ?_)).congr_fun fun l => by rw [integral_const_mul, integral_bell_cos h h', cos_neg]; ring
  · grw [norm_eq_abs, abs_mul, abs_mul, abs_cos_le_one, abs_le_of_mem (bell_mem h _), abs_of_nonneg (F.poisson.1 l)]; simp
  · have := (F.poisson.2 (s - exp x • H *ᵥ v.ofLp)).mul_left (bell q (H *ᵥ v.ofLp))
    rw [map_sub, map_smul, inv] at this
    refine this.congr_fun fun l => ?_
    rw [← cos_neg, sub_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm (int l)]; ring_nf

variable (n) in
theorem exists_first : ∃ C > (0 : ℝ), ∀ {q : Matrix (Fin n) (Fin n) ℝ} {f f' : Euc (Fin n) → ℝ} {K : ℝ}, q.PosSemidef → Continuous f → Continuous f' →
    (∀ v, f v ∈ Icc 0 1) → (∀ v, f' v ∈ Icc 0 1) → 0 ≤ K → (∀ v, |f v - f' v| ≤ K * ‖v‖) → |∫ v, f v ∂gauss q - ∫ v, f' v ∂gauss q| ≤ K * (C * √q.trace) := by
  obtain ⟨C, p, e⟩ := exists_abs_integral_le n 1
  refine ⟨C, p, fun h c c' m m' k l => ?_⟩
  rw [← integral_sub (integrable_of_abs_le c fun _ => abs_le_of_mem (m _)) (integrable_of_abs_le c' fun _ => abs_le_of_mem (m' _))]
  simpa using e h k (by simpa using l)

theorem abs_mean_sub {f f' : Euc (Fin n) → ℝ} {K : ℝ} (c : Continuous f) (c' : Continuous f') (m : ∀ v, f v ∈ Icc 0 1) (m' : ∀ v, f' v ∈ Icc 0 1)
    (l : ∀ v, |f v - f' v| ≤ K) : |∫ v, f v ∂gauss q - ∫ v, f' v ∂gauss q| ≤ K := by
  rw [← integral_sub (integrable_of_abs_le c fun _ => abs_le_of_mem (m _)) (integrable_of_abs_le c' fun _ => abs_le_of_mem (m' _))]
  simpa using norm_integral_le_of_norm_le_const (μ := gauss q) (.of_forall fun v => (norm_eq_abs _).trans_le (l v))

variable (n) in
theorem exists_early : ∃ C ≥ (0 : ℝ), ∀ {w} {g : Label n} {q q'}, Fine w g → q.PosSemidef → q'.PosSemidef → ∀ x u,
    |level w g q q' x u - teeth w g (fun t => bell q (exp (-x) • int t)) u| ≤ C * √√q'.trace / √w * exp (x / 2) := by
  obtain ⟨C, p, e⟩ := exists_first n
  obtain ⟨K, L⟩ := lipschitz_β n one_pos
  refine ⟨√(K * C), sqrt_nonneg _, fun {w g q q'} F h h' x u => ?_⟩
  have hw := F.pos
  unfold level
  have mem t := bell_mem h (exp (-x) • int t)
  generalize ea : (fun t => bell q (exp (-x) • int t)) = a
  replace mem : ∀ t, a t ∈ Icc 0 1 := ea ▸ mem
  have lip u v : teeth w g a u - teeth w g a v ≤ K / w * dist u v := by
    obtain ⟨t, e⟩ := F.exists_teeth u
    have s (v : Fin n → ℝ) : β w v = β 1 (w⁻¹ • v) := round_apply hw.ne' _
    grw [e, ← F.le_teeth (fun t => (mem t).1) v t, ← mul_sub, le_abs_self (_ * _), abs_mul, abs_le_of_mem (mem t), ← Real.dist_eq, s, s, L.dist_le_mul]
    rw [dist_smul₀, dist_sub_left]
    simp [abs_of_pos hw, div_eq_mul_inv, mul_assoc]
  have c : Continuous fun v : Euc (Fin n) => teeth w g a (u - exp x • v.ofLp) := (F.continuous_teeth a).comp (by fun_prop)
  have b₁ := e (K := K / w * exp x) h' c continuous_const (fun _ => F.teeth_mem mem _) (fun _ => F.teeth_mem mem u) (by positivity) fun v => by
    have : dist (u - exp x • v.ofLp) u ≤ exp x * ‖v‖ := by simp [norm_smul, exp_pos, norm_ofLp_le]
    grw [mul_assoc, ← this]
    exact abs_sub_le_iff.2 ⟨lip _ _, dist_comm u _ ▸ lip _ _⟩
  have b₂ := abs_mean_sub (q := q') (K := 1) c continuous_const (fun _ => F.teeth_mem mem _) (fun _ => F.teeth_mem mem u) fun v =>
    Real.dist_le_of_mem_Icc_01 (F.teeth_mem mem _) (F.teeth_mem mem u)
  simp only [integral_const, probReal_univ, one_smul] at b₁ b₂
  rw [exp_half, ← sqrt_mul (by positivity), ← sqrt_div (by positivity), ← sqrt_mul (by positivity)]
  exact le_sqrt_of_sq_le ((pow_le_of_le_one (abs_nonneg _) b₂ two_ne_zero).trans (b₁.trans_eq (by ring)))

theorem Fine.late (F : Fine w g) (inv : ∀ v, comb g (H *ᵥ v) = v) (h : q.PosSemidef) (x u) :
    |level w g q q' x u - frozen w g H q q' x u| ≤ 16 * n * √q.trace * (1 + ‖u‖) * exp (-x) := by
  have c a : Continuous fun v : Euc (Fin n) => teeth w g a (u - exp x • v.ofLp) := (F.continuous_teeth a).comp (by fun_prop)
  obtain ⟨R, eR, lR⟩ := exists_sqrt h
  refine abs_mean_sub (c _) (.mul (by fun_prop) (c _)) (fun _ => F.teeth_mem (fun _ => bell_mem h _) _)
    (fun _ => unitInterval.mul_mem (bell_mem h _) (F.teeth_mem (by simp) _)) fun v => ?_
  obtain ⟨t, e⟩ := F.exists_teeth (u - exp x • v.ofLp)
  rw [e, e, Pi.one_apply, one_mul, ← sub_mul]
  obtain l | l := le_or_gt w ‖comb g (int t) - (u - exp x • v.ofLp)‖
  · rw [β_eq_zero F.pos l, mul_zero, abs_zero]; positivity
  have a : ‖int t + exp x • H *ᵥ v.ofLp‖ ≤ 2 * (1 + ‖u‖) := by
    have := (norm_comb F.near (int t + exp x • H *ᵥ v.ofLp)).1
    rw [map_add, map_smul, inv] at this
    rw [sub_sub_eq_add_sub] at l
    linarith [this.trans (norm_le_norm_add_norm_sub' _ u), F.le, norm_nonneg u]
  have b : exp (-x) • int t + H *ᵥ v.ofLp = exp (-x) • (int t + exp x • H *ᵥ v.ofLp) := by simp [smul_smul, ← exp_add]
  grw [abs_mul, abs_le_of_mem (β_mem F.pos _), bell, bell, eR, eR, ← norm_neg (R (H *ᵥ _)), exp_sub_le, sub_neg_eq_add, ← map_add, lR, b, norm_smul, a]
  simp; linarith

end FormsAsCovers.Infinity.Deep
