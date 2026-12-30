import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.Holomorphy
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.GaussianBound

open Complex Matrix

namespace MumfordTateTateForms.AH.Je

variable {g : ℕ} {H : ℝ}

abbrev JE (g : ℕ) := (Fin g → Fin g → ℂ) × (Fin g → ℂ)
def l1 (t : Fin g → ℝ) : ℝ := ∑ i, |t i|
noncomputable def gw (H K : ℝ) (t : Fin g → ℝ) : ℝ := Real.exp (K * l1 t - Real.pi * (t ⬝ᵥ t) / H)
noncomputable def lam (t : Fin g → ℝ) : JE g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun z => Real.pi * I * (rc t ⬝ᵥ of z.1 *ᵥ rc t + 2 * (rc t ⬝ᵥ z.2))
    map_add' := fun z z' => by
      rw [Prod.fst_add, Prod.snd_add, ← of_add_of, add_mulVec, dotProduct_add, dotProduct_add]; ring
    map_smul' := fun c z => by
      rw [Prod.smul_fst, Prod.smul_snd, ← smul_of, smul_mulVec, dotProduct_smul, dotProduct_smul]
      simp only [smul_eq_mul, RingHom.id_apply]; ring }
theorem lam_apply (t : Fin g → ℝ) (z) :
    lam t z = Real.pi * I * (rc t ⬝ᵥ of z.1 *ᵥ rc t + 2 * (rc t ⬝ᵥ z.2)) := rfl
noncomputable def trm (L : List (Fin g)) (y : Fin (g + g) → ℝ) (l : Fin g → ℤ) (z : JE g) : ℂ :=
  (L.map fun i => 2 * Real.pi * I * shiftedIntegerVector l (fs y) i).prod * exp (lam (shiftedIntegerVector l (fs y)) z
    + Real.pi * I * (((2 : ℂ) • zc l + rc (fs y)) ⬝ᵥ rc (sn y)))
noncomputable def ser (L : List (Fin g)) (y : Fin (g + g) → ℝ) (z : JE g) : ℂ := ∑' l, trm L y l z

theorem l1_nonneg (t : Fin g → ℝ) : 0 ≤ l1 t := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem exists_tsum_shiftedIntegerVector_le (hH : 1 ≤ H) (K : ℝ) : ∃ C : ℝ, ∀ a : Fin g → ℝ,
    Summable (fun l => gw H K (shiftedIntegerVector l a)) ∧ ∑' l, gw H K (shiftedIntegerVector l a) ≤ C := by
  refine ⟨Real.exp (∑ _i : Fin g, K ^ 2 * H) * (gaussianSumConstant * (2 * H)) ^ g, fun a => ?_⟩
  obtain ⟨h, b⟩ := gaussian_sum_bound (H := 2 * H) (by linarith) a
  have h' := h.mul_left (Real.exp (∑ _i : Fin g, K ^ 2 * H))
  have le : ∀ l, gw H K (shiftedIntegerVector l a) ≤
      Real.exp (∑ _i : Fin g, K ^ 2 * H) * ∏ i, gaussianWeightOneVariable (2 * H) (a i) (l i) := fun l => by
    rw [← exp_neg_dotProduct_eq_prod_gaussianWeight, ← Real.exp_add, gw, dotProduct_self_eq_sum_sq, l1]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Real.exp_le_exp.2 (Finset.sum_le_sum fun i _ => ?_)
    rw [← sq_abs]
    generalize |shiftedIntegerVector l a i| = x
    obtain ⟨s, rfl⟩ : ∃ s, x = s * H := ⟨x / H, by field_simp⟩
    have e1 : Real.pi * (s * H) ^ 2 / H = Real.pi * s ^ 2 * H := by field_simp
    have e2 : Real.pi * (s * H) ^ 2 / (2 * H) = Real.pi * s ^ 2 * H / 2 := by field_simp
    have : 0 ≤ (K ^ 2 - K * s + Real.pi * s ^ 2 / 2) * H := mul_nonneg
      (by nlinarith [sq_nonneg (K - s), sq_nonneg K, sq_nonneg s, Real.pi_gt_three]) (by linarith)
    rw [e1, e2]; linarith
  have s := Summable.of_nonneg_of_le (fun l => (Real.exp_pos _).le) le h'.summable
  exact ⟨s, (hasSum_le le s.hasSum h').trans (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le)⟩

theorem dot_le (t : Fin g → ℝ) (v : Fin g → ℂ) : ‖rc t ⬝ᵥ v‖ ≤ l1 t * ‖v‖ := by
  rw [l1, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_mul, rc, norm_real, Real.norm_eq_abs]
  gcongr; exact norm_le_pi_norm v i

theorem lam_le (t : Fin g → ℝ) : ‖lam t‖ ≤ 4 * Real.exp (2 * l1 t) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have h0 := l1_nonneg t
  have hz := norm_nonneg z
  have a : ‖of z.1 *ᵥ rc t‖ ≤ l1 t * ‖z‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [show (of z.1 *ᵥ rc t) i = rc t ⬝ᵥ z.1 i from dotProduct_comm _ _]
    exact (dot_le _ _).trans (by gcongr; exact (norm_le_pi_norm _ i).trans (norm_fst_le z))
  have b := (dot_le t _).trans (mul_le_mul_of_nonneg_left a h0)
  have c := (dot_le t z.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le z) h0)
  have e := Real.quadratic_le_exp_of_nonneg (x := 2 * l1 t) (by linarith)
  rw [lam_apply, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    mul_assoc]
  refine mul_le_mul Real.pi_le_four ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
  rw [norm_mul, Complex.norm_two]
  nlinarith [mul_le_mul_of_nonneg_right e hz, mul_nonneg (mul_nonneg h0 h0) hz]

theorem norm_thetaTerm_le₂ {L y l} {z : JE g} {b R : ℝ} {n : ℕ} (hL : L.length ≤ n) (hR : ‖z.2‖ ≤ R)
    (h : b + shiftedIntegerVector l (fs y) ⬝ᵥ shiftedIntegerVector l (fs y) / H
      ≤ shiftedIntegerVector l (fs y) ⬝ᵥ (of z.1).map im *ᵥ shiftedIntegerVector l (fs y)) :
    ‖trm L y l z‖ ≤ gw H (8 * n + 8 * R) (shiftedIntegerVector l (fs y)) * Real.exp (-(Real.pi * b)) := by
  rw [trm, norm_mul, norm_exp, add_re, re_pi_mul_I_mul, theta_linear_part_im_eq_zero, lam_apply, re_pi_mul_I_mul, add_im,
    im_real_quadratic_form]
  generalize shiftedIntegerVector l (fs y) = t at h ⊢
  have h0 := l1_nonneg t
  have a : ‖(L.map fun i => 2 * Real.pi * I * t i).prod‖ ≤ Real.exp (8 * L.length * l1 t) := by
    clear hL
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_succ,
        show 8 * (L.length + 1 : ℝ) * l1 t = 8 * l1 t + 8 * L.length * l1 t by ring, Real.exp_add]
      refine mul_le_mul ?_ ih (norm_nonneg _) (Real.exp_pos _).le
      have : |t i| ≤ l1 t := Finset.single_le_sum (f := fun i => |t i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
      simp only [norm_mul, norm_I, norm_real, Complex.norm_two, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      nlinarith [Real.add_one_le_exp (8 * l1 t), Real.pi_le_four, abs_nonneg (t i)]
  refine (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans ?_
  rw [gw, ← Real.exp_add, ← Real.exp_add, mul_div_assoc]
  have c := (abs_le.1 ((abs_im_le_norm _).trans ((dot_le t z.2).trans
    (mul_le_mul_of_nonneg_left hR h0)))).1
  have e : ((2 : ℂ) * (rc t ⬝ᵥ z.2)).im = 2 * (rc t ⬝ᵥ z.2).im := by simp
  have n' : (L.length : ℝ) ≤ n := by exact_mod_cast hL
  rw [e]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le, mul_le_mul_of_nonneg_left c Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.pi_le_four (mul_nonneg h0 ((norm_nonneg _).trans hR)),
    mul_le_mul_of_nonneg_right n' h0]

theorem ser_le (hH : 1 ≤ H) (n : ℕ) : ∃ C : ℝ, ∀ (L y) (Ω : Mat ℂ g) (b : ℝ), L.length ≤ n →
    (∀ l, b + shiftedIntegerVector l (fs y) ⬝ᵥ shiftedIntegerVector l (fs y) / H
      ≤ shiftedIntegerVector l (fs y) ⬝ᵥ Ω.map im *ᵥ shiftedIntegerVector l (fs y)) →
    ‖ser L y (of.symm Ω, 0)‖ ≤ C * Real.exp (-(Real.pi * b)) := by
  obtain ⟨C, hC⟩ := exists_tsum_shiftedIntegerVector_le (g := g) hH (8 * n + 8 * 0)
  exact ⟨C, fun L y Ω b hL h => (tsum_of_norm_bounded ((hC (fs y)).1.hasSum.mul_right _) fun l =>
    norm_thetaTerm_le₂ (z := (of.symm Ω, 0)) hL norm_zero.le (h l)).trans (mul_le_mul_of_nonneg_right (hC _).2 (Real.exp_pos _).le)⟩

theorem reg_div (hH : 1 ≤ H) {Ω : Mat ℂ g} (h : Reg H Ω) (t) :
    0 + t ⬝ᵥ t / H ≤ t ⬝ᵥ Ω.map im *ᵥ t := by
  rw [zero_add, div_le_iff₀' (by linarith)]; exact h t

theorem ser_deriv {z : JE g} (h : Sieg (of z.1)) (L y) : ∃ D : JE g →L[ℂ] ℂ, HasFDerivAt (ser L y) D z ∧
    ∀ k, D (0, Pi.single k 1) = ser (k :: L) y z := by
  obtain ⟨H, hH, hr⟩ := h.exists_reg
  have c : Continuous fun x : JE g => 2 * H * nm (of x.1 - of z.1) :=
    continuous_const.mul (continuous_matrixNorm₃.comp ((continuous_matrix fun i j =>
      (by fun_prop : Continuous fun x : JE g => x.1 i j)).sub continuous_const))
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff_ball.1
    ((c.continuousAt (x := z).eventually_lt continuousAt_const (show _ < (1 : ℝ) by simp [nm])).and
      (continuous_snd.norm.continuousAt (x := z).eventually_lt continuousAt_const (lt_add_one ‖z.2‖)))
  have H2 : 1 ≤ 2 * H := by linarith
  have b : ∀ l, ∀ x ∈ Metric.ball z ε, ‖trm L y l x‖ ≤ _ := fun l x hx =>
    norm_thetaTerm_le₂ le_rfl (hε x hx).2.le (reg_div H2 (hr.near (by linarith) (hε x hx).1.le) _)
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at b
  generalize 8 * (L.length : ℝ) + 8 * (‖z.2‖ + 1) = K at b
  have s := fun K => ((exists_tsum_shiftedIntegerVector_le (g := g) H2 K).choose_spec (fs y)).1
  have b' : ∀ l, ∀ x ∈ Metric.ball z ε, ‖trm L y l x • lam (shiftedIntegerVector l (fs y))‖
      ≤ 4 * gw (2 * H) (K + 2) (shiftedIntegerVector l (fs y)) := fun l x hx => by
    rw [norm_smul]
    refine (mul_le_mul (b l x hx) (lam_le _) (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [gw, gw, mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hz := Metric.mem_ball_self (x := z) e0
  refine ⟨_, hasFDerivAt_tsum_of_isPreconnected ((s _).mul_left 4) Metric.isOpen_ball
    (convex_ball z ε).isPreconnected (fun l x _ => ?_) b' hz
    (.of_norm_bounded (s K) fun l => b l z hz) hz, fun k => ?_⟩
  · have := (((lam (shiftedIntegerVector l (fs y))).hasFDerivAt (x := x)).add_const
      (Real.pi * I * (((2 : ℂ) • zc l + rc (fs y)) ⬝ᵥ rc (sn y)))).cexp.const_mul
      (L.map fun i => 2 * Real.pi * I * shiftedIntegerVector l (fs y) i).prod
    rwa [smul_smul] at this
  · refine ((ContinuousLinearMap.apply ℂ ℂ ((0, Pi.single k 1) : JE g)).map_tsum
      (.of_norm_bounded ((s _).mul_left 4) fun l => b' l z hz)).trans (tsum_congr fun l => ?_)
    have : lam (shiftedIntegerVector l (fs y)) (0, Pi.single k 1) = 2 * Real.pi * I * shiftedIntegerVector l (fs y) k := by
      rw [lam_apply]; simp [rc]; ring
    rw [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, this]
    simp only [trm, List.map_cons, List.prod_cons, smul_eq_mul]; ring

theorem holomorphicTheta_eq_series (Ω : Mat ℂ g) (y v) : hth Ω y v = ser [] y (of.symm Ω, v) :=
  tsum_congr fun l => by
    rw [trm, lam_apply, intVector_add_realVector_eq_shifted, List.map_nil, List.prod_nil, one_mul]
    congr 1; simp only [Equiv.apply_symm_apply]; ring

theorem fold_ser {Ω : Mat ℂ g} (h : Sieg Ω) (y) (L : List (Fin g)) :
    L.foldr pd (hth Ω y) = fun v => ser L y (of.symm Ω, v) := by
  induction L with
  | nil => exact funext (holomorphicTheta_eq_series Ω y)
  | cons k L ih =>
    funext v
    obtain ⟨D, hD, e⟩ := ser_deriv (z := (of.symm Ω, v)) h L y
    rw [List.foldr_cons, ih, pd, ← e]
    exact congrArg (· (Pi.single k 1)) (hD.comp v (hasFDerivAt_prodMk_right _ v)).fderiv

theorem fold_diff {Ω : Mat ℂ g} (h : Sieg Ω) (y) (L : List (Fin g)) :
    Differentiable ℂ (L.foldr pd (hth Ω y)) := fun v => by
  obtain ⟨D, hD, -⟩ := ser_deriv (z := (of.symm Ω, v)) h L y
  rw [fold_ser h]
  exact (hD.comp v (hasFDerivAt_prodMk_right _ v)).differentiableAt

end MumfordTateTateForms.AH.Je
