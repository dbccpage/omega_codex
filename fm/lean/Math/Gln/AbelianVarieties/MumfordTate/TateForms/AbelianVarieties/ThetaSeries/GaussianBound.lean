import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

noncomputable def gaussianWeightOneVariable (H a : ℝ) (n : ℤ) : ℝ := Real.exp (-(Real.pi * ((n : ℝ) + a) ^ 2 / H))

lemma gaussianWeightOneVariable_nonneg (H a : ℝ) (n : ℤ) : 0 ≤ gaussianWeightOneVariable H a n := (Real.exp_pos _).le

lemma hasSum_int_geometric_of_lt_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℤ => r ^ n.natAbs) ((1 - r)⁻¹ + r * (1 - r)⁻¹) := by
  apply HasSum.of_nat_of_neg_add_one
  · simpa using hasSum_geometric_of_lt_one h0 h1
  · have := (hasSum_geometric_of_lt_one h0 h1).mul_left r
    convert this using 1
    funext n
    rw [← pow_succ']
    congr 1

lemma two_mul_natAbs_sub_three_le_add_sq (n : ℤ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    2 * (n.natAbs : ℝ) - 3 ≤ ((n : ℝ) + a) ^ 2 := by
  have e : ((n.natAbs : ℕ) : ℝ) = ((n.natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
  rcases le_or_gt 0 n with hn | hn
  · rw [e, Int.natAbs_of_nonneg hn]
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  · rw [e, Int.ofNat_natAbs_of_nonpos hn.le, Int.cast_neg]
    have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [sq_nonneg ((n : ℝ) + 2)]

noncomputable def gaussianSumConstant : ℝ := 4 * Real.exp (3 * Real.pi)

lemma one_le_gaussianSumConstant : 1 ≤ gaussianSumConstant := by
  unfold gaussianSumConstant
  have : 1 ≤ Real.exp (3 * Real.pi) := Real.one_le_exp (by positivity)
  linarith

lemma gaussianWeightOneVariable_le_geometric {H a : ℝ} (hH : 1 ≤ H) (ha0 : 0 ≤ a) (ha1 : a < 1) (n : ℤ) :
    gaussianWeightOneVariable H a n ≤ Real.exp (3 * Real.pi) * Real.exp (-(2 * Real.pi / H)) ^ n.natAbs := by
  unfold gaussianWeightOneVariable
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq := two_mul_natAbs_sub_three_le_add_sq n ha0 ha1
  have hH0 : 0 < H := by linarith
  have hpi := Real.pi_pos
  have key : Real.pi * (2 * (n.natAbs : ℝ) - 3) / H ≤ Real.pi * ((n : ℝ) + a) ^ 2 / H :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hpi.le) hH0.le
  have k2 : 3 * Real.pi / H ≤ 3 * Real.pi := div_le_self (by positivity) hH
  have k3 : Real.pi * (2 * (n.natAbs : ℝ) - 3) / H
      = (n.natAbs : ℝ) * (2 * Real.pi / H) - 3 * Real.pi / H := by
    first | ring1 | (field_simp; ring1) | field_simp
  have k4 : (n.natAbs : ℝ) * -(2 * Real.pi / H) = -((n.natAbs : ℝ) * (2 * Real.pi / H)) := by ring
  rw [k4]
  linarith

lemma gaussianWeightOneVariable_tsum_le_of_mem_Ico {H a : ℝ} (hH : 1 ≤ H) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Summable (gaussianWeightOneVariable H a) ∧ ∑' n, gaussianWeightOneVariable H a n ≤ gaussianSumConstant * H := by
  have hH0 : 0 < H := by linarith
  set c := 2 * Real.pi / H with hc
  have hc0 : 0 < c := by positivity
  set r := Real.exp (-c) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hG := (hasSum_int_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (3 * Real.pi))
  have hle : ∀ n, gaussianWeightOneVariable H a n ≤ Real.exp (3 * Real.pi) * r ^ n.natAbs :=
    fun n => gaussianWeightOneVariable_le_geometric hH ha0 ha1 n
  have hs : Summable (gaussianWeightOneVariable H a) :=
    Summable.of_nonneg_of_le (gaussianWeightOneVariable_nonneg H a) hle hG.summable
  refine ⟨hs, ?_⟩
  have h1 := hasSum_le hle hs.hasSum hG
  have hrc : r * (c + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp c) hr0
    have e : r * Real.exp c = 1 := by rw [hr, ← Real.exp_add]; simp
    linarith
  have e3 : H * (r * c) = 2 * Real.pi * r := by rw [hc]; field_simp
  have e1 : 0 ≤ (H - 1) * (1 - r) := mul_nonneg (by linarith) (by linarith)
  have e2 : 0 ≤ H * (1 - r - r * c) := mul_nonneg hH0.le (by nlinarith)
  have hmain : 1 ≤ 2 * H * (1 - r) := by nlinarith [Real.pi_gt_three]
  have hpos : 0 < 1 - r := by linarith
  have hD : (1 - r)⁻¹ ≤ 2 * H := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]; linarith
  have hD0 : 0 ≤ (1 - r)⁻¹ := (inv_pos.mpr hpos).le
  have hS : (1 - r)⁻¹ + r * (1 - r)⁻¹ ≤ 4 * H := by
    have := mul_le_mul_of_nonneg_right hr1.le hD0
    linarith
  have hE := mul_le_mul_of_nonneg_left hS (Real.exp_pos (3 * Real.pi)).le
  unfold gaussianSumConstant
  linarith

lemma gaussianWeightOneVariable_tsum_le {H : ℝ} (hH : 1 ≤ H) (a : ℝ) :
    Summable (gaussianWeightOneVariable H a) ∧ ∑' n, gaussianWeightOneVariable H a n ≤ gaussianSumConstant * H := by
  obtain ⟨hs, hle⟩ := gaussianWeightOneVariable_tsum_le_of_mem_Ico (a := Int.fract a) hH (Int.fract_nonneg a) (Int.fract_lt_one a)
  have e : gaussianWeightOneVariable H a = gaussianWeightOneVariable H (Int.fract a) ∘ (Equiv.addRight ⌊a⌋) := by
    funext n
    simp only [Function.comp_apply, Equiv.coe_addRight, gaussianWeightOneVariable]
    rw [show ((n : ℝ) + a) = ((n + ⌊a⌋ : ℤ) : ℝ) + Int.fract a by
      push_cast; linarith [Int.floor_add_fract a]]
  rw [e]
  refine ⟨(Equiv.addRight ⌊a⌋).summable_iff.mpr hs, ?_⟩
  rw [Function.comp_def, Equiv.tsum_eq (Equiv.addRight ⌊a⌋) (gaussianWeightOneVariable H (Int.fract a))]
  exact hle

set_option maxHeartbeats 1000000 in
lemma hasSum_pi_prod_of_nonneg (n : ℕ) : ∀ (f : Fin n → ℤ → ℝ) (s : Fin n → ℝ), (∀ i k, 0 ≤ f i k) →
    (∀ i, HasSum (f i) (s i)) → HasSum (fun l : Fin n → ℤ => ∏ i, f i (l i)) (∏ i, s i) := by
  induction n with
  | zero =>
    intro f s _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_single (f := fun _ : Fin 0 → ℤ => (1 : ℝ)) (fun i => i.elim0)
      (fun b' hb' => (hb' (funext fun i => i.elim0)).elim)
  | succ n ih =>
    intro f s hnn hs
    have ih' := ih (fun i => f i.succ) (fun i => s i.succ) (fun i k => hnn _ k) (fun i => hs _)
    have hs0 : HasSum (f 0) (s 0) := hs 0
    have hf0 : 0 ≤ f 0 := by intro k; exact hnn 0 k
    have hg0 : 0 ≤ fun l : Fin n → ℤ => ∏ i : Fin n, f i.succ (l i) := by
      intro l; exact Finset.prod_nonneg fun i _ => hnn _ _
    have hsum : Summable fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) :=
      Summable.mul_of_nonneg (f := f 0) (g := fun l : Fin n → ℤ => ∏ i : Fin n, f i.succ (l i))
        hs0.summable ih'.summable hf0 hg0
    have hprod : HasSum (fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))
        (s 0 * ∏ i : Fin n, s i.succ) := HasSum.mul hs0 ih' hsum
    have key : (fun l : Fin (n + 1) → ℤ => ∏ i, f i (l i)) ∘ (Fin.consEquiv fun _ : Fin (n + 1) => ℤ)
        = fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      funext p
      simp only [Function.comp_apply, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
    rw [Fin.prod_univ_succ, ← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).hasSum_iff, key]
    exact hprod

lemma gaussian_sum_bound {H : ℝ} (hH : 1 ≤ H) (a : Fin g → ℝ) :
    HasSum (fun l : Fin g → ℤ => ∏ i, gaussianWeightOneVariable H (a i) (l i)) (∏ i, ∑' n, gaussianWeightOneVariable H (a i) n) ∧
    ∏ i, ∑' n, gaussianWeightOneVariable H (a i) n ≤ (gaussianSumConstant * H) ^ g := by
  refine ⟨hasSum_pi_prod_of_nonneg g _ _ (fun i k => gaussianWeightOneVariable_nonneg _ _ _)
    (fun i => (gaussianWeightOneVariable_tsum_le hH (a i)).1.hasSum), ?_⟩
  calc ∏ i, ∑' n, gaussianWeightOneVariable H (a i) n ≤ ∏ _i : Fin g, gaussianSumConstant * H :=
        Finset.prod_le_prod₀ (fun i _ => tsum_nonneg fun n => gaussianWeightOneVariable_nonneg _ _ _)
          (fun i _ => (gaussianWeightOneVariable_tsum_le hH (a i)).2)
    _ = (gaussianSumConstant * H) ^ g := by simp

lemma gaussianWeightOneVariable_shift_le {H a a0 : ℝ} (hH : 1 ≤ H) (ha : |a - a0| ≤ 1) (n : ℤ) :
    gaussianWeightOneVariable H a n ≤ Real.exp Real.pi * gaussianWeightOneVariable (2 * H) a0 n := by
  unfold gaussianWeightOneVariable
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hH0 : 0 < H := by linarith
  have hpi := Real.pi_pos
  have h1 : ((n : ℝ) + a0) ^ 2 ≤ 2 * ((n : ℝ) + a) ^ 2 + 2 * (a - a0) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) + a + (a - a0))]
  have h2 : (a - a0) ^ 2 ≤ 1 := by
    have := abs_le.mp ha; nlinarith
  have h4 : Real.pi * ((n : ℝ) + a0) ^ 2 ≤ 2 * Real.pi * ((n : ℝ) + a) ^ 2 + 2 * Real.pi * H := by
    have := mul_le_mul_of_nonneg_left h1 hpi.le
    nlinarith
  have h3 : Real.pi * ((n : ℝ) + a0) ^ 2 / (2 * H) ≤ Real.pi * ((n : ℝ) + a) ^ 2 / H + Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    have e : (Real.pi * ((n : ℝ) + a) ^ 2 / H + Real.pi) * (2 * H)
        = 2 * Real.pi * ((n : ℝ) + a) ^ 2 + 2 * Real.pi * H := by first | ring1 | (field_simp; ring1) | field_simp
    rw [e]; exact h4
  linarith

lemma mul_exp_neg_le_exp_neg_half {H T : ℝ} (hH : 0 < H) (hT : 0 ≤ T) :
    T * Real.exp (-(Real.pi * T / (2 * H))) ≤ 4 * H / Real.pi * Real.exp (-(Real.pi * T / (4 * H))) := by
  have hpi := Real.pi_pos
  have e1 : Real.pi * T / (2 * H) = Real.pi * T / (4 * H) + Real.pi * T / (4 * H) := by
    first | ring1 | (field_simp; ring1) | field_simp
  have e2 : T = 4 * H / Real.pi * (Real.pi * T / (4 * H)) := by field_simp
  set y := Real.pi * T / (4 * H) with hy
  have hy0 : 0 ≤ y := by positivity
  rw [e1, neg_add, Real.exp_add]
  conv_lhs => rw [e2]
  have h1 : y * Real.exp (-y) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp y]
  have hk : 0 ≤ 4 * H / Real.pi := by positivity
  have hey : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
  calc 4 * H / Real.pi * y * (Real.exp (-y) * Real.exp (-y))
        = 4 * H / Real.pi * (y * Real.exp (-y)) * Real.exp (-y) := by ring
    _ ≤ 4 * H / Real.pi * 1 * Real.exp (-y) := by gcongr
    _ = 4 * H / Real.pi * Real.exp (-y) := by ring

def shiftedIntegerVector (l : Fin g → ℤ) (a : Fin g → ℝ) : Fin g → ℝ := fun i => (l i : ℝ) + a i

lemma intVector_add_realVector_eq_shifted (l : Fin g → ℤ) (a : Fin g → ℝ) : zc l + rc a = rc (shiftedIntegerVector l a) := by
  funext i; simp [zc, rc, shiftedIntegerVector]

lemma theta_linear_part_im_eq_zero (l : Fin g → ℤ) (a b : Fin g → ℝ) : (((2 : ℂ) • zc l + rc a) ⬝ᵥ rc b).im = 0 := by
  simp [dotProduct, zc, rc, Complex.im_sum]

lemma im_real_quadratic_form (t : Fin g → ℝ) (Ω : Mat ℂ g) :
    (rc t ⬝ᵥ Ω *ᵥ rc t).im = t ⬝ᵥ Ω.map im *ᵥ t := by
  simp only [dotProduct, mulVec, rc, Matrix.map_apply, Complex.im_sum, Complex.im_ofReal_mul,
    Complex.im_mul_ofReal]

lemma re_pi_mul_I_mul (z : ℂ) : ((Real.pi : ℂ) * I * z).re = -(Real.pi * z.im) := by
  simp [Complex.mul_re, Complex.mul_im]

lemma norm_cexp_quadratic_form (Ω : Mat ℂ g) (t : Fin g → ℝ) (w : ℂ) (hw : w.im = 0) :
    ‖cexp (Real.pi * I * (rc t ⬝ᵥ Ω *ᵥ rc t + w))‖ = Real.exp (-(Real.pi * (t ⬝ᵥ Ω.map im *ᵥ t))) := by
  rw [Complex.norm_exp, re_pi_mul_I_mul, Complex.add_im, hw, add_zero, im_real_quadratic_form]

lemma dotProduct_self_eq_sum_sq (t : Fin g → ℝ) : t ⬝ᵥ t = ∑ i, t i ^ 2 := by simp [dotProduct, sq]

lemma exp_neg_im_form_le_exp_neg_dotProduct {H : ℝ} (hH : 0 < H) {Ω : Mat ℂ g} (h : Reg H Ω) (t : Fin g → ℝ) :
    Real.exp (-(Real.pi * (t ⬝ᵥ Ω.map im *ᵥ t))) ≤ Real.exp (-(Real.pi * (t ⬝ᵥ t) / H)) := by
  apply Real.exp_le_exp.mpr
  have h1 := h t
  have h2 : t ⬝ᵥ t / H ≤ t ⬝ᵥ Ω.map im *ᵥ t := by rw [div_le_iff₀ hH]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
  rw [mul_div_assoc]; linarith

lemma exp_neg_dotProduct_eq_prod_gaussianWeight (H : ℝ) (a : Fin g → ℝ) (l : Fin g → ℤ) :
    Real.exp (-(Real.pi * (shiftedIntegerVector l a ⬝ᵥ shiftedIntegerVector l a) / H)) = ∏ i, gaussianWeightOneVariable H (a i) (l i) := by
  unfold gaussianWeightOneVariable
  rw [← Real.exp_sum]
  congr 1
  rw [dotProduct_self_eq_sum_sq, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  rfl

lemma norm_theta_term_le_prod_gaussianWeight {H : ℝ} (hH : 0 < H) {Ω : Mat ℂ g} (h : Reg H Ω) (a b : Fin g → ℝ)
    (l : Fin g → ℤ) :
    ‖cexp (Real.pi * I * ((zc l + rc a) ⬝ᵥ Ω *ᵥ (zc l + rc a) + ((2 : ℂ) • zc l + rc a) ⬝ᵥ rc b))‖
      ≤ ∏ i, gaussianWeightOneVariable H (a i) (l i) := by
  rw [intVector_add_realVector_eq_shifted l a, norm_cexp_quadratic_form _ _ _ (theta_linear_part_im_eq_zero l a b), ← exp_neg_dotProduct_eq_prod_gaussianWeight]
  exact exp_neg_im_form_le_exp_neg_dotProduct hH h _

end MumfordTateTateForms
