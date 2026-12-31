import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace ArtinGaloisProofs.MeanSquareLineBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

def f (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

lemma f_pos (x : ℝ) : 0 < f x := by unfold f; positivity

lemma f_neg (x : ℝ) : f (-x) = f x := by simp [f]

lemma continuous_of_polynomialGrowth : Continuous f := by
  unfold f; exact Continuous.inv₀ (by fun_prop) fun x => by positivity

lemma int_f : Integrable f := integrable_inv_one_add_sq

lemma lint_shift (y : ℝ) : ∫⁻ t : ℝ, ENNReal.ofReal (f (t - y)) = ENNReal.ofReal Real.pi := by
  rw [← ofReal_integral_eq_lintegral_ofReal (int_f.comp_sub_right y)
    (Eventually.of_forall fun t => (f_pos _).le), integral_sub_right_eq_self f y]
  congr 1
  exact integral_univ_inv_one_add_sq

lemma rpow_le_f (z : ℂ) {k : ℝ} (hk : k ≤ -2) : (1 + ‖z‖) ^ k ≤ f z.im := by
  have h1 : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  calc (1 + ‖z‖) ^ k ≤ (1 + ‖z‖) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hk
    _ = ((1 + ‖z‖) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by linarith)]; norm_num
    _ ≤ f z.im := by
      apply inv_anti₀ (by positivity)
      nlinarith [Complex.abs_im_le_norm z, norm_nonneg z, abs_nonneg z.im, sq_abs z.im]

lemma eta_anti : Antitone η₀ := fun x y h =>
  Real.smoothTransition.monotone (by linarith)

lemma eta_one {x : ℝ} (h : x ≤ 0) : η₀ x = 1 := Real.smoothTransition.one_of_one_le (by linarith)

lemma eta_zero {x : ℝ} (h : 1 ≤ x) : η₀ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

def ExponentialDifference (L₀ L₁ : ℝ) (z : ℂ) : ℂ := exp (L₁ * z) - exp (L₀ * z)

def ExpSlopeProduct (G : ℂ → ℂ) (L₀ L₁ : ℝ) (z : ℂ) : ℂ := dslope (ExponentialDifference L₀ L₁) 0 z * G z

lemma differentiable_of_differentiable_factor {G : ℂ → ℂ} (hG : Differentiable ℂ G) (L₀ L₁ : ℝ) : Differentiable ℂ (ExpSlopeProduct G L₀ L₁) := by
  have h : Differentiable ℂ (ExponentialDifference L₀ L₁) := by unfold ExponentialDifference; fun_prop
  have h2 : Differentiable ℂ (dslope (ExponentialDifference L₀ L₁) 0) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]
    exact h.differentiableOn
  exact h2.mul hG

lemma Ph_eq_of_ne_zero (G : ℂ → ℂ) (L₀ L₁ : ℝ) {z : ℂ} (hz : z ≠ 0) : ExpSlopeProduct G L₀ L₁ z = ExponentialDifference L₀ L₁ z * (G z / z) := by
  unfold ExpSlopeProduct
  rw [dslope_of_ne _ hz, slope_def_field]
  simp only [ExponentialDifference, mul_zero, exp_zero, sub_self, sub_zero]
  ring

lemma dslope_bd {L₀ L₁ M : ℝ} (h : L₀ ≤ L₁) {z : ℂ} (h0 : |L₀ * z.re| ≤ M) (h1 : |L₁ * z.re| ≤ M) :
    ‖dslope (ExponentialDifference L₀ L₁) 0 z‖ ≤ (L₁ - L₀) * Real.exp M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) h0
  by_cases hz : z = 0
  · subst hz
    rw [dslope_same]
    have hd : HasDerivAt (ExponentialDifference L₀ L₁) ((L₁ : ℂ) - L₀) 0 := by
      have e1 := ((hasDerivAt_id (0 : ℂ)).const_mul (L₁ : ℂ)).cexp
      have e0 := ((hasDerivAt_id (0 : ℂ)).const_mul (L₀ : ℂ)).cexp
      simp only [id, mul_zero, exp_zero, mul_one, one_mul] at e1 e0
      exact e1.sub e0
    rw [hd.deriv, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith [Real.one_le_exp hM]
  · rw [dslope_of_ne _ hz, slope_def_field]
    simp only [ExponentialDifference, mul_zero, exp_zero, sub_self, sub_zero]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hz)]
    have key : ∀ u ∈ Set.Icc L₀ L₁, HasDerivWithinAt (fun u : ℝ => exp ((u : ℂ) * z)) (exp ((u : ℂ) * z) * z) (Set.Icc L₀ L₁) u := by
      intro u _
      have := (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const z
      simpa using this.cexp.hasDerivWithinAt
    have := norm_image_sub_le_of_norm_deriv_le_segment' key (C := Real.exp M * ‖z‖) (by
      intro u hu
      rw [norm_mul, norm_exp]
      gcongr
      simp only [re_ofReal_mul]
      rcases le_total 0 z.re with hr | hr
      · have := le_abs_self (L₁ * z.re)
        nlinarith [hu.2]
      · have := le_abs_self (L₀ * z.re)
        nlinarith [hu.1]) L₁ ⟨h, le_rfl⟩
    linarith

lemma norm_Ph_le_of_re_neg {G : ℂ → ℂ} {L₀ L₁ a : ℝ} (ha : a < 0) (h : L₀ ≤ L₁) {z : ℂ} (hz : z.re = a) :
    ‖ExpSlopeProduct G L₀ L₁ z‖ ≤ 2 * Real.exp (a * L₀) / (-a) * ‖G z‖ := by
  have hz0 : z ≠ 0 := by intro e; subst e; simp at hz; linarith
  rw [Ph_eq_of_ne_zero _ _ _ hz0, norm_mul, norm_div]
  have h1 : ‖ExponentialDifference L₀ L₁ z‖ ≤ 2 * Real.exp (a * L₀) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_exp, norm_exp, re_ofReal_mul, re_ofReal_mul, hz, mul_comm L₀ a]
    have : Real.exp (L₁ * a) ≤ Real.exp (a * L₀) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have h2 : -a ≤ ‖z‖ := by
    have := abs_re_le_norm z; rw [hz, abs_of_neg ha] at this; exact this
  calc _ ≤ (2 * Real.exp (a * L₀)) * (‖G z‖ / (-a)) := by
        refine mul_le_mul h1 ?_ (by positivity) (by positivity)
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) h2
    _ = _ := by ring

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def IsBoundedShortList (l : List (Ptc B)) : Prop := l.length ≤ 2 ∧ ∀ a ∈ l, B.rank a.1 ≤ c.R ∧ B.cond a.1 ≤ W.H c i ∧
  |a.2.re| ≤ 2 * W.ι i ∧ |a.2.im| ≤ 3 * W.H c i

variable {W c i}

lemma admissible_conjList (h4 : W.A4 c) {l : List (Ptc B)} (h : IsBoundedShortList W c i l) : IsBoundedShortList W c i (cjL l) := by
  refine ⟨by simpa [cjL] using h.1, fun a ha => ?_⟩
  simp only [cjL, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  obtain ⟨h1, h2, h3, h4'⟩ := h.2 b hb
  obtain ⟨-, e1, e2, -⟩ := h4.star b.1
  exact ⟨e1 ▸ h1, e2 ▸ h2, by simpa using h3, by simpa using h4'⟩

lemma theta_pos (c : Consts) : 0 < c.ϑ := by unfold Consts.ϑ; positivity

lemma theta_le (c : Consts) : c.ϑ ≤ 1 := by
  unfold Consts.ϑ; rw [div_le_one (by positivity)]; nlinarith

lemma continuousAt_DL (h4 : W.A4 c) {π π' : B.Form} (h : B.rank π ≤ c.R) (h' : B.rank π' ≤ c.R) {x : ℂ}
    (hx : -c.ϑ ≤ x.re) (h0 : x ≠ 0) : ContinuousAt (W.DL π π') x := by
  have hD := (h4.hol π π' h h' x hx).continuousAt
  unfold TowerWithFamilies.DL
  split_ifs with e
  · exact (hD.mul (by fun_prop)).div continuousAt_id h0
  · exact hD

lemma norm_prod_le {α : Type} {M : ℝ} (hM : 1 ≤ M) (F : α → ℂ) (l : List α) (h : ∀ a ∈ l, ‖F a‖ ≤ M) :
    ‖(l.map F).prod‖ ≤ M ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    rw [norm_mul]
    exact mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb])) (norm_nonneg _) (by linarith)

lemma continuousAt_DH (h4 : W.A4 c) {l l' : List (Ptc B)} (hl : ∀ a ∈ l, B.rank a.1 ≤ c.R)
    (hl' : ∀ b ∈ l', B.rank b.1 ≤ c.R) {z : ℂ}
    (h : ∀ a ∈ l, ∀ b ∈ l', -c.ϑ ≤ (z + a.2 + b.2).re ∧ z + a.2 + b.2 ≠ 0) : ContinuousAt (ContinuedListDirichletProduct W l l') z := by
  unfold ContinuedListDirichletProduct
  refine tendsto_list_prod _ fun a ha => ?_
  refine tendsto_list_prod _ fun b hb => ?_
  have := continuousAt_DL h4 (hl a ha) (by rw [(h4.star b.1).2.1]; exact hl' b hb) (h a ha b hb).1 (h a ha b hb).2
  exact this.comp' (f := fun z : ℂ => z + a.2 + b.2) (by fun_prop)

lemma norm_DH_le_polynomial_growth (h4 : W.A4 c) (hC : 0 ≤ c.C) : ∃ Q ≥ (1 : ℝ), ∀ i, 1 ≤ W.H c i → W.ι i ≤ 1 / 4 → ∀ l l', IsBoundedShortList W c i l → IsBoundedShortList W c i l' →
    ∀ z : ℂ, -c.ϑ / 2 ≤ z.re → (∀ a ∈ l, ∀ b ∈ l', -c.ϑ ≤ (z + a.2 + b.2).re ∧ c.ϑ / 4 ≤ ‖z + a.2 + b.2‖) →
    ‖ContinuedListDirichletProduct W l l' z‖ ≤ Q * (W.H c i ^ (3 * (4 * (c.C * c.ϑ + 1)))) * (1 + ‖z‖) ^ (4 * (c.C * c.ϑ + 1)) := by
  obtain ⟨K, hK⟩ := h4.b42 1 one_pos
  set e := c.C * c.ϑ + 1
  have hth := theta_pos c
  have he : 0 ≤ e := by positivity
  set K₁ := max 1 (max K 0 * (1 + 4 / c.ϑ) * 9 ^ e)
  have hK₁ : 1 ≤ K₁ := le_max_left _ _
  refine ⟨K₁ ^ 4, one_le_pow₀ hK₁, fun i hH hι l l' hl hl' z hz hzab => ?_⟩
  set H := W.H c i
  have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  set U := H ^ (3 * e) * (1 + ‖z‖) ^ e with hU
  have hU1 : 1 ≤ U := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hH (by positivity)) (Real.one_le_rpow hz1 he)
  have hf : ∀ a ∈ l, ∀ b ∈ l', ‖W.DL a.1 (B.star b.1) (z + a.2 + b.2)‖ ≤ K₁ * U := by
    intro a ha b hb
    obtain ⟨a1, a2, a3, a4⟩ := hl.2 a ha
    obtain ⟨b1, b2, b3, b4⟩ := hl'.2 b hb
    obtain ⟨x1, x2⟩ := hzab a ha b hb
    obtain ⟨-, s1, s2, -⟩ := h4.star b.1
    set x := z + a.2 + b.2
    have hxn : ‖x‖ ≤ ‖z‖ + (8 * H) := by
      have := norm_le_abs_re_add_abs_im a.2
      have := norm_le_abs_re_add_abs_im b.2
      have := norm_add₃_le (a := z) (b := a.2) (c := b.2)
      linarith
    have hD : ‖W.DD a.1 (B.star b.1) x‖ ≤ max K 0 * (9 ^ e * U) := by
      refine (hK a.1 (B.star b.1) a1 (s1 ▸ b1) x x1).trans ?_
      have c1 := (h4.rank a.1).2
      have c2 := (h4.rank (B.star b.1)).2
      have hbase : B.cond a.1 * B.cond (B.star b.1) * (1 + ‖x‖) ≤ 9 * H ^ 3 * (1 + ‖z‖) := by
        calc _ ≤ H * H * (9 * H * (1 + ‖z‖)) := by
              refine mul_le_mul (mul_le_mul a2 (s2 ▸ b2) (by linarith) (by linarith)) ?_ (by positivity) (by positivity)
              nlinarith [norm_nonneg z]
          _ = _ := by ring
      have h1 : 1 ≤ B.cond a.1 * B.cond (B.star b.1) * (1 + ‖x‖) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le c1 c2) (by linarith [norm_nonneg x])
      have hexp : c.C * max (-x.re) 0 + 1 ≤ e := by
        have : max (-x.re) 0 ≤ c.ϑ := max_le (by linarith) hth.le
        have := mul_le_mul_of_nonneg_left this hC
        linarith
      refine (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)).trans ?_
      refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le h1 hexp).trans ?_) (le_max_right _ _)
      refine (Real.rpow_le_rpow (by linarith) hbase he).trans (le_of_eq ?_)
      rw [Real.mul_rpow (by positivity) (by linarith), Real.mul_rpow (by norm_num) (by positivity), hU,
        Real.rpow_mul (by linarith), show H ^ (3 : ℝ) = H ^ (3 : ℕ) by norm_num]
      ring
    have hq : ∀ π' : B.Form, ‖W.DD a.1 π' x‖ ≤ max K 0 * (9 ^ e * U) → ‖W.DL a.1 π' x‖ ≤ K₁ * U := by
      intro π' hD
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by linarith))
      have h0 : 0 ≤ max K 0 * (9 ^ e * U) := le_trans (norm_nonneg _) hD
      unfold TowerWithFamilies.DL
      split_ifs
      · rw [mul_div_assoc, norm_mul, norm_div]
        have hx0 : 0 < ‖x‖ := by linarith
        calc _ ≤ max K 0 * (9 ^ e * U) * (1 + 4 / c.ϑ) := by
              refine mul_le_mul hD ?_ (by positivity) h0
              rw [div_le_iff₀ hx0]
              refine (norm_add_le _ _).trans ?_
              rw [norm_one, add_mul, one_mul]
              have : 1 ≤ 4 / c.ϑ * ‖x‖ := by rw [div_mul_eq_mul_div, le_div_iff₀ hth]; linarith
              linarith
          _ = _ := by ring
      · refine hD.trans (le_trans (le_mul_of_one_le_right h0 (by simp; positivity : (1 : ℝ) ≤ 1 + 4 / c.ϑ)) (le_of_eq (by ring)))
    exact hq _ hD
  have hM : 1 ≤ K₁ * U := one_le_mul_of_one_le_of_one_le hK₁ hU1
  have h2 : ∀ a ∈ l, ‖(l'.map fun b => W.DL a.1 (B.star b.1) (z + a.2 + b.2)).prod‖ ≤ (K₁ * U) ^ 2 := fun a ha =>
    (norm_prod_le hM _ _ (hf a ha)).trans (pow_le_pow_right₀ hM hl'.1)
  refine (norm_prod_le (one_le_pow₀ hM) _ _ h2).trans ((pow_le_pow_right₀ (one_le_pow₀ hM) hl.1).trans (le_of_eq ?_))
  rw [← pow_mul, mul_pow, hU, mul_pow, ← Real.rpow_natCast (H ^ (3 * e)), ← Real.rpow_natCast ((1 + ‖z‖) ^ e),
    ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
  norm_num
  ring_nf

end ArtinGaloisProofs.MeanSquareLineBound
