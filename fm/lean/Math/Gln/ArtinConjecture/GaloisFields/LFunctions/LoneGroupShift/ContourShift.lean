import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.FlippedIntegrand
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LoneResidue
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {m r n : ℕ} {d : Dg m r n} {κ : Fin m → Kind B}
variable {e₁ e₂ : ℝ} {M : Set B.Form} {a₀ : B.P → ℂ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ}
variable (X : Ctx W c i e₁ M a₀ med lg) (l : Fin r)

def wP (W : TowerWithFamilies B) (i : W.Fam) (e₂ : ℝ) (w : ℂ) : ℂ := ((W.T i ^ e₂ : ℝ) : ℂ) ^ w * MeanValueIntermediateSteps.kc w

def otherVariablesWeight (W : TowerWithFamilies B) (i : W.Fam) (e₂ : ℝ) (d : Dg m r n) (θ : d.s → ℝ) : ℂ :=
  ∏ j, wP W i e₂ (((4 * W.ι i : ℝ) : ℂ) + θ j * I)

def box (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (κ : Fin m → Kind B) : Set (Fin m → ℝ) :=
  Set.univ.pi fun a => rng W c i (κ a)

theorem box_meas (κ : Fin m → Kind B) : MeasurableSet (box W c i κ) := by
  refine MeasurableSet.univ_pi fun a => ?_
  rcases κ a with π | ⟨π, π', z⟩ <;> simp only [rng]
  · exact measurableSet_Icc
  · rw [Set.setOf_and]
    exact MeasurableSet.inter (measurableSet_le (by fun_prop) measurable_const)
      (measurableSet_le (by fun_prop) measurable_const)

instance box_fin (κ : Fin m → Kind B) : IsFiniteMeasure (volume.restrict (box W c i κ)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  calc volume (box W c i κ) ≤ volume (Set.univ.pi fun _ : Fin m => Set.Icc (-3 * W.H c i) (3 * W.H c i)) := by
        refine measure_mono (Set.pi_mono fun a _ => ?_)
        rcases κ a with π | ⟨π, π', z⟩ <;> intro t ht <;> simp only [rng] at ht
        · exact ht
        · rw [neg_mul]; exact abs_le.1 ht.1
    _ < ⊤ := by
        rw [volume_pi_pi]
        exact ENNReal.prod_lt_top fun a _ => by simp [Real.volume_Icc]

def mu (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (d : Dg m r n) (κ : Fin m → Kind B) : Measure (Pt' d) :=
  (volume : Measure (d.s → ℝ)).prod (volume.restrict (box W c i κ))

instance mu_sfinite : SFinite (mu W c i d κ) := by unfold mu; infer_instance

theorem ae_box : ∀ᵐ z ∂(mu W c i d κ), ∀ a, z.2 a ∈ rng W c i (κ a) := by
  have h := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (d.s → ℝ)))).ae
    (ae_restrict_mem (μ := volume) (box_meas (W := W) (c := c) (i := i) κ))
  filter_upwards [h] with z hz a using hz a trivial

variable (hk : MeanValueIntermediateSteps.KernelTransformProperties) (e₂)

include X hk in
theorem norm_cpow_mul_num_le_and_norm_factor_le : ∃ C, 0 ≤ C ∧ ∀ w : ℂ, -c.y ≤ w.re → w.re ≤ 4 * W.ι i →
    (‖((W.T i ^ e₂ : ℝ) : ℂ) ^ w * num w‖ ≤ C * wg w.im ∧
    ((1 ≤ |w.im| ∨ w.re = -c.y ∨ w.re = 4 * W.ι i) → ‖wP W i e₂ w‖ ≤ C * wg w.im)) := by
  obtain ⟨K, hK0, hK⟩ := num_bound hk
  have := X.sm.ι0; have := X.sm.ιy
  have := th_le c
  have hy : c.y = c.ϑ / 20 := rfl
  have hy0 : 0 < c.y := by linarith
  set a : ℝ := W.T i ^ e₂ with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos X.T1 _
  let δ : ℝ := min 1 (min c.y (4 * W.ι i))
  have hδ : 0 < δ := lt_min one_pos (lt_min hy0 (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  refine ⟨Real.exp |Real.log a| * K / δ, by positivity, fun w h h' => ?_⟩
  have hre : |w.re| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h1 : ‖(a : ℂ) ^ w * num w‖ ≤ Real.exp |Real.log a| * K * wg w.im := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha0, Real.rpow_def_of_pos ha0, mul_assoc]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hK w hre) (norm_nonneg _) (Real.exp_pos _).le
    calc Real.log a * w.re ≤ |Real.log a * w.re| := le_abs_self _
      _ ≤ |Real.log a| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hre
  have hw0 : 0 ≤ wg w.im := by unfold wg; positivity
  refine ⟨h1.trans ?_, fun hc => ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_of_le_one_right (by positivity) hδ1
  · have hn : δ ≤ ‖w‖ := by
      rcases hc with e | e | e
      · exact le_trans hδ1 (e.trans (Complex.abs_im_le_norm w))
      · refine le_trans ((min_le_right _ _).trans (min_le_left _ _)) (le_trans ?_ (Complex.abs_re_le_norm w))
        rw [e, abs_neg, abs_of_pos hy0]
      · refine le_trans ((min_le_right _ _).trans (min_le_right _ _)) (le_trans ?_ (Complex.abs_re_le_norm w))
        rw [e, abs_of_pos (by linarith)]
    rw [wP, kernel_eq_numerator_div, ← mul_div_assoc, norm_div]
    calc _ ≤ Real.exp |Real.log a| * K * wg w.im / δ :=
          div_le_div₀ (by positivity) h1 hδ hn
      _ = _ := by ring

include hk in
theorem num_diff : Differentiable ℂ num := hk.2.1

include hk in
theorem measurable_kc : Measurable MeanValueIntermediateSteps.kc :=
  (num_diff hk).continuous.measurable.div measurable_id

include X hk in
theorem exists_norm_wQ_le_prod : ∃ C, ∀ θ : d.s → ℝ, ‖otherVariablesWeight W i e₂ d θ‖ ≤ C * ∏ j, wg (θ j) := by
  obtain ⟨C, hC0, hC⟩ := norm_cpow_mul_num_le_and_norm_factor_le e₂ X hk
  have := X.sm.ι0; have := X.sm.ιy
  refine ⟨C ^ Fintype.card d.s, fun θ => ?_⟩
  rw [otherVariablesWeight, norm_prod]
  refine (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ =>
    (hC _ (by simp; linarith) (by simp)).2 (Or.inr (Or.inr (by simp)))).trans ?_
  simp [Finset.prod_mul_distrib]

include X hk in
theorem measurable_wQ : Measurable fun z : Pt' d => otherVariablesWeight W i e₂ d z.1 := by
  refine Finset.measurable_fun_prod _ fun j _ => ?_
  unfold wP
  exact ((measurable_const.pow (by fun_prop)).mul ((measurable_kc hk).comp (by fun_prop)))

variable (hsh : A6.VShift) (hκ : ∀ a, IsAdmissibleKind W c i M (κ a))

def FlippedLineIntegrand (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₁ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ)
    (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n) (κ : Fin m → Kind B) (x : ℝ)
    (q : ℝ × Pt' d) : ℂ :=
  wP W i e₂ ((x : ℂ) + q.1 * I) * (otherVariablesWeight W i e₂ d q.2.1 * FlippedIntegrand l W c i e₁ M a₀ med lg d κ ((x : ℂ) + q.1 * I) q.2)

include X hk hκ in
theorem integrable_Hq (hv : d.Valid) (hl : d.LoneTrue l) (x : ℝ) (hx : x = -c.y ∨ x = 4 * W.ι i) :
    Integrable (FlippedLineIntegrand e₂ l W c i e₁ M a₀ med lg d κ x) ((volume : Measure ℝ).prod (mu W c i d κ)) := by
  have := X.sm.ι0; have := X.sm.ιy
  have hy : 0 < c.y := by linarith
  have hx1 : -c.y ≤ x := by rcases hx with e | e <;> linarith
  have hx2 : x ≤ 4 * W.ι i := by rcases hx with e | e <;> linarith
  obtain ⟨C, hC0, hC⟩ := norm_cpow_mul_num_le_and_norm_factor_le e₂ X hk
  obtain ⟨C', hC'⟩ := exists_norm_wQ_le_prod (d := d) e₂ X hk
  have G := good_flippedIntegrand X l hκ hv hl
  obtain ⟨C'', hC''⟩ := G.bd
  have hg : Integrable (fun z : Pt' d => C' * (∏ j, wg (z.1 j)) * C'') (mu W c i d κ) :=
    (((Integrable.fintype_prod fun _ : d.s => integrable_lineWeight).const_mul C').mul_prod (integrable_const C''))
  refine Integrable.mono' ((integrable_lineWeight.const_mul C).mul_prod hg) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    refine Measurable.mul ?_ (((measurable_wQ e₂ X hk).comp measurable_snd).mul (G.meas x hx1 hx2))
    unfold wP
    exact ((measurable_const.pow (by fun_prop)).mul ((measurable_kc hk).comp (by fun_prop)))
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_box (W := W) (c := c) (i := i) (d := d) (κ := κ))]
      with q hq
    have e1 := (hC ((x : ℂ) + q.1 * I) (by simpa using hx1) (by simpa using hx2)).2
      (Or.inr (by simpa using hx))
    have e3 := hC'' ((x : ℂ) + q.1 * I) (by simpa using hx1) (by simpa using hx2) q.2 hq
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im,
      mul_one] at e1
    rw [FlippedLineIntegrand, norm_mul, norm_mul]
    have e2 := hC' q.2.1
    exact mul_le_mul e1 (mul_le_mul e2 e3 (norm_nonneg _) (le_trans (norm_nonneg _) e2))
      (by positivity) (le_trans (norm_nonneg _) e1)

include X hk hκ in
theorem integrable_weight_mul_flippedIntegrand_zero (hv : d.Valid) (hl : d.LoneTrue l) :
    Integrable (fun z => otherVariablesWeight W i e₂ d z.1 * FlippedIntegrand l W c i e₁ M a₀ med lg d κ 0 z) (mu W c i d κ) := by
  have := X.sm.ι0; have := X.sm.ιy
  obtain ⟨C', hC'⟩ := exists_norm_wQ_le_prod (d := d) e₂ X hk
  have G := good_flippedIntegrand X l hκ hv hl
  obtain ⟨C'', hC''⟩ := G.bd
  have hg : Integrable (fun z : Pt' d => C' * (∏ j, wg (z.1 j)) * C'') (mu W c i d κ) :=
    (((Integrable.fintype_prod fun _ : d.s => integrable_lineWeight).const_mul C').mul_prod (integrable_const C''))
  refine Integrable.mono' hg ((measurable_wQ e₂ X hk).mul ?_).aestronglyMeasurable ?_
  · have h := (G.meas 0 (by linarith) (by linarith)).comp
      (measurable_const.prodMk measurable_id : Measurable fun z : Pt' d => ((0 : ℝ), z))
    simpa [Function.comp_def] using h
  · filter_upwards [ae_box (W := W) (c := c) (i := i) (d := d) (κ := κ)] with z hz
    rw [norm_mul]
    exact mul_le_mul (hC' z.1) (hC'' 0 (by simp; linarith) (by simp; linarith) z hz) (norm_nonneg _)
      (le_trans (norm_nonneg _) (hC' z.1))

include X hk hsh hκ in
theorem shift_eq (hv : d.Valid) (hl : d.LoneTrue l) :
    ∫ q, FlippedLineIntegrand e₂ l W c i e₁ M a₀ med lg d κ (4 * W.ι i) q ∂((volume : Measure ℝ).prod (mu W c i d κ)) =
      (∫ q, FlippedLineIntegrand e₂ l W c i e₁ M a₀ med lg d κ (-c.y) q ∂((volume : Measure ℝ).prod (mu W c i d κ))) +
        2 * Real.pi * ∫ z, otherVariablesWeight W i e₂ d z.1 * FlippedIntegrand l W c i e₁ M a₀ med lg d κ 0 z ∂(mu W c i d κ) := by
  have := X.sm.ι0; have := X.sm.ιy
  have hb := integrable_Hq e₂ X l hk hκ hv hl (4 * W.ι i) (Or.inr rfl)
  have ha := integrable_Hq e₂ X l hk hκ hv hl (-c.y) (Or.inl rfl)
  rw [integral_prod_symm _ hb, integral_prod_symm _ ha, ← integral_const_mul,
    ← integral_add ha.integral_prod_right ((integrable_weight_mul_flippedIntegrand_zero e₂ X l hk hκ hv hl).const_mul _)]
  refine integral_congr_ae ?_
  obtain ⟨C, hC0, hC⟩ := norm_cpow_mul_num_le_and_norm_factor_le e₂ X hk
  have G := good_flippedIntegrand X l hκ hv hl
  obtain ⟨C'', hC''⟩ := G.bd
  filter_upwards [ae_box (W := W) (c := c) (i := i) (d := d) (κ := κ)] with z hz
  let F : ℂ → ℂ := fun w => FlippedIntegrand l W c i e₁ M a₀ med lg d κ w z
  let g : ℂ → ℂ := fun w => ((W.T i ^ e₂ : ℝ) : ℂ) ^ w * num w * F w
  have hU : IsOpen (U W c i) := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hd : AnalyticOnNhd ℂ g {w | -c.y ≤ w.re ∧ w.re ≤ 4 * W.ι i} := by
    have : DifferentiableOn ℂ g (U W c i) :=
      (((differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.2
        (Real.rpow_pos_of_pos X.T1 _).ne'))).mul (num_diff hk)).differentiableOn).mul (G.dif z)
    exact (this.analyticOnNhd hU).mono fun w hw =>
      ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hs := hsh g (-c.y) (4 * W.ι i) 0 (F 0) (fun u => C * |C''| * wg u) (by simp; linarith)
    (by simp; linarith) hd (integrable_lineWeight.const_mul _) (by simpa using tendsto_wg_cocompact.const_mul (C * |C''|))
    (fun w h h' hc => ?_) (by simp only [g, Complex.cpow_zero, one_mul]; rw [show num 0 = 1 from hk.2.2.1, one_mul])
  · have e : ∀ x : ℝ, (fun u : ℝ => FlippedLineIntegrand e₂ l W c i e₁ M a₀ med lg d κ x (u, z)) = fun u : ℝ =>
        otherVariablesWeight W i e₂ d z.1 * (g ((x : ℂ) + u * I) / ((x : ℂ) + u * I - 0)) := by
      intro x; funext u
      simp only [FlippedLineIntegrand, wP, kernel_eq_numerator_div, g, F, sub_zero]; ring
    rw [e, e, integral_const_mul, integral_const_mul, hs]
    ring
  · have e1 := (hC w h h').2 (by simpa using hc)
    have : g w / (w - 0) = wP W i e₂ w * F w := by simp only [wP, kernel_eq_numerator_div, g, sub_zero]; ring
    rw [this, norm_mul]
    calc _ ≤ C * wg w.im * |C''| := mul_le_mul e1 ((hC'' w h h' z hz).trans (le_abs_self _))
          (norm_nonneg _) (le_trans (norm_nonneg _) e1)
      _ = _ := by ring

end ArtinGaloisProofs.LoneResidue
