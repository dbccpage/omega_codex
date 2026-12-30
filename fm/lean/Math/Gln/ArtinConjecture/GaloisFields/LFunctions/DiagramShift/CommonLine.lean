import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.IntegrandHolomorphy
import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.SumOverKinds
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.IdleVariableShift
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
open ArtinGaloisProofs.LoneResidue (Ctx Sm th_le wP wg integrable_lineWeight tendsto_wg_cocompact num num_bound kernel_eq_numerator_div box box_meas ae_box measurable_kc num_diff)
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {m r n : ℕ} {d : Dg m r n} {κ : Fin m → Kind B}
variable {e₁ : ℝ} {M : Set B.Form} {a₀ : B.P → ℂ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ}
variable (e₂ : ℝ) (X : Ctx W c i e₁ M a₀ med lg) (hk : MeanValueIntermediateSteps.KernelTransformProperties) (hsh : A6.VShift) (hv : d.Valid)
  (hκ : ∀ a, IsAdmissibleKind W c i M (κ a))
variable (hF : (∀ i (κ κ₁ : Kind B), DifferentiableOn ℂ (fun v : ℂ × ℂ × ℂ => pfG W v.1 (κ, v.2.1) (κ₁, v.2.2))
    {v | ∀ a ∈ kindPointMembers (κ, v.2.1), ∀ b ∈ kindPointMembers (κ₁, v.2.2), W.Pool c i a.1 ∧ W.Pool c i b.1 ∧ |a.2.re| + |b.2.re| < v.1.re}))
variable (hB : ∃ K, ∀ (γ : ℂ) ξ ξ₁ x x₁, FactorConvergenceClaims.MembersInStrip W c i x ξ → FactorConvergenceClaims.MembersInStrip W c i x₁ ξ₁ → x + x₁ + W.ι i / 2 ≤ γ.re →
    ‖pfG W γ ξ ξ₁‖ ≤ K)

theorem line_swap {J : Type} [Fintype J] [DecidableEq J] (j₀ : J) (F G : (J → ℝ) → ℂ) (hFi : Integrable F) (hGi : Integrable G)
    (h : ∀ θ, ∫ u : ℝ, F (Function.update θ j₀ u) = ∫ u : ℝ, G (Function.update θ j₀ u)) :
    ∫ θ, F θ = ∫ θ, G θ := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J => ℝ) (fun j => j = j₀)
  have he : MeasurePreserving e.symm (volume.prod volume) volume := by
    convert (volume_preserving_piEquivPiSubtypeProd (fun _ : J => ℝ) (fun j => j = j₀)).symm e using 2
    rw [Subsingleton.elim (Subtype.fintype fun j => j = j₀) (Fintype.subtypeEq j₀)]
    exact (Measure.volume_eq_prod ({ j // j = j₀ } → ℝ) ({ j // ¬j = j₀ } → ℝ)).symm
  have hu := volume_preserving_funUnique {j // j = j₀} ℝ
  have inner : ∀ (H : (J → ℝ) → ℂ) (y : {j // ¬j = j₀} → ℝ),
      ∫ x : {j // j = j₀} → ℝ, H (e.symm (x, y)) =
        ∫ u : ℝ, H (Function.update (e.symm (fun _ => 0, y)) j₀ u) := by
    intro H y
    rw [← hu.integral_comp' fun u => H (Function.update (e.symm (fun _ => 0, y)) j₀ u)]
    refine integral_congr_ae (Eventually.of_forall fun x => congrArg H (funext fun j => ?_))
    by_cases hj : j = j₀
    · subst hj
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique]
      rfl
    · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hj]
  rw [← he.integral_comp' F, ← he.integral_comp' G,
    integral_prod_symm (fun z => F (e.symm z)) ((he.integrable_comp_emb e.symm.measurableEmbedding).2 hFi),
    integral_prod_symm (fun z => G (e.symm z)) ((he.integrable_comp_emb e.symm.measurableEmbedding).2 hGi)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show (∫ x, F (e.symm (x, y))) = ∫ x, G (e.symm (x, y))
  rw [inner, inner, h]

include X hk in
theorem exists_norm_wP_le : ∃ C, 0 ≤ C ∧ ∀ w : ℂ, 4 * W.ι i ≤ w.re → w.re ≤ 3 * c.y →
    ‖wP W i e₂ w‖ ≤ C * wg w.im := by
  obtain ⟨K, hK0, hK⟩ := num_bound hk
  have := X.sm.ι0; have := X.sm.ιy; have := th_le c
  have hy : c.y = c.ϑ / 20 := rfl
  set a : ℝ := W.T i ^ e₂ with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos X.T1 _
  refine ⟨Real.exp |Real.log a| * K / (4 * W.ι i), by positivity, fun w h h' => ?_⟩
  have hre : |w.re| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h1 : ‖(a : ℂ) ^ w * num w‖ ≤ Real.exp |Real.log a| * K * wg w.im := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha0, Real.rpow_def_of_pos ha0, mul_assoc]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hK w hre) (norm_nonneg _) (Real.exp_pos _).le
    calc Real.log a * w.re ≤ |Real.log a * w.re| := le_abs_self _
      _ ≤ |Real.log a| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hre
  have hw0 : 0 ≤ wg w.im := by unfold wg; positivity
  rw [wP, kernel_eq_numerator_div, ← mul_div_assoc, norm_div]
  calc _ ≤ Real.exp |Real.log a| * K * wg w.im / (4 * W.ι i) :=
        div_le_div₀ (by positivity) h1 (by linarith) (h.trans (Complex.re_le_norm w))
    _ = _ := by ring

include X hk in
theorem differentiableOn_wP : DifferentiableOn ℂ (wP W i e₂) (V W c i) := by
  have := X.sm.ι0
  show DifferentiableOn ℂ (fun w => ((W.T i ^ e₂ : ℝ) : ℂ) ^ w * (num w / w)) (V W c i)
  refine ((differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.2
    (Real.rpow_pos_of_pos X.T1 _).ne'))).differentiableOn).mul
    ((num_diff hk).differentiableOn.div differentiableOn_id fun w hw h0 => ?_)
  have := hw.1
  rw [show w = 0 from h0, Complex.zero_re] at this
  linarith

def CommonLineIntegrand (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₁ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ)
    (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n) (κ : Fin m → Kind B) (ρ : d.s → ℝ)
    (q : (d.s → ℝ) × (Fin m → ℝ)) : ℂ :=
  (∏ j, wP W i e₂ (zl ρ q.1 j)) * DiagramShiftIntegrand W c i e₁ M a₀ med lg d κ (zl ρ q.1) q.2

include X in
theorem in_V {x : ℝ} (h : 4 * W.ι i ≤ x) (h' : x ≤ 3 * c.y) : (x : ℂ) ∈ V W c i := by
  have := X.sm.ι0; have := X.sm.ιy
  constructor <;> simp <;> linarith

include X hk hv hκ hF hB in
theorem Hr_regular_and_norm_le_prod (ρ : d.s → ℝ) (hρ : ∀ j, 4 * W.ι i ≤ ρ j ∧ ρ j ≤ 3 * c.y) :
    Measurable (CommonLineIntegrand e₂ W c i e₁ M a₀ med lg d κ ρ) ∧
    ∃ C, ∀ q : (d.s → ℝ) × (Fin m → ℝ), (∀ a, q.2 a ∈ rng W c i (κ a)) →
      ‖CommonLineIntegrand e₂ W c i e₁ M a₀ med lg d κ ρ q‖ ≤ C * ∏ j, wg (q.1 j) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_wP_le e₂ X hk
  have G := good_diagramShiftIntegrand X hκ hF hB hv
  obtain ⟨C', hC'⟩ := G.bd
  have hV := fun j => in_V X (hρ j).1 (hρ j).2
  constructor
  · refine Measurable.mul (Finset.measurable_fun_prod _ fun j _ => ?_) (G.meas ρ hV)
    unfold wP zl
    exact ((measurable_const.pow (by fun_prop)).mul ((measurable_kc hk).comp (by fun_prop)))
  · refine ⟨C ^ Fintype.card d.s * |C'|, fun q hq => ?_⟩
    rw [CommonLineIntegrand, norm_mul, norm_prod]
    have h1 : ∏ j, ‖wP W i e₂ (zl ρ q.1 j)‖ ≤ C ^ Fintype.card d.s * ∏ j, wg (q.1 j) := by
      refine (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ =>
        hC (zl ρ q.1 j) (by simp [zl]; linarith [(hρ j).1]) (by simp [zl]; linarith [(hρ j).2])).trans ?_
      simp [zl, Finset.prod_mul_distrib]
    have h2 := (hC' _ (fun j => zl_mem_V hV q.1 j) q.2 hq).trans (le_abs_self _)
    calc _ ≤ (C ^ Fintype.card d.s * ∏ j, wg (q.1 j)) * |C'| :=
          mul_le_mul h1 h2 (norm_nonneg _) (le_trans (Finset.prod_nonneg fun j _ => norm_nonneg _) h1)
      _ = _ := by ring

include X hk hv hκ hF hB in
theorem integrable_commonLineIntegrand (ρ : d.s → ℝ) (hρ : ∀ j, 4 * W.ι i ≤ ρ j ∧ ρ j ≤ 3 * c.y) :
    Integrable (CommonLineIntegrand e₂ W c i e₁ M a₀ med lg d κ ρ) (ArtinGaloisProofs.LoneResidue.mu W c i d κ) ∧
    ∀ t : Fin m → ℝ, (∀ a, t a ∈ rng W c i (κ a)) →
      Integrable fun θ => CommonLineIntegrand e₂ W c i e₁ M a₀ med lg d κ ρ (θ, t) := by
  obtain ⟨hm, C, hC⟩ := Hr_regular_and_norm_le_prod e₂ X hk hv hκ hF hB ρ hρ
  have hg : Integrable (fun θ : d.s → ℝ => C * ∏ j, wg (θ j)) :=
    (Integrable.fintype_prod fun _ : d.s => integrable_lineWeight).const_mul C
  constructor
  · refine Integrable.mono' ((hg.mul_prod (integrable_const (1 : ℝ)))) hm.aestronglyMeasurable ?_
    filter_upwards [ae_box (W := W) (c := c) (i := i) (d := d) (κ := κ)] with q hq
    simpa using hC q hq
  · intro t ht
    exact Integrable.mono' hg ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall fun θ => hC (θ, t) ht)

include X hk hsh hv hκ hF hB in
theorem move_one (ρ : d.s → ℝ) (hρ : ∀ j, 4 * W.ι i ≤ ρ j ∧ ρ j ≤ 3 * c.y) (j₀ : d.s) :
    ∫ q, CommonLineIntegrand e₂ W c i e₁ M a₀ med lg d κ (Function.update ρ j₀ (4 * W.ι i)) q ∂(ArtinGaloisProofs.LoneResidue.mu W c i d κ) =
      ∫ q, CommonLineIntegrand e₂ W c i e₁ M a₀ med lg d κ (Function.update ρ j₀ (3 * c.y)) q ∂(ArtinGaloisProofs.LoneResidue.mu W c i d κ) := by
  have := X.sm.ι0; have := X.sm.ιy
  have hu : ∀ x, 4 * W.ι i ≤ x → x ≤ 3 * c.y → ∀ j,
      4 * W.ι i ≤ Function.update ρ j₀ x j ∧ Function.update ρ j₀ x j ≤ 3 * c.y := by
    intro x h h' j
    by_cases e : j = j₀
    · subst e; simp [h, h']
    · simpa [Function.update_of_ne e] using hρ j
  have Ia := integrable_commonLineIntegrand e₂ X hk hv hκ hF hB _ (hu _ le_rfl (by linarith))
  have Ib := integrable_commonLineIntegrand e₂ X hk hv hκ hF hB _ (hu _ (by linarith) le_rfl)
  unfold ArtinGaloisProofs.LoneResidue.mu
  rw [integral_prod_symm _ Ia.1, integral_prod_symm _ Ib.1]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (box_meas (W := W) (c := c) (i := i) κ)] with t ht
  have ht' : ∀ a, t a ∈ rng W c i (κ a) := fun a => ht a trivial
  refine line_swap j₀ _ _ (Ia.2 t ht') (Ib.2 t ht') fun θ => ?_
  let z : d.s → ℂ := zl ρ θ
  let h : ℂ → ℂ := fun w => (∏ j, wP W i e₂ (Function.update z j₀ w j)) *
    DiagramShiftIntegrand W c i e₁ M a₀ med lg d κ (Function.update z j₀ w) t
  have key : ∀ x u : ℝ, CommonLineIntegrand e₂ W c i e₁ M a₀ med lg d κ (Function.update ρ j₀ x) (Function.update θ j₀ u, t) =
      h ((x : ℂ) + u * I) := by
    intro x u
    have e : zl (Function.update ρ j₀ x) (Function.update θ j₀ u) =
        Function.update z j₀ ((x : ℂ) + u * I) := by
      funext j
      by_cases e : j = j₀
      · subst e; simp [zl, z]
      · simp [zl, z, Function.update_of_ne e]
    simp only [CommonLineIntegrand, h, e]
  simp only [key]
  have G := good_diagramShiftIntegrand X hκ hF hB hv
  have hz : ∀ j, z j ∈ V W c i := fun j => zl_mem_V (fun j => in_V X (hρ j).1 (hρ j).2) θ j
  obtain ⟨C, hC0, hC⟩ := exists_norm_wP_le e₂ X hk
  obtain ⟨C', hC'⟩ := G.bd
  have split : ∀ w, (∏ j, wP W i e₂ (Function.update z j₀ w j)) =
      wP W i e₂ w * ∏ j ∈ Finset.univ \ {j₀}, wP W i e₂ (z j) := by
    intro w
    have e : (fun j => wP W i e₂ (Function.update z j₀ w j)) =
        Function.update (fun j => wP W i e₂ (z j)) j₀ (wP W i e₂ w) := by
      funext j
      by_cases e : j = j₀
      · subst e; simp
      · simp [Function.update_of_ne e]
    rw [e, Finset.prod_update_of_mem (Finset.mem_univ _)]
  set P := ∏ j ∈ Finset.univ \ {j₀}, wP W i e₂ (z j) with hP
  have hdh : DifferentiableOn ℂ h (V W c i) := by
    simp only [h, split]
    exact ((differentiableOn_wP e₂ X hk).mul_const P).mul (G.dif z hz j₀ t)
  let p : ℝ := (4 * W.ι i + 3 * c.y) / 2
  have pa : 4 * W.ι i < p := by show _ < (_ / 2 : ℝ); linarith
  have pb : p < 3 * c.y := by show (_ / 2 : ℝ) < _; linarith
  have hs := hsh (fun w => h w * (w - p)) (4 * W.ι i) (3 * c.y) (p : ℂ) 0
    (fun u => C * (‖P‖ * |C'|) * wg u) (by simpa using pa) (by simpa using pb)
    (((hdh.mul ((differentiable_id.sub_const (p : ℂ)).differentiableOn)).analyticOnNhd V_open).mono
      fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩)
    (integrable_lineWeight.const_mul _) (by simpa using tendsto_wg_cocompact.const_mul (C * (‖P‖ * |C'|)))
    (fun w ha hb _ => ?_) (by simp)
  · have e : ∀ x : ℝ, x ≠ p → ∀ u : ℝ, h ((x : ℂ) + u * I) * ((x : ℂ) + u * I - p) / ((x : ℂ) + u * I - p) =
        h ((x : ℂ) + u * I) := by
      intro x hx u
      refine mul_div_cancel_right₀ _ fun h0 => hx ?_
      have := congrArg Complex.re h0
      simpa [sub_eq_zero] using this
    simp only [mul_zero, add_zero, e _ pa.ne, e _ pb.ne'] at hs
    exact hs.symm
  · by_cases h0 : w - (p : ℂ) = 0
    · simp only [h0, div_zero, norm_zero]
      unfold wg; positivity
    · rw [mul_div_cancel_right₀ _ h0]
      show ‖(∏ j, wP W i e₂ (Function.update z j₀ w j)) * _‖ ≤ _
      rw [split, norm_mul, norm_mul]
      have hw : w ∈ V W c i := ⟨by linarith, by linarith⟩
      calc _ ≤ C * wg w.im * ‖P‖ * |C'| := mul_le_mul
            (mul_le_mul_of_nonneg_right (hC w ha hb) (norm_nonneg _))
            ((hC' _ (update_mem_domain hz j₀ hw) t ht').trans (le_abs_self _)) (norm_nonneg _)
            (by unfold wg; positivity)
        _ = _ := by ring

include X hk hsh hv hκ hF hB in
theorem move_all :
    ∫ q, CommonLineIntegrand e₂ W c i e₁ M a₀ med lg d κ (fun _ => 4 * W.ι i) q ∂(ArtinGaloisProofs.LoneResidue.mu W c i d κ) =
      ∫ q, CommonLineIntegrand e₂ W c i e₁ M a₀ med lg d κ (fun _ => 3 * c.y) q ∂(ArtinGaloisProofs.LoneResidue.mu W c i d κ) := by
  have := X.sm.ι0; have := X.sm.ιy
  suffices H : ∀ A : Finset d.s, ∫ q, CommonLineIntegrand e₂ W c i e₁ M a₀ med lg d κ (fun _ => 4 * W.ι i) q ∂(ArtinGaloisProofs.LoneResidue.mu W c i d κ) =
      ∫ q, CommonLineIntegrand e₂ W c i e₁ M a₀ med lg d κ (fun j => if j ∈ A then 3 * c.y else 4 * W.ι i) q ∂(ArtinGaloisProofs.LoneResidue.mu W c i d κ) by
    simpa using H Finset.univ
  intro A
  induction A using Finset.induction with
  | empty => simp
  | insert j₀ A hj ih =>
    rw [ih]
    have e := move_one e₂ X hk hsh hv hκ hF hB (fun j => if j ∈ A then 3 * c.y else 4 * W.ι i)
      (fun j => by by_cases hh : j ∈ A <;> simp only [hh, if_true, if_false] <;> constructor <;> linarith) j₀
    have e1 : Function.update (fun j => if j ∈ A then 3 * c.y else 4 * W.ι i) j₀ (4 * W.ι i) =
        fun j => if j ∈ A then 3 * c.y else 4 * W.ι i := by
      funext j
      by_cases h : j = j₀
      · subst h; simp [hj]
      · simp [Function.update_of_ne h]
    have e2 : Function.update (fun j => if j ∈ A then 3 * c.y else 4 * W.ι i) j₀ (3 * c.y) =
        fun j => if j ∈ insert j₀ A then 3 * c.y else 4 * W.ι i := by
      funext j
      by_cases h : j = j₀
      · subst h; simp
      · simp [Function.update_of_ne h, h]
    rw [e1, e2] at e
    exact e

include X hk hsh hv hF hB in
theorem term_eq_termAt_commonLine :
    term W c i e₁ e₂ M a₀ med lg d = MeanValueIntermediateSteps.termAt W c i e₁ e₂ M a₀ med lg d (fun _ => 3 * c.y) 0 := by
  have hfin : {κ : Fin m → Kind B | (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R}.Finite :=
    (Set.Finite.pi fun _ : Fin m => X.admissibleKindsFinite).subset fun _ h a _ => h.1 a
  have := X.sm.ι0; have := X.sm.ιy
  have line : ∀ x : ℝ, 4 * W.ι i ≤ x → x ≤ 3 * c.y →
      MeanValueIntermediateSteps.termAt W c i e₁ e₂ M a₀ med lg d (fun _ => x) 0 = ((2 * Real.pi : ℂ) ^ (m + d.s.card))⁻¹ *
        ∑ κ ∈ hfin.toFinset, ∫ q, CommonLineIntegrand e₂ W c i e₁ M a₀ med lg d κ (fun _ => x) q ∂(ArtinGaloisProofs.LoneResidue.mu W c i d κ) := by
    intro x hx hx'
    unfold MeanValueIntermediateSteps.termAt
    refine congrArg (HMul.hMul (((2 * Real.pi : ℂ) ^ (m + d.s.card))⁻¹)) ?_
    have hI := fun κ (hκ : κ ∈ hfin.toFinset) => (integrable_commonLineIntegrand e₂ X hk hv ((Set.Finite.mem_toFinset _).1 hκ).1
      hF hB (fun _ => x) fun _ => ⟨hx, hx'⟩).1
    rw [Finset.sum_congr rfl fun κ hκ => show ∫ q, CommonLineIntegrand e₂ W c i e₁ M a₀ med lg d κ (fun _ => x) q ∂(ArtinGaloisProofs.LoneResidue.mu W c i d κ) = _
        from integral_prod _ (hI κ hκ),
      ← integral_finsetSum _ fun κ hκ => (hI κ hκ).integral_prod_left]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    refine (congrArg₂ (· * ·) rfl (finsum_mem_eq_finite_toFinset_sum _ hfin)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    refine congrArg₂ (· * ·) ?_ ?_
    · rfl
    refine congrArg₂ (diagramIntegrand W c i e₁ a₀ med lg d) ?_ ?_
    · funext a; simp [xw, pt]
    · funext a
      unfold al
      rcases d.g a <;> rfl
  have h0 : term W c i e₁ e₂ M a₀ med lg d = MeanValueIntermediateSteps.termAt W c i e₁ e₂ M a₀ med lg d (fun _ => 4 * W.ι i) 0 := by
    unfold MeanValueIntermediateSteps.termAt term
    simp only [ArtinGaloisProofs.LoneResidue.kk_eq_kc_on_line hk X.sm.ι0, Pi.zero_apply, Complex.ofReal_zero, add_zero]
    rfl
  rw [h0, line _ le_rfl (by linarith), line _ (by linarith) le_rfl]
  exact congrArg _ (Finset.sum_congr rfl fun κ hκ =>
    move_all e₂ X hk hsh hv ((Set.Finite.mem_toFinset _).1 hκ).1 hF hB)

end ArtinGaloisProofs.IdleVariableShift
