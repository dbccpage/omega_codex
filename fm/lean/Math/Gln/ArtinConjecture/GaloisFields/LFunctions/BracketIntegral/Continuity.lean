import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.Holomorphy
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.EmptyConfigurationTerm
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

lemma cross {κ : Type} [Fintype κ] {Bf R : (κ → ℂ) → ℂ} (lo hi : κ → ℝ) (k : κ) (hk : ∀ l ≠ k, lo l = hi l)
    (ha : lo k < 0) (hb : 0 < hi k) {MB CR : ℝ}
    (h0 : ∀ q, q k = 0 → Bf q = 0)
    (hd : ∀ q, reP q ∈ Icc lo hi → DifferentiableAt ℂ (fun z => Bf (Function.update q k z)) (q k))
    (hbd : ∀ q, reP q ∈ Icc lo hi → ‖Bf q‖ ≤ MB)
    (hRd : ∀ q, reP q ∈ Icc lo hi → DifferentiableAt ℂ (fun z => R (Function.update q k z)) (q k))
    (hRb : ∀ σ ∈ Icc lo hi, ∀ s, ‖R (ln σ s)‖ ≤ CR * wP s)
    (hlo : Continuous fun s => R (ln lo s) * (Bf (ln lo s) / ln lo s k))
    (hhi : Continuous fun s => R (ln hi s) * (Bf (ln hi s) / ln hi s k)) :
    ∫ s, R (ln lo s) * (Bf (ln lo s) / ln lo s k) = ∫ s, R (ln hi s) * (Bf (ln hi s) / ln hi s k) := by
  have hlh : lo ≤ hi := fun l => by
    rcases eq_or_ne l k with rfl | hl
    · exact (ha.trans hb).le
    · exact (hk l hl).le
  set F : (κ → ℂ) → ℂ := fun q => R q * dslope (fun z => Bf (Function.update q k z)) 0 (q k) with hF
  have heq : ∀ q : κ → ℂ, q k ≠ 0 → F q = R q * (Bf q / q k) := fun q hq => by
    simp [hF, dslope_of_ne _ hq, slope_def_field, h0 (Function.update q k 0) (Function.update_self _ _ _)]
  have hstrip : ∀ q, reP q ∈ Icc lo hi → ∀ z : ℂ, lo k ≤ z.re → z.re ≤ hi k →
      reP (Function.update q k z) ∈ Icc lo hi := fun q hq z h1 h2 => ⟨fun l => by
        rcases eq_or_ne l k with rfl | hl
        · simpa [reP] using h1
        · simpa [reP, hl] using hq.1 l, fun l => by
        rcases eq_or_ne l k with rfl | hl
        · simpa [reP] using h2
        · simpa [reP, hl] using hq.2 l⟩
  have hfd : ∀ q, reP q ∈ Icc lo hi → ∀ z : ℂ, lo k ≤ z.re → z.re ≤ hi k →
      DifferentiableAt ℂ (fun z => Bf (Function.update q k z)) z := fun q hq z h1 h2 => by
    simpa using hd _ (hstrip q hq z h1 h2)
  set ρ := min (-lo k) (hi k) with hρ
  have hρ0 : 0 < ρ := lt_min (neg_pos.2 ha) hb
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) ρ, lo k ≤ z.re ∧ z.re ≤ hi k := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have := (Complex.abs_re_le_norm z).trans_lt hz
    rw [abs_lt] at this
    exact ⟨by linarith [this.1, min_le_left (-lo k) (hi k)], by linarith [this.2, min_le_right (-lo k) (hi k)]⟩
  have hne : ∀ σ : κ → ℝ, σ k ≠ 0 → ∀ s, ln σ s k ≠ 0 := fun σ hσ s h => hσ (by simpa [ln] using congrArg Complex.re h)
  have hbox : Box F lo hi := by
    refine ⟨fun σ hσ hc => ?_, fun q hq l hl => ?_, ⟨CR * (MB / ρ), fun σ hσ s => ?_⟩⟩
    · have : σ = lo ∨ σ = hi := by
        rcases hc k with h | h
        · exact Or.inl (funext fun l => by
            rcases eq_or_ne l k with rfl | hl
            · exact h
            · rcases hc l with h' | h'
              · exact h'
              · rw [h', hk l hl])
        · exact Or.inr (funext fun l => by
            rcases eq_or_ne l k with rfl | hl
            · exact h
            · rcases hc l with h' | h'
              · rw [h', hk l hl]
              · exact h')
      rcases this with rfl | rfl
      · rw [show (fun s => F (ln σ s)) = fun s => R (ln σ s) * (Bf (ln σ s) / ln σ s k) from
          funext fun s => heq _ (hne _ ha.ne s)]
        exact hlo.aestronglyMeasurable
      · rw [show (fun s => F (ln σ s)) = fun s => R (ln σ s) * (Bf (ln σ s) / ln σ s k) from
          funext fun s => heq _ (hne _ hb.ne' s)]
        exact hhi.aestronglyMeasurable
    · obtain rfl : l = k := by_contra fun h => hl.ne (hk l h)
      simp only [hF, Function.update_idem, Function.update_self]
      refine (hRd q hq).mul ?_
      rcases eq_or_ne (q l) 0 with h | h
      · have hsub : DifferentiableOn ℂ (fun z => Bf (Function.update q l z)) (Metric.ball 0 ρ) := fun z hz =>
          (hfd q hq z (hball z hz).1 (hball z hz).2).differentiableWithinAt
        exact ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 hρ0)).2 hsub).differentiableAt
          (by rw [h]; exact Metric.ball_mem_nhds 0 hρ0)
      · exact (differentiableAt_dslope_of_ne h).2 (hfd q hq _ (hq.1 l) (hq.2 l))
    · set q := ln σ s with hq'
      have hq : reP q ∈ Icc lo hi := by
        have : reP q = σ := funext fun l => by simp [hq', reP, ln]
        rwa [this]
      have hMB : 0 ≤ MB := le_trans (norm_nonneg _) (hbd q hq)
      simp only [hF, norm_mul]
      refine le_trans (mul_le_mul (hRb σ hσ s) ?_ (norm_nonneg _) (le_trans (norm_nonneg _) (hRb σ hσ s)))
        (le_of_eq (show CR * wP s * (MB / ρ) = CR * (MB / ρ) * wP s by ring))
      have hz0 : Bf (Function.update q k 0) = 0 := h0 _ (Function.update_self _ _ _)
      rcases lt_or_ge ‖q k‖ ρ with h | h
      · refine Complex.norm_dslope_le_div_of_mapsTo_ball
          (fun z hz => (hfd q hq z (hball z hz).1 (hball z hz).2).differentiableWithinAt) (fun z hz => ?_)
          (by simpa using h)
        rw [Metric.mem_closedBall, hz0, dist_zero_right]
        exact hbd _ (hstrip q hq z (hball z hz).1 (hball z hz).2)
      · have hk0 : q k ≠ 0 := norm_pos_iff.1 (hρ0.trans_le h)
        rw [dslope_of_ne _ hk0, slope_def_field, hz0, sub_zero, sub_zero, norm_div]
        simp only [Function.update_eq_self]
        exact div_le_div₀ hMB (hbd q hq) hρ0 h
  calc _ = ∫ s, F (ln lo s) := integral_congr_ae (Eventually.of_forall fun s => (heq _ (hne _ ha.ne s)).symm)
    _ = ∫ s, F (ln hi s) := hbox.shift hlh
    _ = _ := integral_congr_ae (Eventually.of_forall fun s => heq _ (hne _ hb.ne' s))

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {h : ℕ}

def σl (zv aL aR : ℝ) : K2 h → ℝ :=
  Sum.elim (Sum.elim (fun _ => zv) fun _ => aL) (Sum.elim (fun _ => zv) fun _ => aR)

def KernelProduct (CL CR : BracketCopyData B.toPlaces h) (vdm : Bool) (j Z : ℝ) (q : K2 h → ℂ) : ℂ :=
  CL.uncutKernel vdm j Z (qL q) * CR.uncutKernel vdm j Z (qR q)
def I0 (W : TowerWithFamilies B) (i : W.Fam) (CL CR : BracketCopyData B.toPlaces h) (vdm : Bool) (j Z Y : ℝ) (F : W.K → ℂ) (G : ℂ → ℂ)
    (q : K2 h → ℂ) : ℂ :=
  KernelProduct CL CR vdm j Z q * (G (qα (qL q)) / qα (qL q)) * (G (qα (qR q)) / qα (qR q)) * Br W i CL CR Y F q

structure Ctx (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (CL CR : BracketCopyData B.toPlaces h) (M M1 L ι Y : ℝ) (F : W.K → ℂ)
    (l nF Kb K3 : ℝ) (j Z : ℝ) (G : ℂ → ℂ) (KG y' : ℝ) : Prop where
  env : Env W c i CL CR M M1 L ι Y F l nF Kb K3
  j0 : 0 ≤ j
  Z0 : 0 < Z
  Gd : Differentiable ℂ G
  BoundOnStrip : ∀ α : ℂ, |α.re| ≤ c.ϑ → ‖G α‖ ≤ KG * w1 α.im
  y0 : 0 ≤ y'
  yy : y' ≤ c.ϑ / 20
  uL : CL.u.re = y' + ι
  uR : CR.u.re = y' + ι

variable {CL CR : BracketCopyData B.toPlaces h} {M M1 L ι Y : ℝ} {F : W.K → ℂ} {l nF Kb K3 j Z : ℝ} {G : ℂ → ℂ} {KG y' : ℝ}
  (x : Ctx W c i CL CR M M1 L ι Y F l nF Kb K3 j Z G KG y') (vdm : Bool)
include x

def Reg (c : Consts) (ι y' zmax : ℝ) (σ : K2 h → ℝ) : Prop :=
  (∀ a, 2 * ι ≤ σ (Sum.inl (Sum.inl a)) ∧ σ (Sum.inl (Sum.inl a)) ≤ zmax ∧ 2 * ι ≤ σ (Sum.inr (Sum.inl a)) ∧
    σ (Sum.inr (Sum.inl a)) ≤ zmax) ∧
  (-(c.ϑ / 20) ≤ σ (Sum.inl (Sum.inr 0)) ∧ σ (Sum.inl (Sum.inr 0)) ≤ c.ϑ ∧ (y' = 0 ∨ 3 * y' ≤ σ (Sum.inl (Sum.inr 0)))) ∧
  (-(c.ϑ / 20) ≤ σ (Sum.inr (Sum.inr 0)) ∧ σ (Sum.inr (Sum.inr 0)) ≤ c.ϑ ∧ (y' = 0 ∨ 3 * y' ≤ σ (Sum.inr (Sum.inr 0))))

lemma exponentsAtLeast_of_region {zmax : ℝ} {q : K2 h → ℂ} (hq : Reg c ι y' zmax (reP q)) :
    ExponentsAtLeast CL (-(c.ϑ / 20)) (qL q) ∧ ExponentsAtLeast CR (-(c.ϑ / 20)) (qR q) := by
  obtain ⟨hz, ⟨a1, -, a3⟩, ⟨b1, -, b3⟩⟩ := hq
  have := x.env.ι0; have := x.y0; have := x.yy; have := x.env.ϑ; have := x.uL; have := x.uR
  constructor <;> rintro ⟨_ | a, b⟩ <;> cases b <;>
    simp only [BracketCopyData.w, qα, leftCoordinates, qL, qR, if_true, Bool.false_eq_true, if_false, add_zero, add_re, sub_re, reP] at * <;>
    first
    | linarith
    | (have := hz a; linarith)
    | (rcases a3 with h | h <;> linarith)
    | (rcases b3 with h | h <;> linarith)
    | (have := hz a; rcases a3 with h | h <;> linarith)
    | (have := hz a; rcases b3 with h | h <;> linarith)

def PBd (h : ℕ) (j L Z zmax aL aR : ℝ) : ℝ :=
  ((h.factorial : ℝ) * (4 * h) ^ h * Real.exp ((2 * h + j) * (h * zmax)) * Real.exp (h * L)) ^ 2 * (Z ^ aL * Z ^ aR)

lemma Pk_bound_prod_weights {zmax : ℝ} {σ : K2 h → ℝ} (hσ : Reg c ι y' zmax σ) (s : K2 h → ℝ) :
    ‖KernelProduct CL CR vdm j Z (ln σ s)‖ ≤ PBd h j L Z zmax (σ (Sum.inl (Sum.inr 0))) (σ (Sum.inr (Sum.inr 0))) *
      ((∏ a, w1 (s (Sum.inl (Sum.inl a)))) * ∏ a, w1 (s (Sum.inr (Sum.inl a)))) := by
  have := x.env.ι0
  have h1 := norm_uncutKernel_le x.env.hmo x.env.ax x.env.okL vdm x.j0 x.Z0 (qL σ) (qL s)
    (fun a => by have := (hσ.1 a).1; simp only [qL]; linarith) this.le
  have h2 := norm_uncutKernel_le x.env.hmo x.env.ax x.env.okR vdm x.j0 x.Z0 (qR σ) (qR s)
    (fun a => by have := (hσ.1 a).2.2.1; simp only [qR]; linarith) this.le
  have key : ∀ τ : Fin h → ℝ, (∀ a, τ a ≤ zmax) →
      Real.exp ((2 * h + j) * ∑ a, τ a) ≤ Real.exp ((2 * h + j) * (h * zmax)) := fun τ hτ =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_card_nsmul _ _ zmax fun a _ => hτ a).trans (le_of_eq (by simp)))
      (by have := x.j0; positivity))
  have k1 := key (fun a => qL σ (Sum.inl a)) fun a => (hσ.1 a).2.1
  have k2 := key (fun a => qR σ (Sum.inl a)) fun a => (hσ.1 a).2.2.2
  rw [KernelProduct, norm_mul, show qL (ln σ s) = ln (qL σ) (qL s) from rfl, show qR (ln σ s) = ln (qR σ) (qR s) from rfl]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)).trans ?_
  set A : ℝ := (h.factorial : ℝ) * (4 * h) ^ h
  set E := Real.exp ((2 * h + j) * (h * zmax))
  set X1 := Real.exp ((2 * h + j) * ∑ a, qL σ (Sum.inl a))
  set X2 := Real.exp ((2 * h + j) * ∑ a, qR σ (Sum.inl a))
  have h12 : X1 * X2 ≤ E * E := mul_le_mul k1 k2 (Real.exp_pos _).le (Real.exp_pos _).le
  calc _ = (A * Real.exp (h * L)) ^ 2 * (X1 * X2) * ((Z ^ σ (Sum.inl (Sum.inr 0)) * Z ^ σ (Sum.inr (Sum.inr 0))) *
        ((∏ a, w1 (s (Sum.inl (Sum.inl a)))) * ∏ a, w1 (s (Sum.inr (Sum.inl a))))) := by simp only [qL, qR]; ring
    _ ≤ (A * Real.exp (h * L)) ^ 2 * (E * E) * ((Z ^ σ (Sum.inl (Sum.inr 0)) * Z ^ σ (Sum.inr (Sum.inr 0))) *
        ((∏ a, w1 (s (Sum.inl (Sum.inl a)))) * ∏ a, w1 (s (Sum.inr (Sum.inl a))))) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (sq_nonneg _)) ?_
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg x.Z0.le _) (Real.rpow_nonneg x.Z0.le _))
        (mul_nonneg (Finset.prod_nonneg fun a _ => w1_nonneg _) (Finset.prod_nonneg fun a _ => w1_nonneg _))
    _ = _ := by simp only [PBd, A, E]; ring

lemma differentiableAt_Pk {zmax : ℝ} {q : K2 h → ℂ} (hq : Reg c ι y' zmax (reP q)) :
    DifferentiableAt ℂ (KernelProduct CL CR vdm j Z) q := by
  have hι := x.env.ι0
  have hap : ∀ k, DifferentiableAt ℂ (fun q : K2 h → ℂ => q k) q := fun k => differentiableAt_apply k q
  have hl := differentiableAt_uncutKernel x.env.hmo x.env.ax x.env.okL vdm j x.Z0 (q := qL q)
    (fun a => by have := (hq.1 a).1; simp only [leftCoordinates, qL, reP] at *; linarith)
  have hr := differentiableAt_uncutKernel x.env.hmo x.env.ax x.env.okR vdm j x.Z0 (q := qR q)
    (fun a => by have := (hq.1 a).2.2.1; simp only [leftCoordinates, qR, reP] at *; linarith)
  unfold KernelProduct
  exact (DifferentiableAt.fun_comp' (𝕜 := ℂ) (f := fun q : K2 h → ℂ => qL q) (x := q) hl
    (differentiableAt_pi.2 fun m => hap _)).mul
    (DifferentiableAt.fun_comp' (𝕜 := ℂ) (f := fun q : K2 h → ℂ => qR q) (x := q) hr
    (differentiableAt_pi.2 fun m => hap _))

omit x in
lemma realPart_verticalLine {κ : Type} (σ s : κ → ℝ) : reP (ln σ s) = σ := funext fun k => by simp [reP, ln]

omit x in
lemma productWeight_eq_prod_mul_prod (s : K2 h → ℝ) : wP s = ((∏ a, w1 (s (Sum.inl (Sum.inl a)))) * ∏ a, w1 (s (Sum.inr (Sum.inl a)))) *
    (w1 (s (Sum.inl (Sum.inr 0))) * w1 (s (Sum.inr (Sum.inr 0)))) := by
  simp [wP, Fintype.prod_sum_type]; ring

lemma G_bd {σ : K2 h → ℝ} {zmax : ℝ} (hσ : Reg c ι y' zmax σ) (s : K2 h → ℝ) :
    ‖G (qα (qL (ln σ s)))‖ ≤ KG * w1 (s (Sum.inl (Sum.inr 0))) ∧
    ‖G (qα (qR (ln σ s)))‖ ≤ KG * w1 (s (Sum.inr (Sum.inr 0))) := by
  obtain ⟨-, ⟨a1, a2, -⟩, ⟨b1, b2, -⟩⟩ := hσ
  have := x.env.ϑ
  constructor <;> refine (x.BoundOnStrip _ ?_).trans (le_of_eq (by simp [qα, qL, qR, ln]))
  · simp only [qα, qL, ln, add_re, ofReal_re, mul_re, I_re, I_im, mul_zero, ofReal_im, zero_mul, sub_zero, add_zero]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp only [qα, qR, ln, add_re, ofReal_re, mul_re, I_re, I_im, mul_zero, ofReal_im, zero_mul, sub_zero, add_zero]
    exact abs_le.2 ⟨by linarith, by linarith⟩

omit x in
lemma inv_norm_verticalLine_le {κ : Type} (σ s : κ → ℝ) (k : κ) (hk : σ k ≠ 0) : ‖ln σ s k‖⁻¹ ≤ |σ k|⁻¹ := by
  refine inv_anti₀ (abs_pos.2 hk) ?_
  simpa [ln] using Complex.abs_re_le_norm (ln σ s k)

lemma I0_bd {σ : K2 h → ℝ} {zmax : ℝ} (hσ : Reg c ι y' zmax σ) (hl : σ (Sum.inl (Sum.inr 0)) ≠ 0)
    (hr : σ (Sum.inr (Sum.inr 0)) ≠ 0) (s : K2 h → ℝ) :
    ‖I0 W i CL CR vdm j Z Y F G (ln σ s)‖ ≤
      PBd h j L Z zmax (σ (Sum.inl (Sum.inr 0))) (σ (Sum.inr (Sum.inr 0))) *
        (KG * KG * (|σ (Sum.inl (Sum.inr 0))|⁻¹ * |σ (Sum.inr (Sum.inr 0))|⁻¹)) *
        BBd h c L l nF Kb K3 Y * wP s := by
  have hP := Pk_bound_prod_weights x vdm hσ s
  obtain ⟨g1, g2⟩ := G_bd x hσ s
  have hw := exponentsAtLeast_of_region x (q := ln σ s) (zmax := zmax) (by rwa [realPart_verticalLine])
  have hB := norm_Br_le_BBd x.env hw.1 hw.2
  have i1 := mul_le_mul g1 (inv_norm_verticalLine_le σ s _ hl) (inv_nonneg.2 (norm_nonneg _)) (le_trans (norm_nonneg _) g1)
  have i2 := mul_le_mul g2 (inv_norm_verticalLine_le σ s _ hr) (inv_nonneg.2 (norm_nonneg _)) (le_trans (norm_nonneg _) g2)
  rw [productWeight_eq_prod_mul_prod]
  simp only [I0, norm_mul, norm_div]
  refine (mul_le_mul (mul_le_mul (mul_le_mul hP i1 ?_ (le_trans (norm_nonneg _) hP)) i2 ?_ ?_) hB (norm_nonneg _) ?_).trans
    (le_of_eq (by ring))
  all_goals first
    | exact mul_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))
    | skip
  · exact mul_nonneg (le_trans (norm_nonneg _) hP) (le_trans (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))) i1)
  · exact mul_nonneg (mul_nonneg (le_trans (norm_nonneg _) hP)
      (le_trans (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))) i1))
      (le_trans (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))) i2)

omit x in
lemma continuous_verticalLine₂ {κ : Type} (σ : κ → ℝ) : Continuous fun s : κ → ℝ => ln σ s :=
  continuous_pi fun k => continuous_const.add ((Complex.continuous_ofReal.comp (continuous_apply k)).mul continuous_const)

lemma continuous_Br_ln {σ : K2 h → ℝ} {zmax : ℝ} (hσ : Reg c ι y' zmax σ) :
    Continuous fun s => Br W i CL CR Y F (ln σ s) := by
  have e := x.env
  have hϑ := e.ϑ
  have hw := fun s => exponentsAtLeast_of_region x (q := ln σ s) (zmax := zmax) (by rwa [realPart_verticalLine])
  have hwc : ∀ t : ThetaPartIndex h ⊕ ThetaPartIndex h, Continuous fun s =>
      Sum.elim (CL.w (qL (ln σ s))) (CR.w (qR (ln σ s))) t := fun t => by
    have hc := continuous_verticalLine₂ σ
    rcases t with t | t
    · exact continuous_iff_continuousAt.2 fun s => ContinuousAt.comp' (g := fun q => CL.w q t)
        (f := fun s => qL (ln σ s)) (w_diff CL t _).continuousAt
        (continuous_pi fun m => (continuous_apply _).comp hc).continuousAt
    · exact continuous_iff_continuousAt.2 fun s => ContinuousAt.comp' (g := fun q => CR.w q t)
        (f := fun s => qR (ln σ s)) (w_diff CR t _).continuousAt
        (continuous_pi fun m => (continuous_apply _).comp hc).continuousAt
  have hd : ∀ s, IsBoundedSquareSummableDatum c.ϑ M L (ι / 2) (Sum.elim CL.d CR.d s) := fun s => by
    cases s with
    | inl s => exact e.okL.good s
    | inr s => exact e.okR.good s
  have hmean : ∀ cf : ThetaPartIndex h ⊕ ThetaPartIndex h → ℂ, (∀ t, ‖cf t‖ ≤ 1) → Continuous fun s =>
      W.placewiseMean i F (comb cf (Sum.elim CL.d CR.d) (Sum.elim (CL.w (qL (ln σ s))) (CR.w (qR (ln σ s))))) := fun cf hcf =>
    continuousOn_univ.1 (((e.mean B c W e.ax e.a3).2 i l e.l1 F e.mem).2.2.2.1 (K2 h → ℝ) univ _ M1
      (fun p => (comb_cont e.hmo e.ax hwc p).continuousOn)
      (fun s _ p => (comb_ball e hcf hd (fun t => by
        rcases t with t | t
        · exact le_trans (by linarith) ((hw s).1 t)
        · exact le_trans (by linarith) ((hw s).2 t)) p).trans (by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ e.hM1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        simp [two_mul, add_mul])))
  have hP : ∀ (b : Bool) (p : B.P), Continuous (fun s => CL.P b (qL (ln σ s)) p) ∧
      Continuous (fun s => CR.P b (qR (ln σ s)) p) := fun b p =>
    ⟨comb_cont e.hmo e.ax (fun t => hwc (Sum.inl t)) p, comb_cont e.hmo e.ax (fun t => hwc (Sum.inr t)) p⟩
  have hnum : ∀ b b', Continuous fun s => numReg (CL.P b (qL (ln σ s))) (CR.P b' (qR (ln σ s))) Y := fun b b' => by
    simp only [numReg, cut_eq e, mono, Finsupp.prod, pw]
    exact continuous_finsetSum _ fun μ _ => (continuous_const.mul
      (continuous_finsetProd _ fun p _ => ((hP b p).1.mul (hP b' _).2).pow _)).div_const _
  have m1 := hmean (Sum.elim sgn sgn) fun s => by cases s <;> exact sgn_norm _
  have m2 := hmean (Sum.elim sgn 0) fun s => by cases s <;> simp [sgn_norm]
  have m3 := hmean (Sum.elim 0 sgn) fun s => by cases s <;> simp [sgn_norm]
  have e1 : ∀ (cf cf' : ThetaPartIndex h → ℂ) (q : K2 h → ℂ),
      comb (Sum.elim cf cf') (Sum.elim CL.d CR.d) (Sum.elim (CL.w (qL q)) (CR.w (qR q))) =
        comb cf CL.d (CL.w (qL q)) + comb cf' CR.d (CR.w (qR q)) := fun cf cf' q => by
    funext p; simp [comb, Fintype.sum_sum_type]
  have ez : ∀ (C : BracketCopyData B.toPlaces h) (q : J h → ℂ), comb (0 : ThetaPartIndex h → ℂ) C.d (C.w q) = 0 := fun C q => by
    funext p; simp [comb]
  simp only [e1, ez, add_zero, zero_add] at m1 m2 m3
  exact (((((((hnum true true).mul (hnum true false)).mul (hnum false true)).mul (hnum false false)).mul m1).sub m2).sub
    m3).add continuous_const

lemma continuous_Pk_ln {σ : K2 h → ℝ} {zmax : ℝ} (hσ : Reg c ι y' zmax σ) : Continuous fun s => KernelProduct CL CR vdm j Z (ln σ s) :=
  continuous_iff_continuousAt.2 fun s => ContinuousAt.comp' (g := KernelProduct CL CR vdm j Z) (f := fun s => ln σ s)
    (differentiableAt_Pk x vdm (q := ln σ s) (zmax := zmax) (by rwa [realPart_verticalLine])).continuousAt (continuous_verticalLine₂ σ).continuousAt

lemma continuous_comp_verticalLine (σ : K2 h → ℝ) (k : K2 h) : Continuous fun s => G (ln σ s k) :=
  x.Gd.continuous.comp ((continuous_apply k).comp (continuous_verticalLine₂ σ))

lemma continuous_comp_verticalLine_div {σ : K2 h → ℝ} (k : K2 h) (hk : σ k ≠ 0) : Continuous fun s => G (ln σ s k) / ln σ s k :=
  (continuous_comp_verticalLine x σ k).div ((continuous_apply k).comp (continuous_verticalLine₂ σ)) fun s h => hk (by simpa [ln] using congrArg Complex.re h)

lemma I0_cont {σ : K2 h → ℝ} {zmax : ℝ} (hσ : Reg c ι y' zmax σ) (hl : σ (Sum.inl (Sum.inr 0)) ≠ 0)
    (hr : σ (Sum.inr (Sum.inr 0)) ≠ 0) : Continuous fun s => I0 W i CL CR vdm j Z Y F G (ln σ s) := by
  unfold I0
  exact (((continuous_Pk_ln x vdm hσ).mul (continuous_comp_verticalLine_div x _ hl)).mul (continuous_comp_verticalLine_div x _ hr)).mul (continuous_Br_ln x hσ)

end ArtinGaloisProofs.EmptyConfigurationTerm
