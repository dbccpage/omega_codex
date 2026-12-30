import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.StripHolomorphy
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.IdleVariableShift
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
open ArtinGaloisProofs.LoneResidue (Ctx Sm cont_sh diff_sh sReg_cont sReg_diff continuous_cutExp differentiable_cutExp tsum_fin continuous_members_half_pointDatum bdd_pt measurable_generalPairFactor wt_meas norm_shift_pointDatum_le_rpow zre mem_re th_pos th_le)
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {m r n : ℕ} {d : Dg m r n} {κ : Fin m → Kind B}
variable {e₁ : ℝ} {M : Set B.Form} {a₀ : B.P → ℂ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ}
variable (X : Ctx W c i e₁ M a₀ med lg) (hκ : ∀ a, IsAdmissibleKind W c i M (κ a))

def xw (W : TowerWithFamilies B) (i : W.Fam) (M : Set B.Form) (κ : Fin m → Kind B) (t : Fin m → ℝ) (a : Fin m) : KindPoint B :=
  pt W i M (κ a) (t a)

include X in
theorem continuous_hv_and_chG_xw (a : Fin m) (p : B.P) :
    (Continuous fun q : (d.s → ℝ) × (Fin m → ℝ) => hv W (kindPointMembers (xw W i M κ q.2 a)) p) ∧
    (Continuous fun q : (d.s → ℝ) × (Fin m → ℝ) => hv W (hmL (xw W i M κ q.2 a)) p) ∧
    Continuous fun q : (d.s → ℝ) × (Fin m → ℝ) => chG W (xw W i M κ q.2 a) p :=
  continuous_members_half_pointDatum X.ax M (κ a) (t := fun q : (d.s → ℝ) × (Fin m → ℝ) => q.2 a) (by fun_prop) p

include X hκ in
theorem good_srcReg (a : Fin m) :
    Good W c i d κ fun z t => srcReg W (W.T i ^ e₁) a₀ (al d z a) (xw W i M κ t a) := by
  obtain ⟨K, hK⟩ := X.regB
  obtain ⟨F, hF⟩ := X.fin
  refine ⟨fun ρ _ => Continuous.measurable ?_, ⟨K, fun z h t _ => ?_⟩,
    fun z _ j₀ t => Differentiable.differentiableOn ?_⟩
  · have ca := continuous_hv_and_chG_xw (κ := κ) (d := d) X a
    have sa := fun p => cont_sh X.ax.pl (a := fun _ : (d.s → ℝ) × (Fin m → ℝ) => a₀) (fun _ => continuous_const)
      (continuous_al (continuous_zl ρ) a) p
    simp only [srcReg]
    exact (sReg_cont X.api.1 X.ax.pl _ F (fun p => (sa p).mul (ca (bar p)).2.1)
        fun q p hp => by simp [pw, sh, (hF p hp).1]).mul
      (sReg_cont X.api.1 X.ax.pl _ F (fun p => ((sa p).mul (ca (bar p)).1).neg)
        fun q p hp => by simp [pw, sh, (hF p hp).1])
  · exact (hK _ _ (ga_re_nonneg_and_abs_le_one h X.sm a a).2.2 (bdd_pt X.ax X.sm (hκ a) _)).2
  · have sd := fun (p : B.P) (x : ℂ) => (diff_sh X.ax.pl a₀ (differentiable_al_update z j₀ a) p).mul_const x
    simp only [srcReg]
    exact (sReg_diff X.api.1 X.ax.pl _ F (fun p => sd p _)
        fun q p hp => by simp [pw, sh, (hF p hp).1]).mul
      (sReg_diff X.api.1 X.ax.pl _ F (fun p => (sd p _).neg)
        fun q p hp => by simp [pw, sh, (hF p hp).1])

include X hκ in
theorem good_pairing_shift_chG (v : B.P → ℂ) (F : Finset B.P) (hv : ∀ p ∉ F, v p = 0) (a : Fin m) :
    Good W c i d κ fun z t => pr v (sh (chG W (xw W i M κ t a)) (al d z a)) := by
  obtain ⟨K, hK⟩ := norm_shift_pointDatum_le_rpow X.ax X.sm
  have := X.sm.ι0; have := X.sm.ιy
  simp only [pr, fun (z : d.s → ℂ) (t : Fin m → ℝ) => tsum_fin F (l := fun p => v p *
    sh (chG W (xw W i M κ t a)) (al d z a) (bar p)) fun p hp => by simp [hv p hp]]
  refine ⟨fun ρ _ => Continuous.measurable (continuous_finsetSum _ fun p _ => continuous_const.mul
      (cont_sh X.ax.pl (fun p => (continuous_hv_and_chG_xw (κ := κ) (d := d) X a p).2.2) (continuous_al (continuous_zl ρ) a) (bar p))),
    ⟨∑ p ∈ F, ‖v p‖ * (K * (nm (bar p) : ℝ) ^ (-c.ϑ / 2)), fun z h t _ => ?_⟩,
    fun z _ j₀ t => Differentiable.differentiableOn (Differentiable.fun_sum fun p _ =>
      (differentiable_const _).mul (diff_sh X.ax.pl _ (differentiable_al_update z j₀ a) (bar p)))⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (hK M (κ a) (hκ a) _ _ (by linarith [(al_re_nonneg_and_le h X.sm a).1]) (bar p)) (norm_nonneg _)

include X hκ in
theorem good_pairing_shift_chG_zero (v : B.P → ℂ) (F : Finset B.P) (hv : ∀ p ∉ F, v p = 0) (a : Fin m) :
    Good W c i d κ fun _ t => pr v (sh (chG W (xw W i M κ t a)) 0) := by
  obtain ⟨K, hK⟩ := norm_shift_pointDatum_le_rpow X.ax X.sm
  have := X.sm.ι0; have := X.sm.ιy
  simp only [pr, fun (t : Fin m → ℝ) => tsum_fin F (l := fun p => v p *
    sh (chG W (xw W i M κ t a)) 0 (bar p)) fun p hp => by simp [hv p hp]]
  refine ⟨fun ρ _ => Continuous.measurable (continuous_finsetSum _ fun p _ => continuous_const.mul
      (cont_sh X.ax.pl (fun p => (continuous_hv_and_chG_xw (κ := κ) (d := d) X a p).2.2) continuous_const (bar p))),
    ⟨∑ p ∈ F, ‖v p‖ * (K * (nm (bar p) : ℝ) ^ (-c.ϑ / 2)), fun z h t _ => ?_⟩,
    fun z _ j₀ t => differentiableOn_const _⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hK M (κ a) (hκ a) _ _ (by simp; linarith) (bar p)) (norm_nonneg _)

include X hκ in
theorem good_src (a : Fin m) :
    Good W c i d κ fun z t => src W a₀ (al d z a) (xw W i M κ t a) := by
  obtain ⟨F, hF⟩ := X.fin
  have e : ∀ z (t : Fin m → ℝ), src W a₀ (al d z a) (xw W i M κ t a) =
      Complex.exp (pr (sh a₀ (al d z a)) (chG W (xw W i M κ t a))) := fun z t => rfl
  obtain ⟨K, hK⟩ := norm_shift_pointDatum_le_rpow X.ax X.sm
  have := X.sm.ι0; have := X.sm.ιy
  simp only [e, pr, fun (z : d.s → ℂ) (t : Fin m → ℝ) => tsum_fin F (l := fun p => sh a₀ (al d z a) p *
    chG W (xw W i M κ t a) (bar p)) fun p hp => by simp [sh, (hF p hp).1]]
  refine ⟨fun ρ _ => Continuous.measurable (Complex.continuous_exp.comp (continuous_finsetSum _ fun p _ =>
      (cont_sh X.ax.pl (a := fun _ : (d.s → ℝ) × (Fin m → ℝ) => a₀) (fun _ => continuous_const)
        (continuous_al (continuous_zl ρ) a) p).mul (continuous_hv_and_chG_xw (κ := κ) (d := d) X a (bar p)).2.2)),
    ⟨Real.exp (∑ p ∈ F, ‖a₀ p‖ * (K * (nm (bar p) : ℝ) ^ (-c.ϑ / 2))), fun z h t _ => ?_⟩,
    fun z _ j₀ t => ((Differentiable.fun_sum fun p _ =>
      (diff_sh X.ax.pl a₀ (differentiable_al_update z j₀ a) p).mul_const _).cexp).differentiableOn⟩
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun p _ => ?_)))
  rw [norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
  · have hn : (1 : ℝ) ≤ nm p := by exact_mod_cast ArtinGaloisProofs.LoneResidue.placeNorm_pos₆ X.ax.pl p
    rw [sh, norm_mul, Complex.norm_natCast_cpow_of_pos (ArtinGaloisProofs.LoneResidue.placeNorm_pos₆ X.ax.pl p), Complex.neg_re]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith [(al_re_nonneg_and_le h X.sm a).1]))
  · have h0 : sh (chG W (xw W i M κ t a)) 0 (bar p) = chG W (xw W i M κ t a) (bar p) := by simp [sh]
    rw [← h0]
    exact hK M (κ a) (hκ a) (t a) 0 (by simp; linarith) (bar p)

include X hκ in
theorem good_regularPairFactor (a b : Fin m) :
    Good W c i d κ fun z t => regularPairFactor W (W.T i ^ e₁) (ga d z a b) (xw W i M κ t a) (xw W i M κ t b) := by
  have hY : 0 < W.T i ^ e₁ := Real.rpow_pos_of_pos X.T1 _
  obtain ⟨K, hK⟩ := X.regB
  refine ⟨fun ρ _ => Continuous.measurable ?_, ⟨K, fun z h t _ => ?_⟩,
    fun z _ j₀ t => Differentiable.differentiableOn ?_⟩
  · have ca := continuous_hv_and_chG_xw (κ := κ) (d := d) X a
    have cb := continuous_hv_and_chG_xw (κ := κ) (d := d) X b
    have cg := continuous_ga₂ (d := d) (continuous_zl (m := m) ρ) a b
    have cut := fun {f : (d.s → ℝ) × (Fin m → ℝ) → B.P → ℂ} (hf : ∀ p, Continuous fun q => f q p) =>
      continuous_cutExp X.api.1 X.ax.pl _ hY hf
    have s1 := fun p => cont_sh X.ax.pl (fun p => (ca p).1) cg p
    have s2 := fun p => cont_sh X.ax.pl (fun p => (ca p).2.1) cg p
    simp only [regularPairFactor, numReg, denReg]
    exact (((cut fun p => (s2 p).mul (cb (bar p)).2.1).mul (cut fun p => (s1 p).mul (cb (bar p)).1)).mul
      ((cut fun p => ((s1 p).mul (cb (bar p)).2.1).neg).mul (continuous_const.sub
        ((cut fun p => ((s1 p).mul (cb (bar p)).2.1).neg).mul (cut fun p => (s1 p).mul (cb (bar p)).2.1))))).mul
      ((cut fun p => ((s2 p).mul (cb (bar p)).1).neg).mul (continuous_const.sub
        ((cut fun p => ((s2 p).mul (cb (bar p)).1).neg).mul (cut fun p => (s2 p).mul (cb (bar p)).1))))
  · exact (hK _ _ (ga_re_nonneg_and_abs_le_one h X.sm a b).2.1 (bdd_pt X.ax X.sm (hκ a) _)).1 _ (bdd_pt X.ax X.sm (hκ b) _)
  · have cut := fun {f : ℂ → B.P → ℂ} (hf : ∀ p, Differentiable ℂ fun q => f q p) =>
      differentiable_cutExp X.api.1 X.ax.pl _ hY hf
    have sd := fun (v : B.P → ℂ) (p : B.P) (x : ℂ) => (diff_sh X.ax.pl v (differentiable_ga_update z j₀ a b) p).mul_const x
    simp only [regularPairFactor, numReg, denReg]
    exact (((cut fun p => sd _ p _).mul (cut fun p => sd _ p _)).mul
      ((cut fun p => (sd _ p _).neg).mul ((differentiable_const _).sub
        ((cut fun p => (sd _ p _).neg).mul (cut fun p => sd _ p _))))).mul
      ((cut fun p => (sd _ p _).neg).mul ((differentiable_const _).sub
        ((cut fun p => (sd _ p _).neg).mul (cut fun p => sd _ p _))))

include X hκ in
theorem good_wt (a : Fin m) : Good W c i d κ fun _ t => wt W c i (xw W i M κ t a) := by
  obtain ⟨K, hK⟩ := X.wtB
  exact ⟨fun ρ _ => wt_meas X.ax X.sm X.api.2.2.2.2.2.1 (hκ a)
      (t := fun q : (d.s → ℝ) × (Fin m → ℝ) => q.2 a) (by fun_prop),
    ⟨K / rho W (κ a), fun z _ t ht => hK _ ⟨hκ a, t a, ht a, rfl⟩⟩, fun z _ j₀ t => differentiableOn_const _⟩

variable (hF : (∀ i (κ κ₁ : Kind B), DifferentiableOn ℂ (fun v : ℂ × ℂ × ℂ => pfG W v.1 (κ, v.2.1) (κ₁, v.2.2))
    {v | ∀ a ∈ kindPointMembers (κ, v.2.1), ∀ b ∈ kindPointMembers (κ₁, v.2.2), W.Pool c i a.1 ∧ W.Pool c i b.1 ∧ |a.2.re| + |b.2.re| < v.1.re}))
variable (hB : ∃ K, ∀ (γ : ℂ) ξ ξ₁ x x₁, FactorConvergenceClaims.MembersInStrip W c i x ξ → FactorConvergenceClaims.MembersInStrip W c i x₁ ξ₁ → x + x₁ + W.ι i / 2 ≤ γ.re →
    ‖pfG W γ ξ ξ₁‖ ≤ K)

include X hκ hF hB in
theorem good_groupPairFactor (hv : d.Valid) (a b : Fin m) :
    Good W c i d κ fun z t => pfG W (ga d z a b) (xw W i M κ t a) (xw W i M κ t b) := by
  have := X.sm.ι0
  have hm := fun (t : Fin m → ℝ) x => mem_tight X.ax X.sm (hκ x) (t x)
  have hmeas : ∀ ρ : d.s → ℝ, (∀ j, (ρ j : ℂ) ∈ V W c i) →
      Measurable fun q : (d.s → ℝ) × (Fin m → ℝ) =>
        pfG W (ga d (zl ρ q.1) a b) (xw W i M κ q.2 a) (xw W i M κ q.2 b) := fun ρ h =>
    measurable_generalPairFactor X.ax X.sm (hκ a) (hκ b) (continuous_ga₂ (continuous_zl ρ) a b) (by fun_prop) (by fun_prop)
      fun q => (ga_re_nonneg_and_abs_le_one (fun j => zl_mem_V h q.1 j) X.sm a b).1
  by_cases h : d.g a = d.g b
  · obtain ⟨K, hK⟩ := X.pfB
    have e : ∀ z, ga d z a b = 0 := fun z => by simp [ga, h]
    refine ⟨hmeas, ⟨K, fun z _ t ht => ?_⟩, fun z _ j₀ t => ?_⟩
    · rw [e]
      exact hK 0 (Or.inl rfl) _ ⟨hκ a, t a, ht a, rfl⟩ _ ⟨hκ b, t b, ht b, rfl⟩
    · simp only [e]
      exact differentiableOn_const _
  · obtain ⟨K, hK⟩ := hB
    refine ⟨hmeas, ⟨K, fun z hz t _ => hK _ _ _ _ _ (hm t a) (hm t b) ?_⟩, fun z hz j₀ t => ?_⟩
    · linarith [le_re_ga_of_ne hv hz X.sm h]
    · refine (hF i (κ a) (κ b)).comp (f := fun w : ℂ =>
        ((ga d (Function.update z j₀ w) a b, (xw W i M κ t a).2, (xw W i M κ t b).2) : ℂ × ℂ × ℂ))
        (((differentiable_ga_update z j₀ a b).prodMk ((differentiable_const _).prodMk (differentiable_const _))).differentiableOn) ?_
      intro w hw x hx y hy
      have h1 := hm t a x hx
      have h2 := hm t b y hy
      refine ⟨h1.1, h2.1, ?_⟩
      have := le_re_ga_of_ne hv (update_mem_domain hz j₀ hw) X.sm h
      simp only
      linarith [h1.2, h2.2]

include X hκ in
theorem good_meanK : Good W c i d κ fun z t =>
    W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (xw W i M κ t a)) (al d z a)) := by
  obtain ⟨K, hK⟩ := norm_shift_pointDatum_le_rpow X.ax X.sm
  obtain ⟨K₀, hK0, ha0⟩ := X.a0B
  have := X.sm.ι0; have := X.sm.ιy
  have hb : ∀ (z : d.s → ℂ) (t : Fin m → ℝ), (∀ j, z j ∈ V W c i) → ∀ p,
      ‖(a₀ + ∑ a, sh (chG W (xw W i M κ t a)) (al d z a)) p‖ ≤
        (K₀ + m * K) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro z t hz p
    rw [Pi.add_apply, Finset.sum_apply, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (ha0 p) ((norm_sum_le _ _).trans ?_))
    refine (Finset.sum_le_sum fun a _ => hK M (κ a) (hκ a) (t a) _ (by linarith [(al_re_nonneg_and_le hz X.sm a).1]) p).trans ?_
    simp [mul_assoc]
  have h1 : (1 : W.K → ℂ) ∈ W.LenK i 1 := by
    refine Submodule.subset_span ⟨0, by simp, by simp [len], ?_⟩
    funext g; simp [mono]
  have hmean := (X.api.2.2.2.2.1 B c W X.ax.pl X.ax.a3).2 i 1 le_rfl 1 h1
  refine ⟨fun ρ hρ => Continuous.measurable ?_, ?_, fun z hz j₀ t => ?_⟩
  · rw [← continuousOn_univ]
    refine hmean.2.2.2.1 ((d.s → ℝ) × (Fin m → ℝ)) Set.univ _ (K₀ + m * K) (fun p => ?_)
      (fun q _ p => hb _ _ (fun j => zl_mem_V hρ q.1 j) p)
    simp only [Pi.add_apply, Finset.sum_apply, continuousOn_univ]
    exact continuous_const.add (continuous_finsetSum _ fun a _ =>
      cont_sh X.ax.pl (fun p => (continuous_hv_and_chG_xw (κ := κ) (d := d) X a p).2.2) (continuous_al (continuous_zl ρ) a) p)
  · obtain ⟨C, hC⟩ := X.ax.a3.l32 (K₀ + m * K)
    exact ⟨C, fun z h t _ => (hC i).1 _ fun p => hb z t h p⟩
  · refine hmean.2.2.2.2 (V W c i) _ (K₀ + m * K) V_open (fun p => ?_)
      (fun w hw p => hb _ t (update_mem_domain hz j₀ hw) p)
    simp only [Pi.add_apply, Finset.sum_apply]
    exact ((differentiable_const _).add (Differentiable.fun_sum fun a _ =>
      diff_sh X.ax.pl _ (differentiable_al_update z j₀ a) p)).differentiableOn

def DiagramShiftIntegrand (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₁ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ)
    (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n) (κ : Fin m → Kind B)
    (z : d.s → ℂ) (t : Fin m → ℝ) : ℂ :=
  diagramIntegrand W c i e₁ a₀ med lg d (xw W i M κ t) (al d z)

include X hκ hF hB in
theorem good_diagramShiftIntegrand (hv : d.Valid) : Good W c i d κ (DiagramShiftIntegrand W c i e₁ M a₀ med lg d κ) := by
  unfold DiagramShiftIntegrand diagramIntegrand
  simp only [ArtinGaloisProofs.LoneResidue.integral_prod_members_eq_one X, mul_one]
  obtain ⟨F, hFin⟩ := X.fin
  refine ((((Good.mul ?_ ?_).mul ?_).mul ?_).mul (Good.prod _ fun a _ => good_wt X hκ a)).mul
    (good_meanK X hκ)
  · refine Good.prod _ fun a _ => Good.prod _ fun b _ => ?_
    by_cases hab : a < b
    · simp only [hab, if_true]
      by_cases h : (a, b) ∈ d.Edges₂ <;> simp only [h, if_true, if_false]
      · exact (good_groupPairFactor X hκ hF hB hv a b).sub (good_regularPairFactor X hκ a b)
      · exact good_regularPairFactor X hκ a b
    · simp only [hab, if_false]; exact Good.const 1
  · refine Good.prod _ fun a _ => ?_
    by_cases h : a ∈ d.MarkedVertices <;> simp only [h, if_true, if_false]
    · exact (good_src X hκ a).sub (good_srcReg X hκ a)
    · exact good_srcReg X hκ a
  · refine Good.prod _ fun j _ => ?_
    by_cases h : j ∈ d.s <;> simp only [h, if_true, if_false]
    · exact good_pairing_shift_chG_zero X hκ (lg j) F (fun p hp => (hFin p hp).2.2 j) _
    · exact good_pairing_shift_chG X hκ (lg j) F (fun p hp => (hFin p hp).2.2 j) _
  · exact Good.prod _ fun k _ => good_pairing_shift_chG X hκ (med k) F (fun p hp => (hFin p hp).2.1 k) _

end ArtinGaloisProofs.IdleVariableShift
