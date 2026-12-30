import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.RegularPairFactor
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LoneResidue
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {m r n : ℕ} {d : Dg m r n} {κ : Fin m → Kind B}
variable {e₁ : ℝ} {M : Set B.Form} {a₀ : B.P → ℂ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ}
variable (X : Ctx W c i e₁ M a₀ med lg) (l : Fin r) (hκ : ∀ a, IsAdmissibleKind W c i M (κ a))

include X hκ in
theorem good_srcReg (a : Fin m) :
    Good W c i d κ fun w z => srcReg W (W.T i ^ e₁) a₀ (av W i d l w z.1 a) (xv W i M κ z a) := by
  obtain ⟨K, hK⟩ := X.regB
  obtain ⟨F, hF⟩ := X.fin
  refine ⟨fun ρ _ _ => Continuous.measurable ?_, ⟨K, fun w h h' z hz => ?_⟩,
    fun z => Differentiable.differentiableOn ?_⟩
  · have ca := continuous_hv_chG_xv (κ := κ) (d := d) X a
    have sa := fun p => cont_sh X.ax.pl (a := fun _ : ℝ × Pt' d => a₀) (fun _ => continuous_const)
      (continuous_shiftParameter (W := W) (i := i) l a ρ) p
    simp only [srcReg]
    exact (sReg_cont (mono' X) X.ax.pl _ F (fun p => (sa p).mul (ca (bar p)).2.1)
        fun q p hp => by simp [pw, sh, (hF p hp).1]).mul
      (sReg_cont (mono' X) X.ax.pl _ F (fun p => ((sa p).mul (ca (bar p)).1).neg)
        fun q p hp => by simp [pw, sh, (hF p hp).1])
  · exact (hK _ _ (gam_re X l h h' z.1 a a).2 (bdd_pt X.ax X.sm (hκ a) _)).2
  · have sd := fun (p : B.P) (x : ℂ) =>
      (diff_sh X.ax.pl a₀ (differentiable_av (W := W) (i := i) (d := d) l z.1 a) p).mul_const x
    simp only [srcReg]
    exact (sReg_diff (mono' X) X.ax.pl _ F (fun p => sd p _)
        fun q p hp => by simp [pw, sh, (hF p hp).1]).mul
      (sReg_diff (mono' X) X.ax.pl _ F (fun p => (sd p _).neg)
        fun q p hp => by simp [pw, sh, (hF p hp).1])

include X hκ in
theorem good_src (hv : d.Valid) (a : Fin m) (ha : a ∉ d.comp (d.cL l)) :
    Good W c i d κ fun w z => src W a₀ (av W i d l w z.1 a) (xv W i M κ z a) := by
  obtain ⟨K, hK⟩ := X.srcB
  obtain ⟨F, hF⟩ := X.fin
  have key : ∀ w θ, av W i d l w θ a = av W i d l 0 θ a ∧ Shift W i (av W i d l 0 θ a) := by
    intro w θ
    rcases av_eq_zero_or_on_fixed_line (W := W) (i := i) l a hv ha 0 θ with ⟨g, e⟩ | ⟨j, g, x, e, cst⟩
    · refine ⟨?_, Or.inl e⟩
      rw [e]; simp [av, Dg.flip, ha, g]
    · refine ⟨cst w, Or.inr ?_⟩
      have := X.sm.ι0
      rw [e]; simp; constructor <;> linarith
  simp only [fun w (z : Pt' d) => (key w z.1).1]
  refine ⟨fun ρ _ _ => Continuous.measurable ?_, ⟨K, fun w _ _ z hz => hK _ (key 0 z.1).2 _ (onC hκ z hz a)⟩,
    fun z => differentiableOn_const _⟩
  have ca := continuous_hv_chG_xv (κ := κ) (d := d) X a
  have hc : Continuous fun q : ℝ × Pt' d => av W i d l 0 q.2.1 a := by
    have h0 := (continuous_shiftParameter (W := W) (i := i) (d := d) l a 0).comp
      (continuous_const.prodMk continuous_snd : Continuous fun q : ℝ × Pt' d => ((0 : ℝ), q.2))
    simpa [Function.comp_def] using h0
  have sa := fun p => cont_sh X.ax.pl (a := fun _ : ℝ × Pt' d => a₀) (fun _ => continuous_const) hc p
  simp only [src, D, pr]
  have : ∀ q : ℝ × Pt' d, (∑' p, sh a₀ (av W i d l 0 q.2.1 a) p * chG W (xv W i M κ q.2 a) (bar p)) =
      ∑ p ∈ F, sh a₀ (av W i d l 0 q.2.1 a) p * chG W (xv W i M κ q.2 a) (bar p) :=
    fun q => tsum_fin F fun p hp => by simp [sh, (hF p hp).1]
  simp only [this]
  exact Complex.continuous_exp.comp (continuous_finsetSum _ fun p _ => (sa p).mul (ca (bar p)).2.2)

include X in
theorem norm_shift_vertexDatum_le_rpow : ∃ K, ∀ (z : Pt' d) (a : Fin m) (α : ℂ), IsAdmissibleKind W c i M (κ a) → -(2 * c.y) ≤ α.re →
    ∀ p, ‖sh (chG W (xv W i M κ z a)) α p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  obtain ⟨K, hK⟩ := norm_shift_pointDatum_le_rpow X.ax X.sm
  exact ⟨K, fun z a α h hα p => hK M (κ a) h _ α hα p⟩

include X in
theorem neg_le_re_av {w : ℂ} (hw : -(2 * c.y) ≤ w.re) (θ : d.s → ℝ) (a : Fin m) :
    -(2 * c.y) ≤ (av W i d l w θ a).re := by
  have := X.sm.ι0; have := X.sm.ιy
  rcases re_av_cases (W := W) (i := i) l w θ a with h | h | h <;> rw [h] <;> linarith

include X hκ in
theorem good_pairing_shift (v : B.P → ℂ) (F : Finset B.P) (hv : ∀ p ∉ F, v p = 0) (a : Fin m) :
    Good W c i d κ fun w z => pr v (sh (chG W (xv W i M κ z a)) (av W i d l w z.1 a)) := by
  obtain ⟨K, hK⟩ := norm_shift_vertexDatum_le_rpow (κ := κ) (d := d) X
  have := X.sm.ι0; have := X.sm.ιy
  simp only [pr, fun w (z : Pt' d) => tsum_fin F (l := fun p => v p *
    sh (chG W (xv W i M κ z a)) (av W i d l w z.1 a) (bar p)) fun p hp => by simp [hv p hp]]
  refine ⟨fun ρ _ _ => Continuous.measurable (continuous_finsetSum _ fun p _ => continuous_const.mul
      (cont_sh X.ax.pl (fun p => (continuous_hv_chG_xv (κ := κ) (d := d) X a p).2.2) (continuous_shiftParameter l a ρ) (bar p))),
    ⟨∑ p ∈ F, ‖v p‖ * (K * (nm (bar p) : ℝ) ^ (-c.ϑ / 2)), fun w h _ z _ => ?_⟩,
    fun z => Differentiable.differentiableOn (Differentiable.fun_sum fun p _ =>
      (differentiable_const _).mul (diff_sh X.ax.pl _ (differentiable_av l z.1 a) (bar p)))⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (hK z a _ (hκ a) (neg_le_re_av X l (by linarith) z.1 a) (bar p)) (norm_nonneg _)

include X hκ in
theorem good_wt (a : Fin m) : Good W c i d κ fun _ z => wt W c i (xv W i M κ z a) := by
  obtain ⟨K, hK⟩ := X.wtB
  exact ⟨fun ρ _ _ => wt_meas X.ax X.sm X.api.2.2.2.2.2.1 (hκ a) (by fun_prop),
    ⟨K / rho W (κ a), fun w _ _ z hz => hK _ (onC hκ z hz a)⟩, fun z => differentiableOn_const _⟩

include X hκ in
theorem good_compactMean : Good W c i d κ fun w z =>
    W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (xv W i M κ z a)) (av W i d l w z.1 a)) := by
  obtain ⟨K, hK⟩ := norm_shift_vertexDatum_le_rpow (κ := κ) (d := d) X
  obtain ⟨K₀, hK0, ha0⟩ := X.a0B
  have := X.sm.ι0; have := X.sm.ιy
  have hB : ∀ (w : ℂ) (z : Pt' d), -(2 * c.y) ≤ w.re → ∀ p,
      ‖(a₀ + ∑ a, sh (chG W (xv W i M κ z a)) (av W i d l w z.1 a)) p‖ ≤
        (K₀ + m * K) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro w z hw p
    rw [Pi.add_apply, Finset.sum_apply, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (ha0 p) ((norm_sum_le _ _).trans ?_))
    refine (Finset.sum_le_sum fun a _ => hK z a _ (hκ a) (neg_le_re_av X l hw z.1 a) p).trans ?_
    simp [mul_assoc]
  have h1 : (1 : W.K → ℂ) ∈ W.LenK i 1 := by
    refine Submodule.subset_span ⟨0, by simp, by simp [len], ?_⟩
    funext g; simp [mono]
  have hmean := (X.api.2.2.2.2.1 B c W X.ax.pl X.ax.a3).2 i 1 le_rfl 1 h1
  refine ⟨fun ρ hρ _ => Continuous.measurable ?_, ?_, fun z => ?_⟩
  · rw [← continuousOn_univ]
    refine hmean.2.2.2.1 (ℝ × Pt' d) Set.univ _ (K₀ + m * K) (fun p => ?_)
      (fun q _ p => hB _ _ (by simp; linarith) p)
    simp only [Pi.add_apply, Finset.sum_apply, continuousOn_univ]
    exact continuous_const.add (continuous_finsetSum _ fun a _ =>
      cont_sh X.ax.pl (fun p => (continuous_hv_chG_xv (κ := κ) (d := d) X a p).2.2) (continuous_shiftParameter l a ρ) p)
  · obtain ⟨C, hC⟩ := X.ax.a3.l32 (K₀ + m * K)
    exact ⟨C, fun w h _ z _ => (hC i).1 _ fun p => hB w z (by linarith) p⟩
  · refine hmean.2.2.2.2 (U W c i) _ (K₀ + m * K) ?_ (fun p => ?_)
      (fun w hw p => hB w z hw.1.le p)
    · exact (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    · simp only [Pi.add_apply, Finset.sum_apply]
      exact ((differentiable_const _).add (Differentiable.fun_sum fun a _ =>
        diff_sh X.ax.pl _ (differentiable_av l z.1 a) p)).differentiableOn

include X in
theorem integral_prod_members_eq_one (α : Fin m → ℂ) (ξ : Fin m → KindPoint B) :
    ∫ o, ∏ a, W.Γs i (α a) (kindPointMembers (ξ a)) o ∂W.μΩ i = 1 := by
  obtain ⟨o₀, h1, h2, -⟩ := X.api.2.2.2.2.2.2 B c W X.ax i
  rw [h2]
  simp [h1]

def FlippedIntegrand (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₁ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ)
    (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n) (κ : Fin m → Kind B)
    (w : ℂ) (z : Pt' d) : ℂ :=
  diagramIntegrand W c i e₁ a₀ med lg (d.flip l) (xv W i M κ z) (av W i d l w z.1)

include X hκ in
theorem good_flippedIntegrand (hv : d.Valid) (hl : d.LoneTrue l) :
    Good W c i d κ (FlippedIntegrand l W c i e₁ M a₀ med lg d κ) := by
  unfold FlippedIntegrand diagramIntegrand
  simp only [integral_prod_members_eq_one X, mul_one]
  obtain ⟨F, hF⟩ := X.fin
  refine ((((Good.mul ?_ ?_).mul ?_).mul ?_).mul (Good.prod _ fun a _ => good_wt X hκ a)).mul
    (good_compactMean X l hκ)
  · refine Good.prod _ fun a _ => Good.prod _ fun b _ => ?_
    by_cases hab : a < b
    · simp only [hab, if_true]
      by_cases h : (a, b) ∈ d.Edges₂
      · have h1 := good_generalPairFactor X l hκ hv h hab.ne
        have h2 := good_regularPairFactor X l hκ (d := d) a b
        obtain ⟨C, hC⟩ := h1.bd
        obtain ⟨C', hC'⟩ := h2.bd
        have h' : (a, b) ∈ (d.flip l).Edges₂ := h
        simp only [h', if_true]
        exact ⟨fun ρ u v => (h1.meas ρ u v).sub (h2.meas ρ u v),
          ⟨C + C', fun w u v z hz => (norm_sub_le _ _).trans (add_le_add (hC w u v z hz) (hC' w u v z hz))⟩,
          fun z => (h1.dif z).sub (h2.dif z)⟩
      · have h' : (a, b) ∉ (d.flip l).Edges₂ := h
        simp only [h', if_false]
        exact good_regularPairFactor X l hκ a b
    · simp only [hab, if_false]; exact Good.const 1
  · refine Good.prod _ fun a _ => ?_
    by_cases h : a ∈ d.MarkedVertices
    · have hout : a ∉ d.comp (d.cL l) := fun ha => (hl.2.1 a ha).2 h
      have h' : a ∈ (d.flip l).MarkedVertices := h
      simp only [h', if_true]
      have h1 := good_src X l hκ hv a hout
      have h2 := good_srcReg X l hκ (d := d) a
      obtain ⟨C, hC⟩ := h1.bd
      obtain ⟨C', hC'⟩ := h2.bd
      exact ⟨fun ρ u v => (h1.meas ρ u v).sub (h2.meas ρ u v),
        ⟨C + C', fun w u v z hz => (norm_sub_le _ _).trans (add_le_add (hC w u v z hz) (hC' w u v z hz))⟩,
        fun z => (h1.dif z).sub (h2.dif z)⟩
    · have h' : a ∉ (d.flip l).MarkedVertices := h
      simp only [h', if_false]
      exact good_srcReg X l hκ a
  · refine Good.prod _ fun j _ => ?_
    by_cases h : j ∈ (d.flip l).s
    · simp only [h, if_true]
      obtain ⟨K, hK⟩ := norm_shift_vertexDatum_le_rpow (κ := κ) (d := d) X
      have := X.sm.ι0; have := X.sm.ιy
      simp only [pr, fun (z : Pt' d) => tsum_fin F (l := fun p => lg j p *
        sh (chG W (xv W i M κ z ((d.flip l).cL j))) 0 (bar p)) fun p hp => by simp [(hF p hp).2.2 j]]
      refine ⟨fun ρ _ _ => Continuous.measurable (continuous_finsetSum _ fun p _ => continuous_const.mul
          (cont_sh X.ax.pl (fun p => (continuous_hv_chG_xv (κ := κ) (d := d) X _ p).2.2) continuous_const (bar p))),
        ⟨∑ p ∈ F, ‖lg j p‖ * (K * (nm (bar p) : ℝ) ^ (-c.ϑ / 2)), fun w _ _ z _ => ?_⟩,
        fun z => differentiableOn_const _⟩
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK z _ _ (hκ _) (by simp; linarith) (bar p)) (norm_nonneg _)
    · simp only [h, if_false]
      exact good_pairing_shift X l hκ (lg j) F (fun p hp => (hF p hp).2.2 j) _
  · exact Good.prod _ fun k _ => good_pairing_shift X l hκ (med k) F (fun p hp => (hF p hp).2.1 k) _

def preFlipVariables (W : TowerWithFamilies B) (i : W.Fam) (d : Dg m r n) (θ : d.s → ℝ) (a : Fin m) : ℂ :=
  match d.g a with
  | none => 0
  | some j => if h : j ∈ d.s then ((4 * W.ι i : ℝ) : ℂ) + θ ⟨j, h⟩ * I else 0

theorem tint_flip_av_zero (hv : d.Valid) (hl : d.LoneTrue l) (θ : d.s → ℝ) (ξ : Fin m → KindPoint B) :
    diagramIntegrand W c i e₁ a₀ med lg (d.flip l) ξ (av W i d l 0 θ) = diagramIntegrand W c i e₁ a₀ med lg d ξ (preFlipVariables W i d θ) := by
  have hA : ∀ a, av W i d l 0 θ a = preFlipVariables W i d θ a := by
    intro a
    by_cases h : a ∈ d.comp (d.cL l)
    · simp [av, preFlipVariables, Dg.flip, h, (hl.2.1 a h).1, hl.1]
    · simp only [av, preFlipVariables, Dg.flip, h, if_false]
      rcases d.g a <;> rfl
  have hz : ∀ a, d.g a = none → preFlipVariables W i d θ a = 0 := fun a h => by simp [preFlipVariables, h]
  have hG : ∀ a b, (if (d.flip l).g a = (d.flip l).g b then (0 : ℂ) else preFlipVariables W i d θ a + preFlipVariables W i d θ b) =
      if d.g a = d.g b then 0 else preFlipVariables W i d θ a + preFlipVariables W i d θ b := by
    intro a b
    have ne : ∀ x, d.g x ≠ some l := fun x hx => hl.1 (hv.1 x l hx)
    by_cases ha : a ∈ d.comp (d.cL l) <;> by_cases hb : b ∈ d.comp (d.cL l) <;>
      simp only [Dg.flip, ha, hb, if_true, if_false]
    · simp [(hl.2.1 a ha).1, (hl.2.1 b hb).1]
    · rw [if_neg (Ne.symm (ne b)), (hl.2.1 a ha).1, hz a (hl.2.1 a ha).1]
      split_ifs with h
      · rw [hz b h.symm, add_zero]
      · rfl
    · rw [if_neg (ne a), (hl.2.1 b hb).1, hz b (hl.2.1 b hb).1]
      split_ifs with h
      · rw [hz a h, add_zero]
      · rfl
  have hL : ∀ j, (if j ∈ (d.flip l).s then (0 : ℂ) else preFlipVariables W i d θ ((d.flip l).cL j)) =
      if j ∈ d.s then 0 else preFlipVariables W i d θ (d.cL j) := by
    intro j
    by_cases hj : j = l
    · subst hj
      have : d.g (d.cL j) = none := (hl.2.1 _ (SimpleGraph.Reachable.refl _)).1
      simp [Dg.flip, hl.1, hz _ this]
    · simp [Dg.flip, hj]
  rw [funext hA]
  simp only [diagramIntegrand, hG, hL]
  rfl

end ArtinGaloisProofs.LoneResidue
