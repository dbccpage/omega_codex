import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.SumOverKinds
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ExpansionCollapse
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
open ArtinGaloisProofs.LoneResidue (Ctx Sm Pt' xv preFlipVariables onC cont_sh sReg_cont continuous_cutExp tsum_fin continuous_members_half_pointDatum bdd_pt measurable_generalPairFactor wt_meas
  norm_shift_pointDatum_le_rpow th_pos th_le mono' integral_prod_members_eq_one)
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {m r n : ℕ}

structure Gd (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (d : Dg m r n) (κ : Fin m → Kind B) (f : Pt' d → ℂ) : Prop where
  meas : Measurable f
  bd : ∃ C, ∀ z : Pt' d, (∀ a, z.2 a ∈ rng W c i (κ a)) → ‖f z‖ ≤ C

variable {d : Dg m r n} {κ : Fin m → Kind B}

theorem Gd.mul {f g : Pt' d → ℂ} (hf : Gd W c i d κ f) (hg : Gd W c i d κ g) : Gd W c i d κ fun z => f z * g z := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨C', hC'⟩ := hg.bd
  refine ⟨hf.meas.mul hg.meas, ⟨C * C', fun z hz => ?_⟩⟩
  rw [norm_mul]
  exact mul_le_mul (hC z hz) (hC' z hz) (norm_nonneg _) (le_trans (norm_nonneg _) (hC z hz))

theorem Gd.sub {f g : Pt' d → ℂ} (hf : Gd W c i d κ f) (hg : Gd W c i d κ g) : Gd W c i d κ fun z => f z - g z := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨C', hC'⟩ := hg.bd
  exact ⟨hf.meas.sub hg.meas, ⟨C + C', fun z hz => (norm_sub_le _ _).trans (add_le_add (hC z hz) (hC' z hz))⟩⟩

theorem Gd.const (C : ℂ) : Gd W c i d κ fun _ => C := ⟨measurable_const, ⟨‖C‖, fun _ _ => le_rfl⟩⟩

theorem Gd.prod {J : Type} (s : Finset J) {f : J → Pt' d → ℂ} (h : ∀ j ∈ s, Gd W c i d κ (f j)) :
    Gd W c i d κ fun z => ∏ j ∈ s, f j z := by
  induction s using Finset.induction with
  | empty => simpa using Gd.const (W := W) (c := c) (i := i) (d := d) (κ := κ) 1
  | insert j t hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem continuous_preFlipVariables (a : Fin m) : Continuous fun z : Pt' d => preFlipVariables W i d z.1 a := by
  unfold preFlipVariables
  rcases d.g a with _ | j
  · exact continuous_const
  · by_cases h : j ∈ d.s <;> simp only [h, dite_true, dite_false] <;> fun_prop

theorem preFlipVariables_eq_zero_or_re (θ : d.s → ℝ) (a : Fin m) : preFlipVariables W i d θ a = 0 ∨ (preFlipVariables W i d θ a).re = 4 * W.ι i := by
  unfold preFlipVariables
  rcases d.g a with _ | j
  · exact Or.inl rfl
  · by_cases h : j ∈ d.s <;> simp [h]

def ga (W : TowerWithFamilies B) (i : W.Fam) (d : Dg m r n) (θ : d.s → ℝ) (a b : Fin m) : ℂ :=
  if d.g a = d.g b then 0 else preFlipVariables W i d θ a + preFlipVariables W i d θ b

theorem continuous_ga (a b : Fin m) : Continuous fun z : Pt' d => ga W i d z.1 a b := by
  unfold ga
  split_ifs
  · exact continuous_const
  · exact (continuous_preFlipVariables a).add (continuous_preFlipVariables b)

theorem ga_eq_zero_or_re (θ : d.s → ℝ) (a b : Fin m) : ga W i d θ a b = 0 ∨ (ga W i d θ a b).re = 4 * W.ι i ∨
    (ga W i d θ a b).re = 8 * W.ι i := by
  unfold ga
  split_ifs
  · exact Or.inl rfl
  · rcases preFlipVariables_eq_zero_or_re (W := W) (i := i) θ a with h | h <;> rcases preFlipVariables_eq_zero_or_re (W := W) (i := i) θ b with h' | h'
    · left; rw [h, h', add_zero]
    · right; left; rw [h, zero_add]; exact h'
    · right; left; rw [h', add_zero]; exact h
    · right; right; rw [Complex.add_re, h, h']; ring


section factors
variable {e₁ : ℝ} {M : Set B.Form} {a₀ : B.P → ℂ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ}
variable (X : Ctx W c i e₁ M a₀ med lg) (hκ : ∀ a, IsAdmissibleKind W c i M (κ a))

include X in
theorem shift_preFlipVariables (θ : d.s → ℝ) (a : Fin m) : Shift W i (preFlipVariables W i d θ a) ∧ |(preFlipVariables W i d θ a).re| ≤ 1 ∧
    -(2 * c.y) ≤ (preFlipVariables W i d θ a).re := by
  have := X.sm.ι0; have := X.sm.ιy; have := th_le c
  have hy : c.y = c.ϑ / 20 := rfl
  rcases preFlipVariables_eq_zero_or_re (W := W) (i := i) θ a with h | h
  · rw [h]; exact ⟨Or.inl rfl, by simp, by simp; linarith⟩
  · rw [h]; refine ⟨Or.inr ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

include X in
theorem shift_ga (θ : d.s → ℝ) (a b : Fin m) : Shift W i (ga W i d θ a b) ∧ |(ga W i d θ a b).re| ≤ 1 ∧
    0 ≤ (ga W i d θ a b).re := by
  have := X.sm.ι0; have := X.sm.ιy; have := th_le c
  have hy : c.y = c.ϑ / 20 := rfl
  rcases ga_eq_zero_or_re (W := W) (i := i) θ a b with h | h | h
  · rw [h]; exact ⟨Or.inl rfl, by simp, by simp⟩
  · rw [h]; refine ⟨Or.inr ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  · rw [h]; refine ⟨Or.inr ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

include X in
theorem xc (a : Fin m) (p : B.P) :
    (Continuous fun z : Pt' d => hv W (kindPointMembers (xv W i M κ z a)) p) ∧
    (Continuous fun z : Pt' d => hv W (hmL (xv W i M κ z a)) p) ∧
    Continuous fun z : Pt' d => chG W (xv W i M κ z a) p :=
  continuous_members_half_pointDatum X.ax M (κ a) (t := fun z : Pt' d => z.2 a) (by fun_prop) p

include X hκ in
theorem curveGroupAuxiliary (a b : Fin m) :
    Gd W c i d κ fun z => pfG W (ga W i d z.1 a b) (xv W i M κ z a) (xv W i M κ z b) := by
  obtain ⟨K, hK⟩ := X.pfB
  refine ⟨measurable_generalPairFactor X.ax X.sm (hκ a) (hκ b) (continuous_ga a b) (t := fun z : Pt' d => z.2 a)
    (t₁ := fun z : Pt' d => z.2 b) (by fun_prop) (by fun_prop) fun z => (shift_ga X z.1 a b).2.2, ⟨K, fun z hz => ?_⟩⟩
  exact hK _ (shift_ga X z.1 a b).1 _ (onC hκ z hz a) _ (onC hκ z hz b)

include X hκ in
theorem gd_regularPairFactor (a b : Fin m) :
    Gd W c i d κ fun z => regularPairFactor W (W.T i ^ e₁) (ga W i d z.1 a b) (xv W i M κ z a) (xv W i M κ z b) := by
  have hY : 0 < W.T i ^ e₁ := Real.rpow_pos_of_pos X.T1 _
  obtain ⟨K, hK⟩ := X.regB
  refine ⟨Continuous.measurable ?_, ⟨K, fun z hz => ?_⟩⟩
  · have ca := xc (κ := κ) (d := d) X a
    have cb := xc (κ := κ) (d := d) X b
    have cg := continuous_ga (W := W) (i := i) (d := d) a b
    have cut := fun {f : Pt' d → B.P → ℂ} (hf : ∀ p, Continuous fun q => f q p) =>
      continuous_cutExp (mono' X) X.ax.pl _ hY hf
    have s1 := fun p => cont_sh X.ax.pl (fun p => (ca p).1) cg p
    have s2 := fun p => cont_sh X.ax.pl (fun p => (ca p).2.1) cg p
    simp only [regularPairFactor, numReg, denReg]
    exact (((cut fun p => (s2 p).mul (cb (bar p)).2.1).mul (cut fun p => (s1 p).mul (cb (bar p)).1)).mul
      ((cut fun p => ((s1 p).mul (cb (bar p)).2.1).neg).mul (continuous_const.sub
        ((cut fun p => ((s1 p).mul (cb (bar p)).2.1).neg).mul (cut fun p => (s1 p).mul (cb (bar p)).2.1))))).mul
      ((cut fun p => ((s2 p).mul (cb (bar p)).1).neg).mul (continuous_const.sub
        ((cut fun p => ((s2 p).mul (cb (bar p)).1).neg).mul (cut fun p => (s2 p).mul (cb (bar p)).1))))
  · exact (hK _ _ (shift_ga X z.1 a b).2.1 (bdd_pt X.ax X.sm (hκ a) _)).1 _ (bdd_pt X.ax X.sm (hκ b) _)

include X hκ in
theorem boundedMeasurable_srcReg (a : Fin m) :
    Gd W c i d κ fun z => srcReg W (W.T i ^ e₁) a₀ (preFlipVariables W i d z.1 a) (xv W i M κ z a) := by
  obtain ⟨K, hK⟩ := X.regB
  obtain ⟨F, hF⟩ := X.fin
  refine ⟨Continuous.measurable ?_, ⟨K, fun z hz => ?_⟩⟩
  · have ca := xc (κ := κ) (d := d) X a
    have sa := fun p => cont_sh X.ax.pl (a := fun _ : Pt' d => a₀) (fun _ => continuous_const)
      (continuous_preFlipVariables (W := W) (i := i) (d := d) a) p
    simp only [srcReg]
    exact (sReg_cont (mono' X) X.ax.pl _ F (fun p => (sa p).mul (ca (bar p)).2.1)
        fun q p hp => by simp [pw, sh, (hF p hp).1]).mul
      (sReg_cont (mono' X) X.ax.pl _ F (fun p => ((sa p).mul (ca (bar p)).1).neg)
        fun q p hp => by simp [pw, sh, (hF p hp).1])
  · exact (hK _ _ (shift_preFlipVariables X z.1 a).2.1 (bdd_pt X.ax X.sm (hκ a) _)).2

include X hκ in
theorem boundedMeasurable_src (a : Fin m) :
    Gd W c i d κ fun z => src W a₀ (preFlipVariables W i d z.1 a) (xv W i M κ z a) := by
  obtain ⟨K, hK⟩ := X.srcB
  obtain ⟨F, hF⟩ := X.fin
  refine ⟨Continuous.measurable ?_, ⟨K, fun z hz => hK _ (shift_preFlipVariables X z.1 a).1 _ (onC hκ z hz a)⟩⟩
  have ca := xc (κ := κ) (d := d) X a
  have sa := fun p => cont_sh X.ax.pl (a := fun _ : Pt' d => a₀) (fun _ => continuous_const)
    (continuous_preFlipVariables (W := W) (i := i) (d := d) a) p
  simp only [src, D, pr]
  have : ∀ z : Pt' d, (∑' p, sh a₀ (preFlipVariables W i d z.1 a) p * chG W (xv W i M κ z a) (bar p)) =
      ∑ p ∈ F, sh a₀ (preFlipVariables W i d z.1 a) p * chG W (xv W i M κ z a) (bar p) :=
    fun z => tsum_fin F fun p hp => by simp [sh, (hF p hp).1]
  simp only [this]
  exact Complex.continuous_exp.comp (continuous_finsetSum _ fun p _ => (sa p).mul (ca (bar p)).2.2)

include X hκ in
theorem measurableBoundedOnBox_dataPairing (v : B.P → ℂ) (F : Finset B.P) (hv : ∀ p ∉ F, v p = 0) {u : Pt' d → ℂ} (hu : Continuous u)
    (hre : ∀ z, -(2 * c.y) ≤ (u z).re) (b : Fin m) :
    Gd W c i d κ fun z => pr v (sh (chG W (xv W i M κ z b)) (u z)) := by
  obtain ⟨K, hK⟩ := norm_shift_pointDatum_le_rpow X.ax X.sm
  simp only [pr, fun (z : Pt' d) => tsum_fin F (l := fun p => v p *
    sh (chG W (xv W i M κ z b)) (u z) (bar p)) fun p hp => by simp [hv p hp]]
  refine ⟨Continuous.measurable (continuous_finsetSum _ fun p _ => continuous_const.mul
      (cont_sh X.ax.pl (fun p => (xc (κ := κ) (d := d) X b p).2.2) hu (bar p))),
    ⟨∑ p ∈ F, ‖v p‖ * (K * (nm (bar p) : ℝ) ^ (-c.ϑ / 2)), fun z _ => ?_⟩⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hK M (κ b) (hκ b) _ _ (hre z) (bar p)) (norm_nonneg _)

include X hκ in
theorem boundedMeasurable_wt (a : Fin m) : Gd W c i d κ fun z => wt W c i (xv W i M κ z a) := by
  obtain ⟨K, hK⟩ := X.wtB
  exact ⟨wt_meas X.ax X.sm X.api.2.2.2.2.2.1 (hκ a) (t := fun z : Pt' d => z.2 a) (by fun_prop),
    ⟨K / rho W (κ a), fun z hz => hK _ (onC hκ z hz a)⟩⟩

end factors
end ArtinGaloisProofs.ExpansionCollapse
