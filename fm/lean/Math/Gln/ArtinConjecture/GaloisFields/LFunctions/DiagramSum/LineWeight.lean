import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramSum.BoundedMeasurable
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ExpansionCollapse
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
open ArtinGaloisProofs.LoneResidue (Ctx Sm Pt' xv preFlipVariables onC cont_sh tsum_fin norm_shift_pointDatum_le_rpow th_pos th_le integral_prod_members_eq_one wg integrable_lineWeight)
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {m r n : ℕ} {d : Dg m r n} {κ : Fin m → Kind B}

section factors
variable {e₁ : ℝ} {M : Set B.Form} {a₀ : B.P → ℂ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ}
variable (X : Ctx W c i e₁ M a₀ med lg) (hκ : ∀ a, IsAdmissibleKind W c i M (κ a))

include X hκ in
theorem boundedMeasurable_meanK : Gd W c i d κ fun z =>
    W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (xv W i M κ z a)) (preFlipVariables W i d z.1 a)) := by
  obtain ⟨K, hK⟩ := norm_shift_pointDatum_le_rpow X.ax X.sm
  obtain ⟨K₀, hK0, ha0⟩ := X.a0B
  have hB : ∀ (z : Pt' d) p, ‖(a₀ + ∑ a, sh (chG W (xv W i M κ z a)) (preFlipVariables W i d z.1 a)) p‖ ≤
      (K₀ + m * K) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro z p
    rw [Pi.add_apply, Finset.sum_apply, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (ha0 p) ((norm_sum_le _ _).trans ?_))
    refine (Finset.sum_le_sum fun a _ => hK M (κ a) (hκ a) _ _ (shift_preFlipVariables X z.1 a).2.2 p).trans ?_
    simp [mul_assoc]
  have h1 : (1 : W.K → ℂ) ∈ W.LenK i 1 := by
    refine Submodule.subset_span ⟨0, by simp, by simp [len], ?_⟩
    funext g; simp [mono]
  have hmean := (X.api.2.2.2.2.1 B c W X.ax.pl X.ax.a3).2 i 1 le_rfl 1 h1
  refine ⟨Continuous.measurable ?_, ?_⟩
  · rw [← continuousOn_univ]
    refine hmean.2.2.2.1 (Pt' d) Set.univ _ (K₀ + m * K) (fun p => ?_) (fun q _ p => hB q p)
    simp only [Pi.add_apply, Finset.sum_apply, continuousOn_univ]
    exact continuous_const.add (continuous_finsetSum _ fun a _ =>
      cont_sh X.ax.pl (fun p => (xc (κ := κ) (d := d) X a p).2.2) (continuous_preFlipVariables a) p)
  · obtain ⟨C, hC⟩ := X.ax.a3.l32 (K₀ + m * K)
    exact ⟨C, fun z _ => (hC i).1 _ fun p => hB z p⟩

include X hκ in
theorem Gd_tint_lineWeight : Gd W c i d κ fun z => diagramIntegrand W c i e₁ a₀ med lg d (xv W i M κ z) (preFlipVariables W i d z.1) := by
  unfold diagramIntegrand
  simp only [integral_prod_members_eq_one X, mul_one]
  obtain ⟨F, hF⟩ := X.fin
  refine ((((Gd.mul ?_ ?_).mul ?_).mul ?_).mul (Gd.prod _ fun a _ => boundedMeasurable_wt X hκ a)).mul (boundedMeasurable_meanK X hκ)
  · refine Gd.prod _ fun a _ => Gd.prod _ fun b _ => ?_
    by_cases hab : a < b
    · simp only [hab, if_true]
      by_cases h : (a, b) ∈ d.Edges₂
      · simp only [h, if_true]
        exact (curveGroupAuxiliary X hκ a b).sub (gd_regularPairFactor X hκ a b)
      · simp only [h, if_false]
        exact gd_regularPairFactor X hκ a b
    · simp only [hab, if_false]; exact Gd.const 1
  · refine Gd.prod _ fun a _ => ?_
    by_cases h : a ∈ d.MarkedVertices
    · simp only [h, if_true]
      exact (boundedMeasurable_src X hκ a).sub (boundedMeasurable_srcReg X hκ a)
    · simp only [h, if_false]
      exact boundedMeasurable_srcReg X hκ a
  · refine Gd.prod _ fun j _ => ?_
    have := X.sm.ι0; have := X.sm.ιy
    by_cases h : j ∈ d.s
    · simp only [h, if_true]
      exact measurableBoundedOnBox_dataPairing X hκ (lg j) F (fun p hp => (hF p hp).2.2 j) continuous_const (fun _ => by simp; linarith) _
    · simp only [h, if_false]
      exact measurableBoundedOnBox_dataPairing X hκ (lg j) F (fun p hp => (hF p hp).2.2 j) (continuous_preFlipVariables _)
        (fun z => (shift_preFlipVariables X z.1 _).2.2) _
  · exact Gd.prod _ fun k _ => measurableBoundedOnBox_dataPairing X hκ (med k) F (fun p hp => (hF p hp).2.1 k) (continuous_preFlipVariables _)
        (fun z => (shift_preFlipVariables X z.1 _).2.2) _

end factors

theorem norm_cpow_mul_kk_line_le (hc : LabelledConfigurationBounds.CutInt) {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1) {Y : ℝ} (hY : 0 < Y) :
    Continuous (fun x : ℝ => (Y : ℂ) ^ ((σ : ℂ) + x * I) * kk ((σ : ℂ) + x * I)) ∧
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ, ‖(Y : ℂ) ^ ((σ : ℂ) + x * I) * kk ((σ : ℂ) + x * I)‖ ≤ C * wg x := by
  obtain ⟨-, G, hGd, -, hkk, hGb⟩ := hc
  obtain ⟨K, hK⟩ := hGb 2 1
  have hne : ∀ x : ℝ, (σ : ℂ) + x * I ≠ 0 := fun x h => by
    have := congrArg Complex.re h; simp at this; linarith
  have e : ∀ x : ℝ, kk ((σ : ℂ) + x * I) = G ((σ : ℂ) + x * I) / ((σ : ℂ) + x * I) :=
    fun x => hkk _ (by simp [h0])
  have hK0 : 0 ≤ K := by
    have := hK 0 (by simp)
    have hp : (0 : ℝ) < (1 + ‖(0 : ℂ)‖) ^ (-((2 : ℕ) : ℝ)) := by positivity
    by_contra hk
    have : K * (1 + ‖(0 : ℂ)‖) ^ (-((2 : ℕ) : ℝ)) < 0 := mul_neg_of_neg_of_pos (not_le.1 hk) hp
    linarith [norm_nonneg (G 0)]
  simp only [e]
  have hc1 : Continuous fun x : ℝ => (Y : ℂ) ^ ((σ : ℂ) + x * I) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hY.ne'))
  have hc2 : Continuous fun x : ℝ => G ((σ : ℂ) + x * I) / ((σ : ℂ) + x * I) :=
    (hGd.continuous.comp (by fun_prop)).div (by fun_prop) hne
  refine ⟨hc1.mul hc2, Y ^ σ * (K / σ), by positivity, fun x => ?_⟩
  have hw_re : ((σ : ℂ) + x * I).re = σ := by simp
  have hw_im : ((σ : ℂ) + x * I).im = x := by simp
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, hw_re, norm_div]
  have hn : σ ≤ ‖(σ : ℂ) + x * I‖ := by
    have := Complex.abs_re_le_norm ((σ : ℂ) + x * I); rwa [hw_re, abs_of_pos h0] at this
  have hx : |x| ≤ ‖(σ : ℂ) + x * I‖ := by
    have := Complex.abs_im_le_norm ((σ : ℂ) + x * I); rwa [hw_im] at this
  have hG := hK ((σ : ℂ) + x * I) (by rw [hw_re, abs_of_pos h0]; exact h1)
  have hpow : (1 + ‖(σ : ℂ) + x * I‖) ^ (-((2 : ℕ) : ℝ)) ≤ wg x := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    unfold wg
    apply inv_anti₀ (by positivity)
    nlinarith [sq_abs x, abs_nonneg x, norm_nonneg ((σ : ℂ) + x * I)]
  have hw0 : 0 ≤ wg x := by unfold wg; positivity
  have h2 : ‖G ((σ : ℂ) + x * I)‖ / ‖(σ : ℂ) + x * I‖ ≤ K * wg x / σ :=
    div_le_div₀ (by positivity) (hG.trans (mul_le_mul_of_nonneg_left hpow hK0)) h0 hn
  calc Y ^ σ * (‖G ((σ : ℂ) + x * I)‖ / ‖(σ : ℂ) + x * I‖) ≤ Y ^ σ * (K * wg x / σ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = Y ^ σ * (K / σ) * wg x := by ring

end ArtinGaloisProofs.ExpansionCollapse
