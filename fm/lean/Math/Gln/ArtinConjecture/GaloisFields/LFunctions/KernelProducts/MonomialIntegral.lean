import Gln.ArtinConjecture.GaloisFields.LFunctions.KernelProducts.TailBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.KernelProducts.SeriesBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.SquareSummability
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LowProductMeanSteps
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.CutoffMomentBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts}

theorem tame_zero_S {i : W.Fam} {n : ℕ} {a : B.P → ℂ} (h : ArtinGalois.A6.Tame W c i n a) (p : B.P) (hp : pl p ∈ W.S)
    (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c) : a p = 0 := by
  obtain ⟨m, s, d, u, J, -, hk, rfl⟩ := h
  refine Finset.sum_eq_zero fun k _ => ?_
  have : d k p = 0 := by
    rcases (hk k).2.2.2 with e | e | ⟨π, -, e⟩ <;> rw [e]
    · simp [TowerWithFamilies.φ, off, hp]
    · simp [TowerWithFamilies.φ, off, st, place_bar₇ hM hW.pl, hp]
    · simp [TowerWithFamilies.dat, off, hp]
  simp [sh, this]

structure Lin (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₂ m : ℝ) : Prop where
  sz : ∀ p z, ‖W.x i p z.2 - ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z‖ ≤ m * nm p
  mem : ∀ p, pl p ∉ W.S → (fun z => W.x i p z.2 - ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z) ∈ W.Len i (nm p)

theorem int_member (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : ArtinGalois.MeanValueSeriesProperties.Poly) {i : W.Fam} (hPl : ∀ (B : Places) (l : B.P → W.Pt i → ℂ) μ z,
    MvPowerSeries.coeff μ (QuadraticExpSeries l) z = MvPowerSeries.coeff μ (QuadraticExpSeries fun p => l p z)) (hW : W.Ax c)
    {e₂ m : ℝ} (hl : Lin W c i e₂ m) {K₁ Ks : ℝ} (hK₁ : 0 ≤ K₁)
    (hKs : ∀ (l : B.P → ℂ) (Y : ℝ) (s : Finset (B.P →₀ ℕ)), 1 ≤ Y → (∀ p, ‖l p‖ ≤ m * nm p) →
      (∀ μ ∈ s, (len μ : ℝ) ≤ Y) →
      ∑ μ ∈ s, ‖mono (fun _ : B.P => (K₁ : ℂ)) μ‖ * ‖MvPowerSeries.coeff μ (QuadraticExpSeries l)‖ ≤ Ks * Y ^ (3 : ℕ))
    {n : ℕ} (hb : ∀ a, ArtinGalois.A6.Tame W c i n a → ∀ p, ‖a p‖ ≤ K₁) (hι : 0 ≤ W.ι i)
    {U : Type} [MeasurableSpace U] {m' : Measure U} {G : U → ℂ} {a : U → B.P → ℂ} (hG : Integrable G m')
    (hti : ∀ u, IsShiftedTame W c i n (a u)) {L : ℝ} (hL1 : 1 ≤ L)
    (hv : ∀ μ : B.P →₀ ℕ, L < len μ → ∫ u, G u * mono (a u) μ ∂m' = 0) :
    ArtinGalois.LabelledConfigurationBounds.coefficientwiseIntegralV W c i e₂ m' G a ∈ W.Len i L ∧
      ∀ z, ‖ArtinGalois.LabelledConfigurationBounds.coefficientwiseIntegralV W c i e₂ m' G a z‖ ≤ (∫ u, ‖G u‖ ∂m') * (Ks * L ^ (3 : ℕ)) := by
  obtain ⟨hbar, hfin, -⟩ := hM B.toPlaces hW.pl
  set S := (hfin L).2.toFinset with hS
  have hS' : ∀ μ : B.P →₀ ℕ, μ ∈ S ↔ (len μ : ℝ) ≤ L := fun μ => by simp [hS]
  have hta : ∀ u, ArtinGalois.A6.Tame W c i n (a u) := fun u => tame_of_isShiftedTame hM hW (hti u) hι
  have e : ArtinGalois.LabelledConfigurationBounds.coefficientwiseIntegralV W c i e₂ m' G a =
      ∑ μ ∈ S, (∫ u, G u * mono (a u) μ ∂m') • MvPowerSeries.coeff μ (ArtinGalois.LabelledConfigurationBounds.V0 W c i e₂) := by
    unfold ArtinGalois.LabelledConfigurationBounds.coefficientwiseIntegralV
    refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
    simp only [Finset.mem_coe, hS']
    by_contra h
    exact hμ (by simp [hv μ (not_le.1 h)])
  rw [e]
  refine ⟨Submodule.sum_mem _ fun μ hμ => ?_, fun z => ?_⟩
  · by_cases hs : ∀ p ∈ μ.support, pl p ∉ W.S
    · refine Submodule.smul_mem _ _ (((hP B c W hW.pl hW.a3).2 i).2.1 ((hS' μ).1 hμ) ?_)
      exact ((hP B c W hW.pl hW.a3).2 i).2.2.2.2.2.2 _ hl.mem μ hs
    · push Not at hs
      obtain ⟨p, hp, hpS⟩ := hs
      have h0 : ∀ u, mono (a u) μ = 0 := fun u => Finset.prod_eq_zero hp (by
        simp only [tame_zero_S (hta u) p hpS hM hW]; rw [zero_pow (Finsupp.mem_support_iff.1 hp)])
      simp [h0]
  · rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ μ ∈ S, ‖((∫ u, G u * mono (a u) μ ∂m') • MvPowerSeries.coeff μ (ArtinGalois.LabelledConfigurationBounds.V0 W c i e₂)) z‖
        ≤ ∑ μ ∈ S, (∫ u, ‖G u‖ ∂m') * (‖mono (fun _ : B.P => (K₁ : ℂ)) μ‖ *
            ‖MvPowerSeries.coeff μ (QuadraticExpSeries fun p => W.x i p z.2 - ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z)‖) := by
          refine Finset.sum_le_sum fun μ _ => ?_
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, ArtinGalois.LabelledConfigurationBounds.V0, hPl _ _ μ z, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _)
          rw [← integral_mul_const]
          refine integral_mono_of_nonneg (ae_of_all _ fun u => norm_nonneg _) (hG.norm.mul_const _)
            (ae_of_all _ fun u => ?_)
          simp only [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_mono_le (b := fun _ : B.P => K₁) (hb _ (hta u)) μ) (norm_nonneg _)
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hKs _ L S hL1 (fun p => hl.sz p z) fun μ hμ => (hS' μ).1 hμ)
            (integral_nonneg fun u => norm_nonneg _)

theorem integral_weight_mul_monomial_eq_zero {e₂ KD : ℝ} {N : ℕ} {i : W.Fam} (E : Env W c i e₂ N KD) {h : ℕ} (hN : 2 + h * 2 ≤ N)
    (hS : ∀ a, ArtinGalois.A6.Tame W c i N a → Summable fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2)
    (vdm : Bool) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ)
    (hη : ∀ a, TwiceDiffBoundedCut 1 (-(h : ℝ)) h (η a)) (hd : ∀ a, T1 W c i (off W.S (dt B (ψ a))))
    (e₄ : ℝ) {Ee Kk : ℝ} (hT : 0 < W.T i) (hTe : (W.T i ^ e₄) ^ W.ι i ≤ Ee)
    (hk : Integrable (fun t : ℝ => kk (W.ι i + t * I)) ∧ ∫ t : ℝ, ‖kk (W.ι i + t * I)‖ ≤ Kk)
    {ζ : ℝ → ℂ} {C lo hi : ℝ} (hζ : TwiceDiffBoundedCut C lo hi ζ) (u : ℂ) :
    ∀ μ : B.P →₀ ℕ, Real.exp (hi + 2 * h * (j + 2 * h)) < len μ →
      ∫ t, ArtinGalois.A9.KernelLineWeight W i vdm ψ η j e₄ ζ u t * mono (ArtinGalois.A9.Θφ W i u t + ArtinGalois.A9.Θψ W i ψ u t) μ = 0 := by
  have hM := E.hM
  have hB := E.hB
  obtain ⟨-, -, G0, hG0, eG, hk1⟩ := line_Q E hN hS vdm ψ η j hη hd e₄ hT hTe hk hζ (u := u) rfl
  obtain ⟨b, hbs, hb⟩ := exists_majorant_pw_and_norm_D_az_le E (by omega) hS ψ hd
  have hz : ∀ t : ArtinGalois.A9.LineParameters h, ∀ a, (ArtinGalois.A9.lz W i t a).re = 2 * W.ι i := fun t a => by simp [ArtinGalois.A9.lz]
  set a : ArtinGalois.A9.LineParameters h → B.P → ℂ := fun t => ArtinGalois.A9.Θφ W i u t + ArtinGalois.A9.Θψ W i ψ u t with ha
  have hlm : ∀ p, Measurable fun t : ArtinGalois.A9.LineParameters h => pw W ψ (ArtinGalois.A9.lz W i t) p := fun p => by
    simp only [pw, ArtinGalois.A9.az, Finset.sum_apply]
    exact (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      continuous_sh hM hB _ (by simp only [ArtinGalois.A9.lz]; fun_prop) _)).measurable
  have ham : ∀ p, Measurable fun t => a t p := fun p => ((good_sum (ψ := ψ) E u).cont p).measurable
  obtain ⟨bb, hbb⟩ := E.bd
  intro μ hμ
  have hμ' : hi + 2 * h * (j + 2 * h) < Real.log (len μ) := by
    rw [← Real.log_exp (hi + _)]; exact Real.log_lt_log (Real.exp_pos _) hμ
  have hf := (GradedExponentials.grd (W := W) (i := i) h u).mono_mem hM hB a (fun p => Real.log (nm p))
    (fun p => (theta_mem ψ E u p).1) μ
  rw [log_len hM hB] at hf
  have key := (GradedExponentials.grd (W := W) (i := i) h u).vanish hM hB hG0 hμ'
    (fun y hy g hg => ⟨(hk1 y g hg).1, (hk1 y g hg).2 hy⟩) hf (measurable_mono ham μ)
    (C := ‖mono (fun p => (bb p : ℂ)) μ‖)
    (fun t => norm_mono_le (fun p => hbb _ (tame_of_isShiftedTame hM E.hW (isShiftedTame_mono (isShiftedTame_theta_add ψ E hd u t) hN) E.hι) p) μ)
    (fun t p => pw W ψ (ArtinGalois.A9.lz W i t) p) hlm (fun p => (theta_mem ψ E u p).2) b
    (fun t p => (hb _ (hz t)).1 p) hbs
  rw [← key, eG]
  exact integral_congr_ae (ae_of_all _ fun t => by simp only [ha]; ring)

end ArtinGaloisProofs.LowProductMeanSteps
