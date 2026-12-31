import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.ConvolutionSeries
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def Tm (Z : Fix k r) (maj : RamanujanSelberg.G k r → ℝ≥0∞) (g : RamanujanSelberg.G k r) : ℝ≥0∞ :=
  ∫⁻ u in Z.DU, ∑' a : RationalGeneralLinear k r, maj (u.1⁻¹ * a.1 * g) ∂Z.μU

theorem P_le' (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) (maj : RamanujanSelberg.G k r → ℝ≥0∞) (hle : ∀ x, ‖f x‖ₑ ≤ maj x)
    (g : RamanujanSelberg.G k r) : ‖Z.P f g‖ₑ ≤ Tm Z maj g :=
  (P_le Z f g).trans (lintegral_mono fun u => ENNReal.tsum_le_tsum fun a => hle _)

set_option synthInstance.maxHeartbeats 200000 in
theorem measurable_Tm (Z : Fix k r) (maj : RamanujanSelberg.G k r → ℝ≥0∞) (hmaj : Measurable maj) : Measurable (Tm Z maj) := by
  have := nu_fin Z
  have : SFinite (Z.μU.restrict Z.DU) := inferInstance
  have h : Measurable fun p : AdelicUpperUnipotent k r × RamanujanSelberg.G k r => ∑' a : RationalGeneralLinear k r, maj (p.1.1⁻¹ * a.1 * p.2) :=
    Measurable.ennreal_tsum fun a => hmaj.comp
      (((continuous_subtype_val.comp continuous_fst).inv.mul continuous_const).mul continuous_snd).measurable
  exact h.lintegral_prod_left'

theorem tendsto_poincareSeries_of_dominated (Z : Fix k r) (h : RamanujanSelberg.G k r → ℂ) (maj : RamanujanSelberg.G k r → ℝ≥0∞) (hmaj : Measurable maj)
    (hle : ∀ x, ‖h x‖ₑ ≤ maj x) (hn : ℕ → RamanujanSelberg.G k r → ℂ) (hnc : ∀ n, Continuous (hn n))
    (hnle : ∀ n x, ‖hn n x‖ₑ ≤ ‖h x‖ₑ) (hlim : ∀ x, Tendsto (fun n => hn n x) atTop (𝓝 (h x)))
    (g : RamanujanSelberg.G k r) (hT : Tm Z maj g ≠ ⊤) : Tendsto (fun n => Z.P (hn n) g) atTop (𝓝 (Z.P h g)) := by
  have := nu_fin Z
  have hm : Measurable fun u : AdelicUpperUnipotent k r => ∑' a : RationalGeneralLinear k r, maj (u.1⁻¹ * a.1 * g) :=
    Measurable.ennreal_tsum fun a => hmaj.comp ((continuous_subtype_val.inv.mul continuous_const).mul continuous_const).measurable
  have hae : ∀ᵐ u ∂(Z.μU.restrict Z.DU), ∑' a : RationalGeneralLinear k r, maj (u.1⁻¹ * a.1 * g) ≠ ⊤ := by
    filter_upwards [ae_lt_top hm hT] with u hu using hu.ne
  show Tendsto (fun n => ∫ u in Z.DU, (∑' a : RationalGeneralLinear k r, hn n (u.1⁻¹ * a.1 * g)) * Z.χ u.1 ∂Z.μU) atTop
    (𝓝 (∫ u in Z.DU, (∑' a : RationalGeneralLinear k r, h (u.1⁻¹ * a.1 * g)) * Z.χ u.1 ∂Z.μU))
  refine tendsto_integral_of_dominated_convergence (fun u => (∑' a : RationalGeneralLinear k r, maj (u.1⁻¹ * a.1 * g)).toReal)
    (fun n => ?_) (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hT) (fun n => ?_) ?_
  · exact ((Measurable.tsum fun a => ((hnc n).comp ((continuous_subtype_val.inv.mul continuous_const).mul
      continuous_const)).measurable).mul (ArtinGaloisProofs.SpectralMeasureMeasurability.chi_cont Z).measurable).aestronglyMeasurable
  · filter_upwards [hae] with u hu
    rw [norm_mul, ArtinGaloisProofs.SpectralMeasureMeasurability.chi_norm, mul_one, ← toReal_enorm]
    exact ENNReal.toReal_mono hu (enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun a => (hnle n _).trans (hle _)))
  · filter_upwards [hae] with u hu
    refine Tendsto.mul_const _ ?_
    refine tendsto_tsum_of_dominated_convergence (bound := fun a : RationalGeneralLinear k r => (maj (u.1⁻¹ * a.1 * g)).toReal)
      (ENNReal.summable_toReal hu) (fun a => hlim _) (Eventually.of_forall fun n a => ?_)
    have hfin : maj (u.1⁻¹ * a.1 * g) ≠ ⊤ := ne_top_of_le_ne_top hu
      (ENNReal.le_tsum (f := fun a : RationalGeneralLinear k r => maj (u.1⁻¹ * a.1 * g)) a)
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hfin ((hnle n _).trans (hle _))

theorem dct (Z : Fix k r) (h : RamanujanSelberg.G k r → ℂ) (hc : Continuous h) (maj : RamanujanSelberg.G k r → ℝ≥0∞) (hmaj : Measurable maj)
    (hle : ∀ x, ‖h x‖ₑ ≤ maj x) (hL : ∫⁻ g in Z.D, Tm Z maj g ^ 2 ∂Z.μ ≠ ⊤)
    (hn : ℕ → RamanujanSelberg.G k r → ℂ) (hnc : ∀ n, Continuous (hn n))
    (hnle : ∀ n x, ‖hn n x‖ₑ ≤ ‖h x‖ₑ) (hlim : ∀ x, Tendsto (fun n => hn n x) atTop (𝓝 (h x)))
    (e : ℝ) (he : 0 < e) : ∃ n, eLpNorm (Z.P h - Z.P (hn n)) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal e := by
  have hT := measurable_Tm Z maj hmaj
  have haeT : ∀ᵐ g ∂(Z.μ.restrict Z.D), Tm Z maj g ≠ ⊤ := by
    filter_upwards [ae_lt_top (hT.pow_const 2) hL] with g hg
    intro htop; rw [htop] at hg; simp at hg
  have hPm : ∀ f : RamanujanSelberg.G k r → ℂ, Continuous f → Measurable (Z.P f) := fun f hf => (P_meas Z f hf).measurable
  have H := tendsto_lintegral_of_dominated_convergence' (μ := Z.μ.restrict Z.D)
    (F := fun n g => ‖Z.P h g - Z.P (hn n) g‖ₑ ^ 2) (f := fun _ => 0)
    (fun g => (2 * Tm Z maj g) ^ 2)
    (fun n => (((hPm h hc).sub (hPm _ (hnc n))).enorm.pow_const 2).aemeasurable)
    (fun n => Eventually.of_forall fun g => by
      refine pow_le_pow_left₀ bot_le ((enorm_sub_le).trans ?_) 2
      rw [two_mul]
      exact add_le_add (P_le' Z h maj hle g) (P_le' Z (hn n) maj (fun x => (hnle n x).trans (hle x)) g))
    (by
      simp_rw [mul_pow]
      rw [lintegral_const_mul _ (hT.pow_const 2)]
      exact ENNReal.mul_ne_top (by norm_num) hL)
    (by
      filter_upwards [haeT] with g hg
      have h1 := tendsto_poincareSeries_of_dominated Z h maj hmaj hle hn hnc hnle hlim g hg
      have h2 : Tendsto (fun n => ‖Z.P h g - Z.P (hn n) g‖ₑ) atTop (𝓝 ‖Z.P h g - Z.P h g‖ₑ) :=
        (tendsto_const_nhds.sub h1).enorm
      rw [sub_self, enorm_zero] at h2
      have h3 := ((ENNReal.continuous_pow 2).tendsto 0).comp h2
      simpa [Function.comp_def] using h3)
  rw [lintegral_zero] at H
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal e ^ 2 := by
    have : 0 < ENNReal.ofReal e := ENNReal.ofReal_pos.2 he
    positivity
  obtain ⟨n, hn'⟩ := ((tendsto_order.1 H).2 _ hpos).exists
  refine ⟨n, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (f := Z.P h - Z.P (hn n)) (by norm_num) (by norm_num)
    ((hPm h hc).sub (hPm _ (hnc n))).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Pi.sub_apply, ENNReal.rpow_two]
  calc (∫⁻ x in Z.D, ‖Z.P h x - Z.P (hn n) x‖ₑ ^ 2 ∂Z.μ) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal e ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hn'.le (by norm_num)
    _ = ENNReal.ofReal e := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

end ArtinGaloisProofs.SlicePoincareMembership
