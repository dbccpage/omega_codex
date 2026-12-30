import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DerivativeStability.Assembly
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.DerivativeStability
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey

theorem sq4 (p q : ℝ≥0∞) : (p + q) ^ 2 ≤ 4 * p ^ 2 + 4 * q ^ 2 := by
  rcases le_total p q with h | h
  · calc (p + q) ^ 2 ≤ (2 * q) ^ 2 := by gcongr; rw [two_mul]; exact add_le_add h le_rfl
      _ = 4 * q ^ 2 := by ring
      _ ≤ _ := le_add_self
  · calc (p + q) ^ 2 ≤ (2 * p) ^ 2 := by gcongr; rw [two_mul]; exact add_le_add le_rfl h
      _ = 4 * p ^ 2 := by ring
      _ ≤ _ := le_self_add

theorem tendsto_lintegral_sub_riesz_scheffe {α ι : Type} [MeasurableSpace α] (ν : Measure α) {l : Filter ι} [l.IsCountablyGenerated]
    (u : ι → α → ℂ) (F : α → ℂ) (hu : ∀ i, Measurable (u i)) (hF : Measurable F)
    (hlim : ∀ x, Tendsto (fun i => u i x) l (𝓝 (F x)))
    (hnorm : ∀ i, ∫⁻ x, ‖u i x‖ₑ ^ 2 ∂ν = ∫⁻ x, ‖F x‖ₑ ^ 2 ∂ν) (hfin : ∫⁻ x, ‖F x‖ₑ ^ 2 ∂ν ≠ ⊤) :
    Tendsto (fun i => ∫⁻ x, ‖u i x - F x‖ₑ ^ 2 ∂ν) l (𝓝 0) := by
  by_cases hl : l.NeBot
  swap
  · rw [not_neBot.1 hl]; exact tendsto_bot
  set M := ∫⁻ x, ‖F x‖ₑ ^ 2 ∂ν with hM
  have ha_meas : ∀ i, Measurable (fun x => ‖u i x - F x‖ₑ ^ 2) := fun i => (((hu i).sub hF).enorm).pow_const 2
  have hb_meas : ∀ i, Measurable (fun x => 4 * ‖u i x‖ₑ ^ 2 + 4 * ‖F x‖ₑ ^ 2) := fun i =>
    (((hu i).enorm.pow_const 2).const_mul 4).add ((hF.enorm.pow_const 2).const_mul 4)
  have hab : ∀ i x, ‖u i x - F x‖ₑ ^ 2 ≤ 4 * ‖u i x‖ₑ ^ 2 + 4 * ‖F x‖ₑ ^ 2 := fun i x =>
    (pow_le_pow_left₀ (by simp) (enorm_sub_le) 2).trans (sq4 _ _)
  have hb : ∀ i, ∫⁻ x, (4 * ‖u i x‖ₑ ^ 2 + 4 * ‖F x‖ₑ ^ 2) ∂ν = 8 * M := fun i => by
    rw [lintegral_add_left (((hu i).enorm.pow_const 2).const_mul 4), lintegral_const_mul _ ((hu i).enorm.pow_const 2),
      lintegral_const_mul _ (hF.enorm.pow_const 2), hnorm i, ← hM]
    ring
  have h8 : 8 * M ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hfin
  have hafin : ∀ i, ∫⁻ x, ‖u i x - F x‖ₑ ^ 2 ∂ν ≤ 8 * M := fun i =>
    (lintegral_mono (hab i)).trans (hb i).le
  have hsub : ∀ i, ∫⁻ x, ((4 * ‖u i x‖ₑ ^ 2 + 4 * ‖F x‖ₑ ^ 2) - ‖u i x - F x‖ₑ ^ 2) ∂ν =
      8 * M - ∫⁻ x, ‖u i x - F x‖ₑ ^ 2 ∂ν := fun i => by
    rw [lintegral_sub (ha_meas i) (ne_top_of_le_ne_top h8 (hafin i)) (ae_of_all _ (hab i)), hb i]
  have hcb : Continuous (fun z : ℂ => 4 * ‖z‖ₑ ^ 2) :=
    (ENNReal.continuous_const_mul (by norm_num)).comp ((ENNReal.continuous_pow 2).comp continuous_enorm)
  have hpt : ∀ x, Tendsto (fun i => (4 * ‖u i x‖ₑ ^ 2 + 4 * ‖F x‖ₑ ^ 2) - ‖u i x - F x‖ₑ ^ 2) l
      (𝓝 ((4 * ‖F x‖ₑ ^ 2 + 4 * ‖F x‖ₑ ^ 2) - 0)) := fun x => by
    have t1 : Tendsto (fun i => 4 * ‖u i x‖ₑ ^ 2 + 4 * ‖F x‖ₑ ^ 2) l (𝓝 (4 * ‖F x‖ₑ ^ 2 + 4 * ‖F x‖ₑ ^ 2)) :=
      ((hcb.tendsto _).comp (hlim x)).add tendsto_const_nhds
    have hca : Continuous (fun z : ℂ => ‖z - F x‖ₑ ^ 2) := (ENNReal.continuous_pow 2).comp (continuous_enorm.comp (continuous_id.sub continuous_const))
    have t2 : Tendsto (fun i => ‖u i x - F x‖ₑ ^ 2) l (𝓝 0) := by
      have := (hca.tendsto (F x)).comp (hlim x)
      simpa [Function.comp_def] using this
    refine ENNReal.Tendsto.sub t1 t2 (Or.inr ENNReal.zero_ne_top)
  have hfat := lintegral_liminf_le (μ := ν) (u := l)
    (f := fun i x => (4 * ‖u i x‖ₑ ^ 2 + 4 * ‖F x‖ₑ ^ 2) - ‖u i x - F x‖ₑ ^ 2) (fun i => (hb_meas i).sub (ha_meas i))
  have hlhs : ∫⁻ x, liminf (fun i => (4 * ‖u i x‖ₑ ^ 2 + 4 * ‖F x‖ₑ ^ 2) - ‖u i x - F x‖ₑ ^ 2) l ∂ν = 8 * M := by
    rw [lintegral_congr (fun x => (hpt x).liminf_eq)]
    simp only [tsub_zero]
    rw [lintegral_add_left ((hF.enorm.pow_const 2).const_mul 4), lintegral_const_mul _ (hF.enorm.pow_const 2), ← hM]
    ring
  rw [hlhs] at hfat
  simp_rw [hsub] at hfat
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra H
  have hfr : ∃ᶠ i in l, ε < ∫⁻ x, ‖u i x - F x‖ₑ ^ 2 ∂ν := by
    rw [Filter.not_eventually] at H
    exact H.mono fun i hi => lt_of_not_ge hi
  have h2 : liminf (fun i => 8 * M - ∫⁻ x, ‖u i x - F x‖ₑ ^ 2 ∂ν) l ≤ 8 * M - ε :=
    liminf_le_of_frequently_le' (hfr.mono fun i hi => tsub_le_tsub_left hi.le _)
  have h3 := hfat.trans h2
  by_cases h0 : 8 * M = 0
  · obtain ⟨i, hi⟩ := hfr.exists
    exact absurd (hi.trans_le ((hafin i).trans h0.le)) ENNReal.not_lt_zero
  · exact absurd h3 (not_le.2 (ENNReal.sub_lt_self h8 h0 hε.ne'))

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem isoF (Z : Fix k r) (f : RamanujanSelberg.G k r → ℝ≥0∞) (hf : ∀ (γ : RationalGeneralLinear k r) g, f (γ.1 * g) = f g) (x : RamanujanSelberg.G k r) :
    ∫⁻ g in Z.D, f (g * x) ∂Z.μ = ∫⁻ g in Z.D, f g ∂Z.μ := by
  haveI := Z.h
  haveI : Z.μ.IsMulRightInvariant := (ArtinGalois.AdelicMeasuresSpectralDensities.zUni_holds k r Z).1
  haveI := smulInv Z
  haveI : Countable (RationalGeneralLinear k r) := countable_rationalPoints₆
  have hmp : MeasurePreserving (fun g : RamanujanSelberg.G k r => g * x) Z.μ Z.μ := measurePreserving_mul_right Z.μ x
  have hme : MeasurableEmbedding (fun g : RamanujanSelberg.G k r => g * x) := (Homeomorph.mulRight x).measurableEmbedding
  rw [hmp.setLIntegral_comp_emb hme f Z.D]
  have hfd : IsFundamentalDomain (RationalGeneralLinear k r) ((fun g : RamanujanSelberg.G k r => g * x) '' Z.D) Z.μ := by
    have hq : Measure.QuasiMeasurePreserving (Equiv.mulRight x).symm Z.μ Z.μ := by
      rw [Equiv.mulRight_symm]; exact (measurePreserving_mul_right Z.μ x⁻¹).quasiMeasurePreserving
    exact Z.fd.image_of_equiv (Equiv.mulRight x) hq (Equiv.refl _) (fun γ y => by
      show (γ • y) * x = γ • (y * x)
      rw [Subgroup.smul_def, Subgroup.smul_def, smul_eq_mul, smul_eq_mul, mul_assoc])
  exact hfd.setLIntegral_eq Z.fd _ (fun γ y => by rw [Subgroup.smul_def, smul_eq_mul, hf])

theorem ihdStr : ArtinGalois.AutomorphicHeckeAnalysis.TranslationStronglyContinuous := by
  intro k _ _ _ r Z hr F a hFc hFl hFm
  have hPc := Pt_cont (k := k) (r := r) a
  have hE : ∀ H : RamanujanSelberg.G k r → ℂ, AEStronglyMeasurable H (Z.μ.restrict Z.D) →
      eLpNorm H 2 (Z.μ.restrict Z.D) = (∫⁻ g in Z.D, ‖H g‖ₑ ^ 2 ∂Z.μ) ^ (1 / 2 : ℝ) :=
    fun H hH => by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hH]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hfinF : ∫⁻ g in Z.D, ‖F g‖ₑ ^ 2 ∂Z.μ ≠ ⊤ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hFm.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at this
    exact this.ne
  have hlim := tendsto_lintegral_sub_riesz_scheffe (Z.μ.restrict Z.D) (l := 𝓝 (0 : ℝ)) (fun t g => F (g * Pt a t)) F
    (fun t => (hFc.comp (continuous_id.mul continuous_const)).measurable) hFc.measurable
    (fun g => by
      have hc : Continuous (fun t : ℝ => F (g * Pt a t)) := hFc.comp (continuous_const.mul hPc)
      have := hc.tendsto 0
      simpa [Pt_zero] using this)
    (fun t => isoF Z (fun g => ‖F g‖ₑ ^ 2) (fun γ g => by simp only [hFl]) (Pt a t)) hfinF
  have h12 : Tendsto (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  exact (h12.comp hlim).congr fun t => (hE (fun g => F (g * Pt a t) - F g)
    ((hFc.comp (continuous_id.mul continuous_const)).sub hFc).measurable.aestronglyMeasurable).symm

end ArtinGaloisProofs.DerivativeStability
