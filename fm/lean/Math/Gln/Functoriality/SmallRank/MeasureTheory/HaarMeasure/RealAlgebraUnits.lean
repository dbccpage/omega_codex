import Mathlib

open scoped Topology Pointwise ENNReal NNReal
open MeasureTheory Filter Set Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.RealAlgebraUnitsHaar
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

theorem cont_norm : Continuous (Algebra.norm ℝ : R → ℝ) := by
  have := ContinuousLinearMap.continuous_det.comp (ContinuousLinearMap.mul ℝ R).continuous
  exact this

variable [MeasurableSpace R] [BorelSpace R]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem exists_haar (ι : G →* R) (hι : IsOpenEmbedding ι) (vol : Measure R) [vol.IsAddHaarMeasure] :
    ∃ l : Measure G, l.IsHaarMeasure ∧
      (∀ F : R → ℂ, (∀ x ∉ range ι, F x = 0) →
        ∫ g, ((|Algebra.norm ℝ (ι g)| : ℝ) : ℂ) * F (ι g) ∂l = ∫ x, F x ∂vol) ∧
      ∀ (c : ℝ) (m : R → ℝ≥0∞), Measurable m → ∫⁻ x, m x ∂vol < ∞ →
        ∫⁻ g, {g | ‖ι g⁻¹‖ ≤ c}.indicator (fun g => m (ι g)) g ∂l < ∞ := by
  have hm := hι.measurableEmbedding
  let m₀ := vol.comap ι
  let δ : G → ℝ≥0 := fun g => Real.nnabs (Algebra.norm ℝ (ι g⁻¹))
  have hδ : Continuous δ := by
    refine continuous_induced_rng.2 ?_
    exact (cont_norm.comp (hι.continuous.comp continuous_inv)).abs
  have hδm : ∀ g y, δ (g * y) = δ g * δ y := fun g y => by simp [δ, mul_comm]
  have hδ1 : ∀ g, δ g⁻¹ * δ g = 1 := fun g => by rw [← hδm]; simp [δ]
  have hδ0 : ∀ g, δ g ≠ 0 := fun g h => by simpa [h] using hδ1 g
  have hδe : Measurable fun g => (δ g : ℝ≥0∞) := hδ.measurable.coe_nnreal_ennreal
  have hmap : ∀ g : G, m₀.map (fun y => g * y) = (δ g : ℝ≥0∞) • m₀ := by
    intro g
    ext s hs
    rw [Measure.map_apply (measurable_const_mul g) hs, Measure.smul_apply, hm.comap_apply, hm.comap_apply]
    have : ι '' ((fun y => g * y) ⁻¹' s) = LinearMap.mulLeft ℝ (ι g⁻¹) '' (ι '' s) := by
      ext x
      simp only [mem_image, mem_preimage, LinearMap.mulLeft_apply, exists_exists_and_eq_and]
      constructor
      · rintro ⟨y, h, rfl⟩; exact ⟨_, h, by rw [← map_mul]; simp⟩
      · rintro ⟨y, h, rfl⟩; exact ⟨g⁻¹ * y, by simpa, by rw [map_mul]⟩
    rw [this, Measure.addHaar_image_linearMap, smul_eq_mul]
    congr 1
    rw [ENNReal.ofReal]; congr 1
    ext; rw [Real.coe_toNNReal _ (abs_nonneg _)]; rfl
  have hl : ∀ F : R → ℝ≥0∞, ∫⁻ g, F (ι g) ∂m₀ = ∫⁻ x in range ι, F x ∂vol := fun F => by
    rw [← hm.map_comap, hm.lintegral_map]
  have hfin : ∀ (c : ℝ) (m : R → ℝ≥0∞), Measurable m → ∫⁻ x, m x ∂vol < ∞ →
      ∫⁻ g, {g | ‖ι g⁻¹‖ ≤ c}.indicator (fun g => m (ι g)) g ∂(m₀.withDensity fun g => δ g) < ∞ := by
    intro c m hmm h
    have hS : MeasurableSet {g : G | ‖ι g⁻¹‖ ≤ c} :=
      (isClosed_le (hι.continuous.comp continuous_inv).norm continuous_const).measurableSet
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R) c).exists_bound_of_continuousOn
      cont_norm.continuousOn
    rw [lintegral_withDensity_eq_lintegral_mul _ hδe (g := {g | ‖ι g⁻¹‖ ≤ c}.indicator fun g => m (ι g))
      ((hmm.comp hm.measurable).indicator hS)]
    have : ∫⁻ g, ENNReal.ofReal C * m (ι g) ∂m₀ < ∞ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hl]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_le_lintegral _ _).trans_lt h)
    refine (lintegral_mono fun g => ?_).trans_lt this
    by_cases hg : ‖ι g⁻¹‖ ≤ c
    · rw [Pi.mul_apply, indicator_of_mem (by exact hg)]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hC _ (by simpa using hg))
    · rw [Pi.mul_apply, indicator_of_notMem (by exact hg)]; simp
  have i1 : (m₀.withDensity fun g => δ g).IsMulLeftInvariant := ⟨fun g => by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF (measurable_const_mul g),
      lintegral_withDensity_eq_lintegral_mul _ hδe (g := fun a => F (g * a))
        (hF.comp (measurable_const_mul g)),
      lintegral_withDensity_eq_lintegral_mul _ hδe hF]
    have := lintegral_map (μ := m₀) (hδe.mul hF) (measurable_const_mul g)
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at this
    simp only [Pi.mul_apply, hδm, ENNReal.coe_mul, mul_assoc] at this
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top] at this
    exact ((ENNReal.mul_right_inj (by simpa using hδ0 g) ENNReal.coe_ne_top).1 this).symm⟩
  have i2 : IsFiniteMeasureOnCompacts (m₀.withDensity fun g => δ g) := ⟨fun K hK => by
    obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn (hι.continuous.comp continuous_inv).continuousOn
    have hK' := hK.image hι.continuous
    have := hfin c ((ι '' K).indicator 1) (measurable_one.indicator hK'.measurableSet)
      (by rw [lintegral_indicator_one hK'.measurableSet]; exact hK'.measure_lt_top)
    have hKm : MeasurableSet K := hm.measurableSet_image.1 hK'.measurableSet
    rw [← lintegral_indicator_one hKm]
    refine (lintegral_mono fun g => ?_).trans_lt this
    by_cases hg : g ∈ K
    · rw [indicator_of_mem hg, indicator_of_mem (by exact hc g hg), indicator_of_mem (mem_image_of_mem _ hg)]
      exact le_rfl
    · rw [indicator_of_notMem hg]; exact zero_le⟩
  have i3 : (m₀.withDensity fun g => δ g).IsOpenPosMeasure := ⟨fun U hU hne h => by
    have h0 : m₀ U = 0 := withDensity_absolutelyContinuous' hδe.aemeasurable
      (ae_of_all _ fun g => by simpa using hδ0 g) h
    rw [hm.comap_apply] at h0
    exact ((hι.isOpenMap U hU).measure_pos vol (hne.image _)).ne' h0⟩
  refine ⟨m₀.withDensity fun g => δ g, {}, fun F hF => ?_, hfin⟩
  rw [integral_withDensity_eq_integral_smul hδ.measurable]
  have : ∀ g, δ g • (((|Algebra.norm ℝ (ι g)| : ℝ) : ℂ) * F (ι g)) = F (ι g) := fun g => by
    have h1 : ((δ g⁻¹ : ℝ≥0) : ℝ) = |Algebra.norm ℝ (ι g)| := by simp [δ]
    rw [← h1, NNReal.smul_def, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← NNReal.coe_mul,
      mul_comm (δ g), hδ1]
    simp
  simp only [this]
  rw [← hm.integral_map, hm.map_comap, setIntegral_eq_integral_of_forall_compl_eq_zero hF]
end UnitaryTraceComparison.RealAlgebraUnitsHaar
