import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HaarMeasure.UnitsComap

open MeasureTheory Measure
open scoped ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanUnimodularity

variable {V : Type} [NormedRing V] [NormedAlgebra ℝ V] [FiniteDimensional ℝ V]

def dn (g : Vˣ) : ℝ≥0 := ‖D g.val‖₊⁻¹

theorem dn_cont : Continuous (dn : Vˣ → ℝ≥0) :=
  (D_cont.comp Units.continuous_val).nnnorm.inv₀ fun g => nnnorm_ne_zero_iff.2 (D_ne g)

theorem dn_l (h x : Vˣ) : (dn x : ℝ≥0∞) = (‖D h.val‖₊ : ℝ≥0∞) * dn (h * x) := by
  have h0 : ‖D h.val‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 (D_ne h)
  rw [← ENNReal.coe_mul, dn, dn, Units.val_mul, D_mul, nnnorm_mul, mul_inv, mul_inv_cancel_left₀ h0]

theorem dn_r (h x : Vˣ) : (dn x : ℝ≥0∞) = (‖D h.val‖₊ : ℝ≥0∞) * dn (x * h) := by
  have h0 : ‖D h.val‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 (D_ne h)
  rw [← ENNReal.coe_mul, dn, dn, Units.val_mul, D_mul, nnnorm_mul, mul_inv, mul_comm (‖D x.val‖₊)⁻¹, mul_inv_cancel_left₀ h0]

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Vˣ] [BorelSpace Vˣ]

theorem right_inv (hlr : ∀ g : V, LinearMap.det (LinearMap.mulLeft ℝ g) = LinearMap.det (LinearMap.mulRight ℝ g))
    [LocallyCompactSpace Vˣ] [SecondCountableTopology Vˣ] (ν : Measure Vˣ) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  let μ : Measure V := addHaar
  let μ' : Measure Vˣ := μ.comap Units.val
  let ν0 : Measure Vˣ := μ'.withDensity fun g => (dn g : ℝ≥0∞)
  have me : MeasurableEmbedding (Units.val : Vˣ → V) := emb.measurableEmbedding
  have hd : Measurable fun g : Vˣ => (dn g : ℝ≥0∞) := (ENNReal.continuous_coe.comp dn_cont).measurable
  have c0 : ∀ h : Vˣ, (‖D h.val‖₊ : ℝ≥0∞) ≠ 0 := fun h => ENNReal.coe_ne_zero.2 (nnnorm_ne_zero_iff.2 (D_ne h))
  have hl : ν0.IsMulLeftInvariant := ⟨fun h => wd_map μ' _ hd (h * ·) (measurable_const_mul h) _ (c0 h) ENNReal.coe_ne_top
    (comap_map μ (LinearMap.mulLeft ℝ h.val) (D_ne h) (Equiv.mulLeft h) (measurable_const_mul h) fun u => rfl) (dn_l h)⟩
  have hr : ν0.IsMulRightInvariant := ⟨fun h => wd_map μ' _ hd (· * h) (measurable_mul_const h) _ (c0 h) ENNReal.coe_ne_top
    (by
      have := comap_map μ (LinearMap.mulRight ℝ h.val) (by rw [← hlr]; exact D_ne h) (Equiv.mulRight h)
        (measurable_mul_const h) fun u => rfl
      rw [← hlr] at this
      exact this) (dn_r h)⟩
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : Vˣ)
  have f1 : μ' K ≠ ∞ := by
    rw [me.comap_apply]
    exact (hK.image Units.continuous_val).measure_lt_top.ne
  have f2 : ν0 K ≠ ∞ := by
    rw [withDensity_apply _ hK.measurableSet]
    exact (setLIntegral_lt_top_of_isCompact f1 hK dn_cont).ne
  have f3 : ν0 K ≠ 0 := by
    intro h
    have ac : μ' ≪ ν0 := withDensity_absolutelyContinuous' hd.aemeasurable
      (Filter.Eventually.of_forall fun g => ENNReal.coe_ne_zero.2 (inv_ne_zero (nnnorm_ne_zero_iff.2 (D_ne g))))
    have h2 := ac h
    rw [me.comap_apply] at h2
    have h3 : μ (Units.val '' interior K) = 0 := measure_mono_null (Set.image_mono interior_subset) h2
    exact ((emb.isOpenMap _ isOpen_interior).measure_pos μ ⟨_, Set.mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 hK1)⟩).ne' h3
  have fc : IsFiniteMeasureOnCompacts ν0 := ⟨fun L hL => by
    rw [withDensity_apply _ hL.measurableSet]
    refine setLIntegral_lt_top_of_isCompact ?_ hL dn_cont
    rw [me.comap_apply]
    exact (hL.image Units.continuous_val).measure_lt_top.ne⟩
  have e : ν = (ν K / ν0 K) • ν0 := measure_eq_div_smul ν ν0 f3 f2
  rw [e]
  infer_instance

end GeneralLinearForms.Proofs₂.ArchimedeanUnimodularity
