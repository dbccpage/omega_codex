import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.DixmierMalliavin.SmoothCoefficients

open Filter MeasureTheory Topology
open scoped Classical ComplexConjugate ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.TwistedTrace.BumpAutocorrelation
open GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]

theorem cpt_pre {K : Set A} (hK : IsCompact K) (hU : K ⊆ {y | IsUnit y}) : IsCompact (Units.val ⁻¹' K : Set Aˣ) :=
  (Units.isOpenEmbedding_val.isInducing.isCompact_preimage_iff fun _ hy => hU hy).2 hK

theorem cs_of {K : Set A} (hK : IsCompact K) (hU : K ⊆ {y | IsUnit y}) {F : A → ℂ} (h : tsupport F ⊆ K) : HasCompactSupport fun g : Aˣ => F g.val :=
  HasCompactSupport.intro (cpt_pre hK hU) fun _ hx => by_contra fun h0 => hx (h (subset_tsupport _ h0))

theorem exists_extension_by_zero_of_testFunction {f : Aˣ → ℂ} {F : A → ℂ} (hc : HasCompactSupport f) (hF : ContDiff ℝ ∞ F) (e : ∀ g, f g = F g.val) :
    ∃ K F', IsCompact K ∧ K ⊆ {y | IsUnit y} ∧ Good K F' ∧ ∀ g, f g = F' g.val := by
  have hK : IsCompact (Units.val '' tsupport f) := hc.isCompact.image Units.continuous_val
  have hs : tsupport ({y | IsUnit y}.indicator F) ⊆ Units.val '' tsupport f := by
    refine closure_minimal (fun y hy => ?_) hK.isClosed
    rw [Set.support_indicator] at hy
    obtain ⟨⟨g, rfl⟩, h2⟩ := hy
    exact ⟨g, subset_tsupport _ (by rw [Function.mem_support, e]; exact h2), rfl⟩
  have hU : Units.val '' tsupport f ⊆ {y | IsUnit y} := by rintro _ ⟨g, -, rfl⟩; exact g.isUnit
  refine ⟨_, {y | IsUnit y}.indicator F, hK, hU, ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hs⟩, fun g => ?_⟩
  · by_cases hx : IsUnit x
    · refine hF.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Units.isOpen.mem_nhds hx] with y hy
      exact Set.indicator_of_mem (s := {y | IsUnit y}) hy F
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hU (hs h)))
  · rw [Set.indicator_of_mem (by exact g.isUnit), e]

theorem contDiff_algebraNorm₂ : ContDiff ℝ ∞ fun y : A => Algebra.norm ℝ y := by
  have b := Module.finBasis ℝ A
  simp only [Algebra.norm_eq_matrix_det b]
  refine contDiff_det_matrixFun _ fun i j => ?_
  simp only [Algebra.leftMulMatrix_eq_repr_mul]
  exact (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.comp (contDiff_id.mul contDiff_const)

theorem norm_ne {y : A} (hy : IsUnit y) : Algebra.norm ℝ y ≠ 0 := (hy.map _).ne_zero

theorem haar [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] (lam : Measure A) [lam.IsAddHaarMeasure] (ν : Measure Aˣ) [ν.IsHaarMeasure] :
    ∃ δ : A → ℂ, ContDiffOn ℝ ∞ δ {y | IsUnit y} ∧ ∀ Φ : A → ℂ, (∀ y, Φ y ≠ 0 → IsUnit y) →
      ∫ y, Φ y ∂lam = ∫ g, δ g.val * Φ g.val ∂ν := by
  have hE := Units.isOpenEmbedding_val (R := A)
  have hM := hE.measurableEmbedding
  have := FiniteDimensional.proper_real A
  have := hE.locallyCompactSpace
  have := hE.isEmbedding.secondCountableTopology
  let d : Aˣ → ℝ≥0 := fun g => ‖Algebra.norm ℝ (g⁻¹).val‖₊
  have hd : Continuous d := (contDiff_algebraNorm₂.continuous.comp Units.continuous_coe_inv).nnnorm
  have dm : ∀ x y, d (x * y) = d x * d y := fun x y => by simp only [d, mul_inv_rev, Units.val_mul, map_mul, nnnorm_mul, mul_comm]
  have d1 : d 1 = 1 := by simp [d]
  set μ : Measure Aˣ := lam.comap Units.val with hμ
  have h1 : ∀ g : Aˣ, μ.map (g * ·) = (d g : ℝ≥0∞) • μ := fun g => by
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.smul_apply, hM.comap_apply, hM.comap_apply]
    have : Units.val '' ((g * ·) ⁻¹' s) = (LinearMap.mul ℝ A g.val) ⁻¹' (Units.val '' s) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, rfl⟩
      · rintro ⟨x, hx, e⟩
        refine ⟨g⁻¹ * x, by simpa using hx, ?_⟩
        rw [Units.val_mul, e]; simp
    rw [this, Measure.addHaar_preimage_linearMap lam (f := LinearMap.mul ℝ A g.val) (norm_ne g.isUnit), smul_eq_mul]
    congr 1
    have e : Algebra.norm ℝ (g⁻¹).val = (Algebra.norm ℝ g.val)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul]; simp)
    simp only [d]
    rw [e, ← ENNReal.ofReal_coe_nnreal]; rfl
  have : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => by rw [hM.comap_apply]; exact (hK.image hE.continuous).measure_lt_top⟩
  set ρ := μ.withDensity fun g => d g with hρ
  have : IsLocallyFiniteMeasure ρ := by rw [hρ]; exact IsLocallyFiniteMeasure.withDensity_coe hd
  have hdm : Measurable fun g => (d g : ℝ≥0∞) := hd.measurable.coe_nnreal_ennreal
  have : ρ.IsMulLeftInvariant := ⟨fun g => by
    ext s hs
    have hg : Measurable (g * · : Aˣ → Aˣ) := by fun_prop
    rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs]
    have e := setLIntegral_map (μ := μ) hs (f := fun y => (d g⁻¹ : ℝ≥0∞) * d y) (hdm.const_mul _) hg
    have e1 : (d g : ℝ≥0∞) * d g⁻¹ = 1 := by rw [← ENNReal.coe_mul, ← dm]; simp [d1]
    rw [h1, Measure.restrict_smul, lintegral_smul_measure, lintegral_const_mul _ hdm, smul_eq_mul, ← mul_assoc, e1, one_mul] at e
    rw [e]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.coe_mul, ← dm]; simp⟩
  have h2 := Measure.isMulLeftInvariant_eq_smul ρ ν
  generalize Measure.haarScalarFactor ρ ν = c at h2
  refine ⟨fun y => ((c * |Algebra.norm ℝ y| : ℝ) : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_const.mul fun y hy => (contDiff_algebraNorm₂.contDiffAt.abs (norm_ne hy)).contDiffWithinAt), fun Φ hs => ?_⟩
  have h3 : ∫ y, Φ y ∂lam = ∫ g, Φ g.val ∂μ := by
    rw [← hM.integral_map, hM.map_comap, setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun y hy => by_contra fun h0 => hy (hs y h0)
  have h4 := integral_withDensity_eq_integral_smul (μ := μ) hd.measurable fun g => (d g⁻¹ : ℝ) • Φ g.val
  rw [← hρ, h2, integral_smul_nnreal_measure, NNReal.smul_def, ← integral_smul] at h4
  rw [h3]
  refine (integral_congr_ae (.of_forall fun g => ?_)).trans (h4.symm.trans (integral_congr_ae (.of_forall fun g => ?_)))
  · simp only [NNReal.smul_def, smul_smul, ← NNReal.coe_mul, ← dm]; simp [d1]
  · simp [NNReal.smul_def, d, mul_assoc]

end GeneralLinearForms.TwistedTrace.BumpAutocorrelation
