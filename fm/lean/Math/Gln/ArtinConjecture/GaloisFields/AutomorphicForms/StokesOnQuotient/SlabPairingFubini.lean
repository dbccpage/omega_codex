import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.WeightedPairing
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex Filter
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem rad_core {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (T : X.Z → ℂ)
    (hs : ∀ r : ℝ, 0 < r → ∀ z : X.Z, z.1 ∈ X.cone →
      T (sc X r z) = (((r ^ (1 + X.q' + X.q))⁻¹ : ℝ) : ℂ) * T z)
    (hi : ∀ D', X.IsStrictFundamentalDomain D' → IntegrableOn T (X.slab D') X.μ)
    (he : ∀ D', X.IsStrictFundamentalDomain D' → ∫ z in X.slab D', T z ∂X.μ = ∫ z in X.slab D, T z ∂X.μ) :
    ∫ z in X.slab D, T z ∂X.μ = ∫ z in D, (rho (Real.log (X.m z)) : ℂ) * T z ∂X.μ := by
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  have hsf : SFinite X.μ := by unfold Setup.μ; infer_instance
  have hw := logWindowSet_eq X hD T hs hi he
  set P := ∫ z in X.slab D, T z ∂X.μ
  set D' := logWindowSet X D (-2) ∪ logWindowSet X D (-1) ∪ logWindowSet X D 0 ∪ logWindowSet X D 1 ∪ logWindowSet X D 2 with hD'def
  have hD'm : MeasurableSet D' :=
    (((((logWindowSet_meas X hD.1 _).union (logWindowSet_meas X hD.1 _)).union (logWindowSet_meas X hD.1 _)).union
      (logWindowSet_meas X hD.1 _)).union (logWindowSet_meas X hD.1 _))
  have hD'i : IntegrableOn T D' X.μ :=
    (((((hw _).1.union (hw _).1).union (hw _).1).union (hw _).1).union (hw _).1)
  have hD'D : D' ⊆ D := by
    intro z hz
    rcases hz with ((((h | h) | h) | h) | h) <;> exact h.1
  have hout : ∀ z ∈ D \ D', (rho (Real.log (X.m z)) : ℂ) * T z = 0 := by
    rintro z ⟨hzD, hz⟩
    rw [rho_zero, ofReal_zero, zero_mul]
    rintro ⟨h1, h2⟩
    exact hz (mem_pieces X hzD h1 h2)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.1 hD'D hout]
  symm
  set l : X.Z → ℝ := fun z => Real.log (X.m z) with hl
  have hlm : Measurable l := Real.measurable_log.comp (m_meas X)
  set S : Set (X.Z × ℝ) := {p | l p.1 - 1 ≤ p.2 ∧ p.2 ≤ l p.1} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_le ((hlm.comp measurable_fst).sub_const 1) measurable_snd).inter
      (measurableSet_le measurable_snd (hlm.comp measurable_fst))
  set G : X.Z × ℝ → ℂ := fun p => S.indicator (fun p => (normedSmoothBump p.2 : ℂ)) p * T p.1 with hG
  have hG1 : ∀ z t, G (z, t) = (Set.Icc (l z - 1) (l z)).indicator (fun t => (normedSmoothBump t : ℂ)) t * T z := by
    intro z t
    simp only [hG, Set.indicator_apply, hS, Set.mem_ofPred_eq, Set.mem_Icc]
  have hbI : Integrable (fun t => (normedSmoothBump t : ℂ)) := integrable_bmp.ofReal
  have hrho : ∀ z, ∫ t, G (z, t) = (rho (l z) : ℂ) * T z := by
    intro z
    simp only [hG1]
    rw [integral_mul_const, integral_indicator measurableSet_Icc, integral_complex_ofReal, rho]
  have hnorm : ∀ z, ∫ t, ‖G (z, t)‖ = rho (l z) * ‖T z‖ := by
    intro z
    simp only [hG1, norm_mul, norm_indicator_eq_indicator_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_bmp _)]
    rw [integral_mul_const, integral_indicator measurableSet_Icc, rho]
  have hGm : AEStronglyMeasurable G ((X.μ.restrict D').prod volume) := by
    refine AEStronglyMeasurable.mul ?_ hD'i.aestronglyMeasurable.comp_fst
    exact ((Complex.measurable_ofReal.comp (continuous_bmp.measurable.comp measurable_snd)).indicator hSm).aestronglyMeasurable
  have hGi : Integrable G ((X.μ.restrict D').prod volume) := by
    rw [integrable_prod_iff hGm]
    refine ⟨Eventually.of_forall fun z => ?_, ?_⟩
    · simp only [hG1]
      exact (hbI.indicator measurableSet_Icc).mul_const _
    · simp only [hnorm]
      refine hD'i.norm.mono' (((rho_smooth.continuous.measurable.comp hlm).aestronglyMeasurable).mul
        hD'i.norm.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rho_nonneg _) (norm_nonneg _))]
      exact mul_le_of_le_one_left (norm_nonneg _) (rho_le_one _)
  have hslice : ∀ t, ∫ z in D', G (z, t) ∂X.μ = (normedSmoothBump t : ℂ) * P := by
    intro t
    by_cases hb : normedSmoothBump t = 0
    · have : ∀ z, G (z, t) = 0 := fun z => by
        rw [hG1]; simp [Set.indicator_apply, hb]
      simp [this, hb]
    have ht : |t| < 2 := by
      by_contra h; exact hb (bmp_eq_zero_of_two_le_abs (not_lt.1 h))
    have hsub : logWindowSet X D t ⊆ D' := by
      intro z hz
      have := abs_lt.1 ht
      exact mem_pieces X hz.1 (by linarith [hz.2.1]) (by linarith [hz.2.2])
    have hcongr : ∀ z ∈ D', G (z, t) = (normedSmoothBump t : ℂ) * (logWindowSet X D t).indicator T z := by
      intro z hz
      rw [hG1]
      by_cases hc : t ≤ l z ∧ l z ≤ t + 1
      · have hzw : z ∈ logWindowSet X D t := ⟨hD'D hz, hc⟩
        rw [Set.indicator_of_mem hzw, Set.indicator_of_mem (show t ∈ Set.Icc (l z - 1) (l z) from
          ⟨by linarith [hc.2], hc.1⟩)]
      · have hzw : z ∉ logWindowSet X D t := fun h => hc h.2
        have htI : t ∉ Set.Icc (l z - 1) (l z) := fun h => hc ⟨h.2, by linarith [h.1]⟩
        rw [Set.indicator_of_notMem hzw, Set.indicator_of_notMem htI, zero_mul, mul_zero]
    rw [setIntegral_congr_fun hD'm hcongr, integral_const_mul, setIntegral_indicator (logWindowSet_meas X hD.1 t),
      Set.inter_eq_right.2 hsub, (hw t).2]
  calc ∫ z in D', (rho (Real.log (X.m z)) : ℂ) * T z ∂X.μ = ∫ z in D', (∫ t : ℝ, G (z, t)) ∂X.μ := by
        simp only [hrho]; rfl
    _ = ∫ t : ℝ, (∫ z in D', G (z, t) ∂X.μ) := integral_integral_swap hGi
    _ = ∫ t : ℝ, (normedSmoothBump t : ℂ) * P := by simp only [hslice]
    _ = P := by rw [integral_mul_const, integral_complex_ofReal, integral_bmp_eq_one, ofReal_one, one_mul]

end
end ArtinGaloisProofs.SlabStokes
