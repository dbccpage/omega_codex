import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.UnipotentTranslation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Topology Filter
noncomputable section
namespace ArtinGaloisProofs.LocalAveragingAdjoint

section gen
variable {G Z : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [T2Space Z]

theorem integ_prod (μ : Measure G) [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    (ν : Measure Z) [IsFiniteMeasure ν] (C : Set Z) (hC : IsCompact C) (hνC : ν Cᶜ = 0)
    (K : Set G) (hK : IsCompact K) (Φ : G × Z → ℂ) (hΦ : Continuous Φ)
    (h0 : ∀ g z, z ∈ C → g ∉ K → Φ (g, z) = 0) : Integrable Φ (μ.prod ν) := by
  obtain ⟨M, hM⟩ := (hK.prod hC).exists_bound_of_continuousOn hΦ.continuousOn
  have hi : Integrable ((K ×ˢ (Set.univ : Set Z)).indicator fun _ => max M 0) (μ.prod ν) := by
    refine (integrable_indicator_iff ((hK.isClosed.measurableSet).prod MeasurableSet.univ)).2 ?_
    refine integrableOn_const ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hK.measure_lt_top.ne (measure_ne_top _ _)
  refine hi.mono' hΦ.aestronglyMeasurable ?_
  have hae : ∀ᵐ p ∂(μ.prod ν), p.2 ∈ C := by
    rw [ae_iff]
    have : {a : G × Z | ¬ a.2 ∈ C} = (Set.univ : Set G) ×ˢ Cᶜ := by ext p; simp
    rw [this, Measure.prod_prod, hνC, mul_zero]
  filter_upwards [hae] with p hp
  by_cases hpK : p.1 ∈ K
  · rw [Set.indicator_of_mem (Set.mk_mem_prod hpK (Set.mem_univ _))]
    exact (hM p ⟨hpK, hp⟩).trans (le_max_left _ _)
  · have := h0 p.1 p.2 hp hpK
    rw [this, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _

def T (ν : Measure Z) (f : Z → G) (a : Z → ℂ) (W : G → ℂ) (g : G) : ℂ := ∫ z, a z * W (g * f z) ∂ν
def AdjointAveragingOperator (ν : Measure Z) (f : Z → G) (a : Z → ℂ) (h : G → ℂ) (g : G) : ℂ := ∫ z, a z * h (g * (f z)⁻¹) ∂ν

theorem adj (μ : Measure G) [SFinite μ] [IsFiniteMeasureOnCompacts μ] [μ.IsMulRightInvariant]
    (ν : Measure Z) [IsFiniteMeasure ν] (C : Set Z) (hC : IsCompact C) (hνC : ν Cᶜ = 0)
    (f : Z → G) (hf : Continuous f) (a : Z → ℂ) (ha : Continuous a)
    (h W : G → ℂ) (hh : Continuous h) (hs : HasCompactSupport h) (hW : Continuous W) :
    ∫ g, AdjointAveragingOperator ν f a h g * W g ∂μ = ∫ g, h g * T ν f a W g ∂μ := by
  unfold T AdjointAveragingOperator
  have i1 : Integrable (fun p : G × Z => h p.1 * (a p.2 * W (p.1 * f p.2))) (μ.prod ν) :=
    integ_prod μ ν C hC hνC _ hs _ (by fun_prop) fun g z _ hg => by
      rw [image_eq_zero_of_notMem_tsupport hg, zero_mul]
  have hK2 : IsCompact ((fun p : G × Z => p.1 * f p.2) '' (tsupport h ×ˢ C)) :=
    (hs.prod hC).image (by fun_prop)
  have i2 : Integrable (fun p : G × Z => a p.2 * h (p.1 * (f p.2)⁻¹) * W p.1) (μ.prod ν) :=
    integ_prod μ ν C hC hνC _ hK2 _ (by fun_prop) fun g z hz hg => by
      have : h (g * (f z)⁻¹) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm => hg ⟨(g * (f z)⁻¹, z), ⟨hm, hz⟩, ?_⟩
        simp
      rw [this, mul_zero, zero_mul]
  calc ∫ g, (∫ z, a z * h (g * (f z)⁻¹) ∂ν) * W g ∂μ
      = ∫ g, ∫ z, a z * h (g * (f z)⁻¹) * W g ∂ν ∂μ := by
        congr 1; ext g; rw [integral_mul_const]
    _ = ∫ z, ∫ g, a z * h (g * (f z)⁻¹) * W g ∂μ ∂ν := integral_integral_swap i2
    _ = ∫ z, ∫ g, h g * (a z * W (g * f z)) ∂μ ∂ν := by
        congr 1; ext z
        rw [← integral_mul_right_eq_self (μ := μ) _ (f z)]
        congr 1; ext g; simp only [mul_inv_cancel_right]; ring
    _ = ∫ g, ∫ z, h g * (a z * W (g * f z)) ∂ν ∂μ := (integral_integral_swap i1).symm
    _ = ∫ g, h g * ∫ z, a z * W (g * f z) ∂ν ∂μ := by
        congr 1; ext g; rw [integral_const_mul]

theorem T_cont (ν : Measure Z) [IsFiniteMeasure ν] (C : Set Z) (hC : IsCompact C) (hνC : ν Cᶜ = 0)
    (f : Z → G) (hf : Continuous f) (a : Z → ℂ) (ha : Continuous a) (W : G → ℂ) (hW : Continuous W) :
    Continuous (T ν f a W) := by
  have e : ν.restrict C = ν := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hνC)
  have := continuous_parametric_integral_of_continuous (μ := ν) (f := fun g z => a z * W (g * f z))
    (by fun_prop) hC
  unfold T; rwa [e] at this

theorem continuous_Ts (ν : Measure Z) [IsFiniteMeasure ν] (C : Set Z) (hC : IsCompact C) (hνC : ν Cᶜ = 0)
    (f : Z → G) (hf : Continuous f) (a : Z → ℂ) (ha : Continuous a) (h : G → ℂ) (hh : Continuous h) :
    Continuous (AdjointAveragingOperator ν f a h) := by
  have e : ν.restrict C = ν := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hνC)
  have := continuous_parametric_integral_of_continuous (μ := ν) (f := fun g z => a z * h (g * (f z)⁻¹))
    (by fun_prop) hC
  unfold AdjointAveragingOperator; rwa [e] at this

theorem hasCompactSupport_Ts (ν : Measure Z) (C : Set Z) (hC : IsCompact C) (hνC : ν Cᶜ = 0)
    (f : Z → G) (hf : Continuous f) (a : Z → ℂ) (h : G → ℂ) (hs : HasCompactSupport h) :
    HasCompactSupport (AdjointAveragingOperator ν f a h) := by
  have hK2 : IsCompact ((fun p : G × Z => p.1 * f p.2) '' (tsupport h ×ˢ C)) :=
    (hs.prod hC).image (by fun_prop)
  refine HasCompactSupport.intro hK2 fun g hg => ?_
  have e : ν.restrict C = ν := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hνC)
  unfold AdjointAveragingOperator; rw [← e]
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  have : h (g * (f z)⁻¹) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hm => hg ⟨(g * (f z)⁻¹, z), ⟨hm, hz⟩, ?_⟩
    simp
  rw [this, mul_zero]
end gen
end ArtinGaloisProofs.LocalAveragingAdjoint
