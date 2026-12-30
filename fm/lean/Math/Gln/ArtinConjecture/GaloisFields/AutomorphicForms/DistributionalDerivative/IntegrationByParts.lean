import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DistributionalDerivative.OneParameterSubgroups
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DistributionalDerivative.Assembly
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Topology MeasureTheory Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OneParameterDerivative
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}
theorem icc_of_ball {t : ℝ} (ht : t ∈ ball (0 : ℝ) 1) : t ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [mem_ball, Real.dist_eq, sub_zero] at ht
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  exact ⟨h1.le, h2.le⟩
theorem ibp (Z : Fix k r) (hR : Z.μ.IsMulRightInvariant) (Sg : Finset (RamanujanSelberg.Pl k)) (β f : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r)
    (hβ : IsAdelicTestFunction₂ Sg β) (hf : IsSmoothAutomorphicModerateGrowth f) :
    Z.R β (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f) = fun g => -Z.R (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) f g := by
  funext g
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have := Z.h
  have sf : IsSmoothAtInfinity₃ f := hf.1
  have sβ : IsSmoothAtInfinity₃ β := hβ.1
  have cf : Continuous f := (sf []).1
  have cβ : Continuous β := (sβ []).1
  have clf : Continuous (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f) := (sf [a]).1
  have clb : Continuous (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) := (sβ [a]).1
  have kβ : HasCompactSupport β := hβ.2.2.1
  have hT : IsCompact (tsupport β) := kβ
  have hI : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  have cm : Continuous (fun p : RamanujanSelberg.G k r × ℝ => p.1 * ee a p.2) :=
    continuous_fst.mul ((continuous_oneParameterSubgroup₂ a).comp continuous_snd)
  have hKb : IsCompact ((fun p : RamanujanSelberg.G k r × ℝ => p.1 * ee a p.2) '' (tsupport β ×ˢ Set.Icc (-1) 1)) :=
    (hT.prod hI).image cm
  have eqIJ : ∀ t : ℝ, ∫ h, β h * f (g * h * ee a t) ∂Z.μ = ∫ h, β (h * ee a (-t)) * f (g * h) ∂Z.μ := by
    intro t
    rw [← integral_mul_right_eq_self (fun h => β (h * ee a (-t)) * f (g * h)) (ee a t)]
    congr 1; funext h
    simp only [mul_assoc, oneParameterSubgroup_mul_neg, mul_one]
  obtain ⟨C1, hC1⟩ := ((hT.prod hI).image
    (show Continuous (fun p : RamanujanSelberg.G k r × ℝ => g * (p.1 * ee a p.2)) from continuous_const.mul cm)).exists_bound_of_continuousOn
    (f := RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f) clf.continuousOn
  have D1 : HasDerivAt (fun t : ℝ => ∫ h, β h * f (g * h * ee a t) ∂Z.μ)
      (∫ h, β h * RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f (g * h * ee a 0) ∂Z.μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Z.μ) (F := fun t h => β h * f (g * h * ee a t))
      (F' := fun t h => β h * RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X f (g * h * ee a t)) (bound := fun h => ‖β h‖ * max C1 0)
      (ball_mem_nhds (0 : ℝ) zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun t =>
        (cβ.mul (cf.comp ((continuous_const.mul continuous_id).mul continuous_const))).aestronglyMeasurable
    · exact (cβ.mul (cf.comp ((continuous_const.mul continuous_id).mul continuous_const))).integrable_of_hasCompactSupport
        (kβ.mul_right)
    · exact (cβ.mul (clf.comp ((continuous_const.mul continuous_id).mul continuous_const))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun h t ht => ?_
      rw [norm_mul]
      by_cases hh : h ∈ tsupport β
      · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (hC1 _ ⟨(h, t), ⟨hh, icc_of_ball ht⟩, ?_⟩).trans (le_max_left _ _)
        simp only [mul_assoc]
      · rw [image_eq_zero_of_notMem_tsupport hh]; simp
    · exact (cβ.norm.mul continuous_const).integrable_of_hasCompactSupport (kβ.norm.mul_right)
    · exact Filter.Eventually.of_forall fun h t ht => (hasDerivAt_mul_oneParameterSubgroup sf a (g * h) t).const_mul (β h)
  obtain ⟨C2, hC2⟩ := hT.exists_bound_of_continuousOn (f := RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β) clb.continuousOn
  obtain ⟨C3, hC3⟩ := hKb.exists_bound_of_continuousOn (f := fun y => f (g * y))
    (cf.comp (continuous_const.mul continuous_id)).continuousOn
  have D2 : HasDerivAt (fun t : ℝ => ∫ h, β (h * ee a (-t)) * f (g * h) ∂Z.μ)
      (∫ h, -(RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β (h * ee a (-0)) * f (g * h)) ∂Z.μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Z.μ) (F := fun t h => β (h * ee a (-t)) * f (g * h))
      (F' := fun t h => -(RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β (h * ee a (-t)) * f (g * h)))
      (bound := ((fun p : RamanujanSelberg.G k r × ℝ => p.1 * ee a p.2) '' (tsupport β ×ˢ Set.Icc (-1) 1)).indicator
        fun _ => max C2 0 * max C3 0) (ball_mem_nhds (0 : ℝ) zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun t =>
        ((cβ.comp (continuous_id.mul continuous_const)).mul (cf.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · simp only [neg_zero, oneParameterSubgroup_zero₄, mul_one]
      exact (cβ.mul (cf.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport (kβ.mul_right)
    · exact ((clb.comp (continuous_id.mul continuous_const)).mul
        (cf.comp (continuous_const.mul continuous_id))).neg.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun h t ht => ?_
      by_cases hh : h * ee a (-t) ∈ tsupport β
      · have hm : h ∈ (fun p : RamanujanSelberg.G k r × ℝ => p.1 * ee a p.2) '' (tsupport β ×ˢ Set.Icc (-1) 1) :=
          ⟨(h * ee a (-t), t), ⟨hh, icc_of_ball ht⟩, by simp only [mul_assoc, ee_neg_mul_ee, mul_one]⟩
        rw [Set.indicator_of_mem hm, norm_neg, norm_mul]
        exact mul_le_mul ((hC2 _ hh).trans (le_max_left _ _)) ((hC3 _ hm).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _)
      · rw [lie_supp β a _ hh, zero_mul, neg_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => mul_nonneg (le_max_right _ _) (le_max_right _ _)) _
    · exact (ContinuousOn.integrableOn_compact hKb continuousOn_const).integrable_indicator hKb.isClosed.measurableSet
    · refine Filter.Eventually.of_forall fun h t ht => ?_
      have h1 := ((hasDerivAt_mul_oneParameterSubgroup sβ a h (-t)).scomp t (hasDerivAt_neg t)).mul_const (f (g * h))
      have e2 : -(RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β (h * ee a (-t)) * f (g * h)) =
          ((-1 : ℝ) • RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β (h * ee a (-t))) * f (g * h) := by
        rw [show ((-1 : ℝ) • RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β (h * ee a (-t))) = -RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X β (h * ee a (-t)) from by simp]
        ring
      rw [e2]; exact h1
  have e0 : (fun t : ℝ => ∫ h, β h * f (g * h * ee a t) ∂Z.μ) =
      fun t : ℝ => ∫ h, β (h * ee a (-t)) * f (g * h) ∂Z.μ := funext eqIJ
  rw [e0] at D1
  have := D1.unique D2
  simp only [neg_zero, oneParameterSubgroup_zero₄, mul_one, integral_neg] at this
  exact this
theorem convolutionIntegrationByParts_holds : ArtinGalois.AutomorphicHeckeAnalysis.ConvolutionIntegrationByParts := by
  intro hU k _ _ r Z hr Sg β f a hβ hf
  exact ibp Z (hU k r Z).1 Sg β f a hβ hf
end ArtinGaloisProofs.OneParameterDerivative
