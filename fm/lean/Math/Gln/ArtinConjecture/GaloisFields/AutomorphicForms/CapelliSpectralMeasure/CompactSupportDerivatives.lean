import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.ReductionToInversion
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma integration_by_parts_single_of_smooth_compact (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (α F : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r) (hα : IsSmoothAtInfinity₃ α ∧ HasCompactSupport α) (hF : HasContinuousRightDerivatives 1 F)
    (hRI : Z.μ.IsMulRightInvariant) : Z.R α (der [a] F) = Z.R (fun h => -(der [a] α h)) F := by
  funext g
  haveI := Z.h
  haveI := hRI
  haveI : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have hαc : Continuous α := continuous_of_Smo hα.1
  have hK : IsCompact (tsupport α) := hα.2
  have hdα : Continuous (der [a] α) := (hα.1 [a]).1
  have hαd : ∀ y, DifferentiableAt ℝ (fun s : ℝ => α (y * ArchimedeanOneParameterSubgroup a s)) 0 := fun y => (hα.1 []).2 a y
  have hFc : Continuous F := (hF [] (by simp)).1
  have hdF : Continuous (der [a] F) := (hF [a] (by simp)).1
  have hFd : ∀ y, DifferentiableAt ℝ (fun s : ℝ => F (y * ArchimedeanOneParameterSubgroup a s)) 0 := fun y => (hF [] (by simp)).2 (by simp) a y
  have hE := continuous_Eo a
  have hΦ : (fun t : ℝ => ∫ h, α h * F (g * h * ArchimedeanOneParameterSubgroup a t) ∂Z.μ) = fun t => ∫ h, α (h * ArchimedeanOneParameterSubgroup a (-t)) * F (g * h) ∂Z.μ := by
    funext t
    rw [← integral_mul_right_eq_self (fun h => α (h * ArchimedeanOneParameterSubgroup a (-t)) * F (g * h)) (ArchimedeanOneParameterSubgroup a t)]
    congr 1; funext h
    simp only [mul_assoc, Eo_mul_Eo_neg, mul_one]
  have dA : HasDerivAt (fun t : ℝ => ∫ h, α h * F (g * h * ArchimedeanOneParameterSubgroup a t) ∂Z.μ) (∫ h, α h * der [a] F (g * h) ∂Z.μ) 0 := by
    obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall (0 : ℝ) 1)).exists_bound_of_continuousOn
      (f := fun p : RamanujanSelberg.G k r × ℝ => α p.1 * der [a] F (g * p.1 * ArchimedeanOneParameterSubgroup a p.2))
      ((hαc.comp continuous_fst).mul (hdF.comp ((continuous_const.mul continuous_fst).mul
        (hE.comp continuous_snd)))).continuousOn
    haveI : IsFiniteMeasure (Z.μ.restrict (tsupport α)) := ⟨by simpa using hK.measure_lt_top⟩
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Z.μ) (x₀ := (0 : ℝ)) (s := ball (0 : ℝ) 1) (ball_mem_nhds 0 zero_lt_one)
      (F := fun t h => α h * F (g * h * ArchimedeanOneParameterSubgroup a t)) (F' := fun t h => α h * der [a] F (g * h * ArchimedeanOneParameterSubgroup a t))
      (bound := Set.indicator (tsupport α) (fun _ => C))
      (Eventually.of_forall fun t =>
        (hαc.mul (hFc.comp ((continuous_const.mul continuous_id).mul continuous_const))).aestronglyMeasurable)
      ((hαc.mul (hFc.comp ((continuous_const.mul continuous_id).mul continuous_const))).integrable_of_hasCompactSupport
        hα.2.mul_right)
      ((hαc.mul (hdF.comp ((continuous_const.mul continuous_id).mul continuous_const))).aestronglyMeasurable)
      (ae_of_all _ fun h t ht => by
        by_cases hh : h ∈ tsupport α
        · rw [Set.indicator_of_mem hh]; exact hC (h, t) ⟨hh, ball_subset_closedBall ht⟩
        · rw [Set.indicator_of_notMem hh, image_eq_zero_of_notMem_tsupport hh, zero_mul, norm_zero])
      ((integrable_indicator_iff (isClosed_tsupport α).measurableSet).2 (integrable_const C))
      (ae_of_all _ fun h t _ => (hasDerivAt_archimedeanOneParameterSubgroup a F hFd (g * h) t).const_mul (α h))
    simpa [Eo_zero_eq_one] using key.2
  have dB : HasDerivAt (fun t : ℝ => ∫ h, α (h * ArchimedeanOneParameterSubgroup a (-t)) * F (g * h) ∂Z.μ)
      (∫ h, -(der [a] α h) * F (g * h) ∂Z.μ) 0 := by
    set K' := (fun p : RamanujanSelberg.G k r × ℝ => p.1 * ArchimedeanOneParameterSubgroup a p.2) '' (tsupport α ×ˢ closedBall (0 : ℝ) 1) with hK'def
    have hK' : IsCompact K' :=
      (hK.prod (isCompact_closedBall (0 : ℝ) 1)).image (continuous_fst.mul (hE.comp continuous_snd))
    obtain ⟨C, hC⟩ := (hK'.prod (isCompact_closedBall (0 : ℝ) 1)).exists_bound_of_continuousOn
      (f := fun p : RamanujanSelberg.G k r × ℝ => -(der [a] α (p.1 * ArchimedeanOneParameterSubgroup a (-p.2))) * F (g * p.1))
      (((hdα.comp (continuous_fst.mul (hE.comp continuous_snd.neg))).neg).mul
        (hFc.comp (continuous_const.mul continuous_fst))).continuousOn
    haveI : IsFiniteMeasure (Z.μ.restrict K') := ⟨by simpa using hK'.measure_lt_top⟩
    have hcont : ∀ t : ℝ, Continuous fun h => α (h * ArchimedeanOneParameterSubgroup a (-t)) * F (g * h) := fun t =>
      (hαc.comp (continuous_id.mul continuous_const)).mul (hFc.comp (continuous_const.mul continuous_id))
    have h0 : (fun h => α (h * ArchimedeanOneParameterSubgroup a (-0)) * F (g * h)) = fun h => α h * F (g * h) := by
      funext h; simp [Eo_zero_eq_one]
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Z.μ) (x₀ := (0 : ℝ)) (s := ball (0 : ℝ) 1) (ball_mem_nhds 0 zero_lt_one)
      (F := fun t h => α (h * ArchimedeanOneParameterSubgroup a (-t)) * F (g * h)) (F' := fun t h => -(der [a] α (h * ArchimedeanOneParameterSubgroup a (-t))) * F (g * h))
      (bound := Set.indicator K' (fun _ => max C 0))
      (Eventually.of_forall fun t => (hcont t).aestronglyMeasurable)
      (by
        show Integrable (fun h => α (h * ArchimedeanOneParameterSubgroup a (-0)) * F (g * h)) Z.μ
        rw [h0]
        exact (hαc.mul (hFc.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
          hα.2.mul_right)
      ((((hdα.comp (continuous_id.mul continuous_const)).neg).mul
        (hFc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (ae_of_all _ fun h t ht => by
        by_cases hh : h * ArchimedeanOneParameterSubgroup a (-t) ∈ tsupport α
        · have hmem : h ∈ K' := ⟨(h * ArchimedeanOneParameterSubgroup a (-t), t), ⟨hh, ball_subset_closedBall ht⟩, by
            show h * ArchimedeanOneParameterSubgroup a (-t) * ArchimedeanOneParameterSubgroup a t = h
            rw [mul_assoc, ← Eo_add_eq_mul, neg_add_cancel, Eo_zero_eq_one, mul_one]⟩
          rw [Set.indicator_of_mem hmem]
          exact (hC (h, t) ⟨hmem, ball_subset_closedBall ht⟩).trans (le_max_left _ _)
        · rw [der1_zero a α _ hh, neg_zero, zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _)
      ((integrable_indicator_iff hK'.isClosed.measurableSet).2 (integrable_const (max C 0)))
      (ae_of_all _ fun h t _ => by
        have h3 := ((hasDerivAt_archimedeanOneParameterSubgroup a α hαd h (-t)).scomp t (hasDerivAt_neg t)).mul_const (F (g * h))
        convert h3 using 1
        all_goals first | rfl | (simp only [neg_one_smul, neg_mul]; done) | (funext x; rfl) | (simp only [Function.comp_def]))
    simpa [Eo_zero_eq_one] using key.2
  have dB' : HasDerivAt (fun t : ℝ => ∫ h, α h * F (g * h * ArchimedeanOneParameterSubgroup a t) ∂Z.μ)
      (∫ h, -(der [a] α h) * F (g * h) ∂Z.μ) 0 := by rw [hΦ]; exact dB
  exact dA.unique dB'


lemma sc_ev (α : RamanujanSelberg.G k r → ℂ) (hα : IsSmoothAtInfinity₃ α ∧ HasCompactSupport α) (s : List (ℂ × List (LieAlgebraBasisIndex k r))) :
    IsSmoothAtInfinity₃ (ev s α) ∧ HasCompactSupport (ev s α) := by
  have hs : ∀ q ∈ s, q.2.length ≤ (s.map fun q => q.2.length).sum := fun q hq =>
    List.le_sum_of_mem (List.mem_map_of_mem hq)
  refine ⟨fun l => ?_, HasCompactSupport.intro' (K := tsupport α) hα.2 (isClosed_tsupport α) fun x hx => ?_⟩
  · rw [der_ev l.length _ α s hs (Cr_of_Smo hα.1) l le_rfl]
    exact ⟨ev_cont _ α (fun q _ => (hα.1 _).1), fun a g => (ev_lie a _ α g (fun q _ => (hα.1 q.2).2 a g)).1⟩
  · have hz : ∀ q ∈ s, q.1 * der q.2 α x = 0 := fun q _ => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_der α q.2 h)), mul_zero]
    show (s.map fun q => q.1 * der q.2 α x).sum = 0
    rw [List.map_congr_left hz]; simp

end ArtinGaloisProofs.CapelliSmoothing
