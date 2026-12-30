import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalComparison.InertGroup
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocallyConstantSlicePairing
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertLocalGlobalComparison
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound

theorem core {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v)
    (r' : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (Φ : Matrix (Fin N) (Fin N) (g.Qi v h).x.K → ℂ) (M : ℝ) (j : ℤ),
      IsLocallyConstant (fun a : (g.Qi v h).x.G (r' + 1) =>
          if ‖a.val.det‖ = ((g.Qi v h).x.q : ℝ) ^ (-j) then (g.Qi v h).InertSliceIntegral N (r' + 1) Φ a else 0) →
      HasCompactSupport (fun a : (g.Qi v h).x.G (r' + 1) =>
          if ‖a.val.det‖ = ((g.Qi v h).x.q : ℝ) ^ (-j) then (g.Qi v h).InertSliceIntegral N (r' + 1) Φ a else 0) →
      ∀ (W : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ), IsLocallyConstant W →
        ∫ y, localOrbitalSliceInert g v h Φ M j y * W y ∂(Measure.map (E g v h (r' + 1)) Measure.haar) =
          (c : ℂ) * (g.Qi v h).slice N (r' + 1) Φ (-j) (fun a => W (inertPlacePoint g v h a)) M := by
  obtain ⟨c, hc0, hc⟩ := ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.intG_holds (g.Qi v h).x (g.Qi v h).Dx (r' + 1)
    (Measure.haar : Measure ((g.Qi v h).x.G (r' + 1))) inferInstance
  refine ⟨c, hc0, fun N Φ M j hlc hcs W hW => ?_⟩
  have hme : MeasurableEmbedding (E g v h (r' + 1)) := (E g v h (r' + 1)).toHomeomorph.measurableEmbedding
  rw [hme.integral_map]
  set F : (g.Qi v h).x.G (r' + 1) → ℂ := fun a =>
    if ‖a.val.det‖ = ((g.Qi v h).x.q : ℝ) ^ (-j) then
      (g.Qi v h).InertSliceIntegral N (r' + 1) Φ a * W (inertPlacePoint g v h a) * (g.Qi v h).absDetPow a (M : ℂ) else 0 with hF
  have h1 : (fun a => localOrbitalSliceInert g v h Φ M j (E g v h (r' + 1) a) * W (E g v h (r' + 1) a)) = F := by
    funext a
    rw [hF]
    simp only [localOrbitalSliceInert, E_at, q_eq g v h, E_apply, ArtinGalois.EllipticWhittakerLocal.QL.absDetPow]
    split_ifs <;> ring
  have h2 : F = (fun a => if ‖a.val.det‖ = ((g.Qi v h).x.q : ℝ) ^ (-j) then (g.Qi v h).InertSliceIntegral N (r' + 1) Φ a else 0) *
      (fun a => W (inertPlacePoint g v h a) * (g.Qi v h).absDetPow a (M : ℂ)) := by
    funext a
    rw [hF]
    simp only [Pi.mul_apply]
    split_ifs <;> ring
  have hWc : IsLocallyConstant (fun a => W (inertPlacePoint g v h a)) :=
    hW.comp_continuous (E g v h (r' + 1)).continuous
  have hA : IsLocallyConstant (fun a : (g.Qi v h).x.G (r' + 1) => (g.Qi v h).absDetPow a (M : ℂ)) :=
    ArtinGaloisProofs.DeepPlaceOrthogonality.det_lc (fun t : ℝ => ((t : ℂ)) ^ (M : ℂ))
  have hFl : IsLocallyConstant F := by
    rw [h2]
    exact hlc.mul (hWc.mul hA)
  have hFc : HasCompactSupport F := by
    rw [h2]
    exact hcs.mul_right
  rw [h1, hc F hFl hFc]
  rfl

end ArtinGaloisProofs.InertLocalGlobalComparison

open ArtinGaloisProofs.InertLocalGlobalComparison in
theorem ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.linkI2_holds : ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkI2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries.LinkI2
  intro k _ _ g v h r'
  obtain ⟨c, hc0, hc⟩ := core g v h r'
  refine ⟨MeasureTheory.Measure.map (E g v h (r' + 1)) MeasureTheory.Measure.haar, (c : ℂ), ?_,
    haar_r g v h (r' + 1) _, ?_, ?_⟩
  · exact ContinuousMulEquiv.isHaarMeasure_map _ _
  · exact_mod_cast hc0.ne'
  · intro N Φ M hs j W hW
    exact hc N Φ M j (hs (-j)).1 (hs (-j)).2 W hW
