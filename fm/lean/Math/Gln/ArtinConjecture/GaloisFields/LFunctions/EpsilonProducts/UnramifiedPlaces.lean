import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonProducts.SplitInertValues
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedEpsilonContinuity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor ArtinGalois.AutomorphicHeckeAnalysis.EpsilonProductPieces ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.EpsUnr9b := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.EpsUnr9b EpsUnrC ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ForallTwistData
  intro hLLC hPrem hPE hGam hSplitFamilyTemperedMember hTG hTw k _ _ k' L K _ _ hS T gc hB g R
  refine ⟨R, fun n hn O => ⟨0, fun M₀ _ => ⟨0, fun κ _ Tw _ S M _ _ _ r hr => ?_⟩⟩⟩
  obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.mp hr
  have hrp : 0 < r := by omega
  have hrn : r ≤ 2 * n + 1 := by omega
  refine ⟨fun i v c t => ⟨fun h hv => ?_, fun h => ?_⟩, fun i v c hv => ?_⟩
  · obtain ⟨F, -, hF, -⟩ := split_val hPE hTG hTw T gc g n r Tw i M v h c hrp hrn hv
    exact ⟨F t, hF t⟩
  · obtain ⟨F, -, hF, -⟩ := inert_val hPE hTG hTw T g n r M v h c hrp hrn
    exact ⟨F t, hF t⟩
  · by_cases h : (places k).split v
    · have hv' : v ∉ (W0 T Tw n gc).S := hv.resolve_left (not_not.mpr h)
      obtain ⟨F, hFc, hF, hd⟩ := split_val hPE hTG hTw T gc g n r Tw i M v h c hrp hrn hv'
      have e : familyEpsilonPart T gc g n r Tw M i v c =
          fun t => if hy : ∃ y, EpsPartS T gc g n r Tw i M v h c t y then hy.choose else 1 := by
        funext t
        unfold familyEpsilonPart
        rw [dif_pos h]
      rw [e]
      exact cont_choose hFc hF hd
    · obtain ⟨F, hFc, hF, hd⟩ := inert_val hPE hTG hTw T g n r M v h c hrp hrn
      have e : familyEpsilonPart T gc g n r Tw M i v c =
          fun t => if hy : ∃ y, EpsPartI T g n r M v h c t y then hy.choose else 1 := by
        funext t
        unfold familyEpsilonPart
        rw [dif_neg h]
      rw [e]
      exact cont_choose hFc hF hd

end ArtinGaloisProofs.UnramifiedEpsilonContinuity

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.epsUnr9b_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.EpsUnr9b := ArtinGaloisProofs.UnramifiedEpsilonContinuity.main
