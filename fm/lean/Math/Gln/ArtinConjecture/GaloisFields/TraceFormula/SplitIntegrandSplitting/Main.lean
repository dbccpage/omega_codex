import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitIntegrandSplitting.Factorization
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace
open ArtinGaloisProofs.SplitIntegrandFactorisation

theorem ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.hIntSplitS_holds : ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.HIntSplitS := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.HIntSplitS
  intro k _ _ k' L K _ _ hS T gc g n O κ Tw S r hr v h D D' hD hD' hDD
  have hr2 : 2 * r ≤ 2 * n + 1 := by omega
  have hr' : r ≤ 2 * n + 1 := by omega
  refine ⟨eR g (g.Qs v h).w, fun a b => G0 S D v h (g.act (GlobalChoices.un ((blockSwapMatrix (2 * n + 1) r).map (algebraMap k (RamanujanSelberg.Ad k))))
      (aH (2 * n + 1) r a * uH g (2 * n + 1) r b)) (sd (uH g (2 * n + 1) r b).val),
    continuous_completionConjEquiv g _, continuous_completionConjEquiv_symm g _, norm_eR_eq_norm g _, completionConjEquiv_algebraMap g _, fun y => rfl, ?_, ?_, ?_⟩
  · intro a b b' h1 h2
    have hU := Ag_uH_of_agreeAwayFromPlace h1 h2
    exact G0_congr S D v h (AgreeOffPlacesAbove.act _ ((AgreeOffPlacesAbove.rfl' _).mul hU)) (sd_congr g v hU).1 (sd_congr g v hU).2
  · intro w0 hw0 y a
    funext b
    exact G0_congr S D v h (AgreeOffPlacesAbove.act _ ((Ag_aH_of_Ag hr' (Ag_mul_jFin a hw0 y)).mul (AgreeOffPlacesAbove.rfl' _))) rfl (fun _ _ => rfl)
  · intro a b
    refine ⟨ident S D D hD v h hr2 (fun _ _ _ => rfl) a b, ident S D D' hD' v h hr2 (fun X v' hv => ?_) a b⟩
    have hA := hDD v' hv
    unfold TestFunctionLocalFactor
    split_ifs with h'
    · rw [hA.1 h']
    · rw [hA.2 h']
