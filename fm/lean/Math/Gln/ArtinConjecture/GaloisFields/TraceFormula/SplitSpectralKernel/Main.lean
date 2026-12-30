import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.AverageAlmostEverywhere
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.SplitLocalGlobalComparison ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

section glob
variable {k : Fld} [NumberField k] [IsCMField k]
variable (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r : ℕ}
  (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K)

theorem update_splitEmbed_fst (c₁ c₂ : (g.Qs v h).x.G r) (a : (LocalCorrespondence.lf (i1 g v h).1).G r) :
    Function.update (splitPlacePoint g v h e c₁ c₂) (i1 g v h) a = splitPlacePoint g v h e a c₂ := by
  funext t
  rcases cases_T g v h t with rfl | rfl
  · rw [Function.update_self]; exact (splitEmbed_apply_fst g v h e a c₂).symm
  · rw [Function.update_of_ne (i12 g v h).symm]
    exact (splitEmbed_apply_snd g v h e c₁ c₂).trans (splitEmbed_apply_snd g v h e a c₂).symm

theorem update_splitEmbed_snd (c₁ c₂ : (g.Qs v h).x.G r) (b : (LocalCorrespondence.lf (i2 g v h).1).G r) :
    Function.update (splitPlacePoint g v h e c₁ c₂) (i2 g v h) b = splitPlacePoint g v h e c₁ (Matrix.GeneralLinearGroup.map e.toRingHom b) := by
  funext t
  rcases cases_T g v h t with rfl | rfl
  · rw [Function.update_of_ne (i12 g v h)]
    exact (splitEmbed_apply_fst g v h e c₁ c₂).trans (splitEmbed_apply_fst g v h e c₁ _).symm
  · rw [Function.update_self]
    exact ((splitEmbed_apply_snd g v h e c₁ _).trans (map_map_e' g v h e b)).symm
end glob
end ArtinGaloisProofs.SplitPairEmbedding

open NumberField MeasureTheory Topology Filter ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.SplitLocalGlobalComparison ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

theorem ArtinGalois.AutomorphicHeckeAnalysis.DensityLocalMultiplicityOne.nKSpecS3_holds : ArtinGalois.AutomorphicHeckeAnalysis.DensityLocalMultiplicityOne.SplitDensityOfMultiplicityOne := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.DensityLocalMultiplicityOne.SplitDensityOfMultiplicityOne ArtinGalois.AutomorphicHeckeAnalysis.LocalDensitySplitInert.SplitDensityOfPieces ArtinGalois.AutomorphicHeckeAnalysis.LocalDensitySplitInert.KSpecS
  intro hXP hE hSubgroupTreeOfCharts uniformSliceProperty hSMb hTr hRel hLoc hAvg hPsiLoc hRA hAdj hL hWhittakerConjTransport hPsiC
  intro k _ _ g v h r' a ε rr hIsL S₀ h₀ hhyp ν₀ K hfin hmeasK hX hInt e he hes hiso hcj μ _ _ ι _ hF hFlc
    V₀ P0 ψ0 μ0 hP1 hP2 hH hinv
  have : IsFiniteMeasure ν₀ := hfin
  obtain ⟨hne, hψw, hψb⟩ := (hPsiC k g (r' + 1) v).1 h
  have hψb' := hψb e he hcj
  have hae1 : ∀ᵐ x ∂ν₀, ∀ i, K x (hF i) = K x (av2 g v h e μ0 ψ0 (av1 g v h e μ0 ψ0 (hF i))) :=
    ae_all_iff.2 fun i => ae_average_eq g v h e he hes uniformSliceProperty hRA hψw hψb' S₀ h₀ hhyp ν₀ K hInt (hF i) (hFlc i).1
      (hFlc i).2 V₀ P0 ψ0 μ0 hP1 hP2 hH (hinv i)
  obtain ⟨j, hj⟩ := hRel hSubgroupTreeOfCharts uniformSliceProperty hSMb hTr a ε rr hIsL k (r' + 1) (g.Z (r' + 1)) (Nat.succ_pos r')
  have hae2 := hj S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ ν₀ K (hhyp j) hfin hmeasK hX hInt
  filter_upwards [hae1, hae2] with x hx1 hx2
  intro St hSt σ₁ σ₂ σb hpar1 hparb htrp hg1 hgb hg2
  obtain ⟨S, hS, hloc⟩ := hx2
  have hp1 := hXP k a ε rr hIsL S₀ (r' + 1) S St x hS hSt (g.Qs v h).w (r' + 1) _ hpar1
  have hpb := hXP k a ε rr hIsL S₀ (r' + 1) S St x hS hSt (conjOf (g.Qs v h).w) (r' + 1) _ hparb
  obtain ⟨σ₁', hd1, hyp455⟩ := hloc (i1 g v h) σ₁ hp1
  obtain ⟨σb', hdb, hokb⟩ := hloc (i2 g v h) σb hpb
  have hPL := (hPsiLoc k (r' + 1) (g.Z (r' + 1))).1
  have hloc1 : ∀ U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)),
      IsOpen (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) → IsCompact (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) →
      ∀ c₂, (fun c₁ => K x (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (splitPlacePoint g v h e c₁ c₂))) ∈ σ₁.Wh (g.Qs v h).D.ψ⁻¹ := by
    intro U hUo hUc c₂
    have hm := hLoc k (r' + 1) (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (i1 g v h) _ σ₁ σ₁' (K x) U (Nat.succ_pos r')
      (hPL (i1 g v h).1).1 (hPL (i1 g v h).1).2 hg1 hd1 hyp455 hUo hUc (splitPlacePoint g v h e 1 c₂)
    have e1 : (g.Z (r' + 1)).ψl (i1 g v h).1 = (g.Qs v h).D.ψ := hψw
    rw [e1] at hm
    have e2 : (fun c₁ : (g.Qs v h).x.G (r' + 1) => K x (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (splitPlacePoint g v h e c₁ c₂))) =
        (fun a : (g.Qs v h).x.G (r' + 1) =>
          K x (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (Function.update (splitPlacePoint g v h e 1 c₂) (i1 g v h) a))) := by
      funext c₁
      exact congrArg (fun z => K x (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U z)) (update_splitEmbed_fst g v h e 1 c₂ c₁).symm
    rw [e2]; exact hm
  have hloc2 : ∀ U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)),
      IsOpen (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) → IsCompact (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) →
      ∀ c₁, (fun c₂ => K x (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (splitPlacePoint g v h e c₁ c₂))) ∈ σ₂.Wh (g.Qs v h).D.ψ := by
    intro U hUo hUc c₁
    have hm := hLoc k (r' + 1) (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (i2 g v h) _ σb σb' (K x) U (Nat.succ_pos r')
      (hPL (i2 g v h).1).1 (hPL (i2 g v h).1).2 hgb hdb hokb hUo hUc (splitPlacePoint g v h e c₁ 1)
    let χ0 : AddChar (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K Circle := (g.Z (r' + 1)).ψl (conjOf (g.Qs v h).w)
    have ht := hWhittakerConjTransport k (g.Qs v h).w (conjOf (g.Qs v h).w) (r' + 1) σb σ₂ htrp e he hcj χ0⁻¹ _ hm
    have hch : (χ0⁻¹).compAddMonoidHom e.symm.toAddMonoidHom = (g.Qs v h).D.ψ := by
      have : (χ0⁻¹).compAddMonoidHom e.symm.toAddMonoidHom = (χ0.compAddMonoidHom e.symm.toAddMonoidHom)⁻¹ := by
        ext a; simp
      rw [this, hψb', inv_inv]
    rw [hch] at ht
    have e2 : (fun c₂ : (g.Qs v h).x.G (r' + 1) => K x (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (splitPlacePoint g v h e c₁ c₂))) =
        (fun c : (g.Qs v h).x.G (r' + 1) => K x (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U
          (Function.update (splitPlacePoint g v h e c₁ 1) (i2 g v h) (Matrix.GeneralLinearGroup.map e.symm.toRingHom c)))) := by
      funext c
      exact congrArg (fun z => K x (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U z))
        (((update_splitEmbed_snd g v h e c₁ 1 _).trans (congrArg (splitPlacePoint g v h e c₁) (map_map_e g v h e c))).symm)
    rw [e2]; exact ht
  obtain ⟨C, W₁, W₂, hW₁, hW₂, hS₁, hS₂, hl₁, hl₂, hC⟩ := core g v h e he hes μ hF hFlc V₀ P0 ψ0 μ0 hP1 hP2 hH
    (K x) σ₁ σ₂ hg1 hg2 hL hE hAvg hloc1 hloc2 hx1
  exact ⟨C, W₁, W₂, hW₁, hW₂, hS₁, hS₂, hl₁, hl₂, hC⟩
