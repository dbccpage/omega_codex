import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.AveragedDensity
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertSpectralKernel.LocalStatement
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SpectralKernelUniformAssembly
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.InertLocalGlobalComparison ArtinGaloisProofs.InertKernelAdjoint

theorem ArtinGalois.AutomorphicHeckeAnalysis.L13.nKSpecI6_holds : ArtinGalois.AutomorphicHeckeAnalysis.L13.InertKernelSpectralOfPieces := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L13.InertKernelSpectralOfPieces ArtinGalois.AutomorphicHeckeAnalysis.L13.KSpecI6
  intro hXP hSpectralMeasureExists hSubgroupTreeOfCharts uniformSliceProperty hSMb hTr hRel hLoc hAvg hPsiL hRA hAdj hLSP hPsiC
  intro k _ _ g r' a ε rr hL
  have hn : 0 < r' + 1 := Nat.succ_pos r'
  obtain ⟨jS, hS⟩ := hRel hSubgroupTreeOfCharts uniformSliceProperty hSMb hTr a ε rr hL k (r' + 1) (g.Z (r' + 1)) hn
  obtain ⟨jE, hE⟩ := ArtinGaloisProofs.InertAveragedDensity.ae_adj_le uniformSliceProperty hRA hPsiC g r'
  refine ⟨max jS jE, ?_⟩
  intro v h S₀ h₀ hHyp ν₀ K hfin hmeasK hX hInt μ hμ hμr ι _ hF hFlc V₀ P0 ψ0 μ0 hPc hH hinv
  have hae1 := hS S₀ (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) h₀ ν₀ K (hHyp jS (le_max_left _ _)) hfin hmeasK hX hInt
  have hae2 : ∀ᵐ x ∂ν₀, ∀ i, K x (hF i) = K x (inertMirabolicAverage₂ g v h μ0 ψ0 (hF i)) :=
    ae_all_iff.2 fun i => hE v h S₀ h₀ (fun j hj => hHyp j (hj.trans (le_max_right _ _))) ν₀ K hInt V₀ P0 ψ0 μ0 hPc hH
      (hF i) (hFlc i).1 (hFlc i).2 (hinv i)
  filter_upwards [hae1, hae2] with x hx1 hx2
  intro St hSt σ' hSP hgen
  obtain ⟨S, hSX, hloc⟩ := hx1
  have hSP' := hXP k a ε rr hL S₀ (r' + 1) S St x hSX hSt _ _ _ hSP
  obtain ⟨σd, hdual, hOK⟩ := hloc ⟨_, inert_place_mem_placesAbove g v h⟩ σ' hSP'
  have hψ : (g.Z (r' + 1)).ψl (g.Qi v h).w = (g.Qi v h).Dx.ψ := (hPsiC k g (r' + 1) v).2 h
  obtain ⟨hψc, hψ1⟩ := (hPsiL _ (r' + 1) (g.Z (r' + 1))).1 (g.Qi v h).w
  have hWh : ∀ U : Subgroup (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1)),
      IsOpen (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) → IsCompact (U : Set (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) →
      (fun a => K x (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (E g v h (r' + 1) a))) ∈ σ'.Wh (g.Qi v h).Dx.ψ⁻¹ := by
    intro U hUo hUc
    have := hLoc _ (r' + 1) (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) ⟨_, inert_place_mem_placesAbove g v h⟩ ((g.Z (r' + 1)).ψl (g.Qi v h).w) σ' σd (K x) U
      hn hψc hψ1 hgen hdual hOK hUo hUc 1
    rw [hψ] at this
    simpa only [update_eq_inertEquiv] using this
  have := hμ
  exact loc_main hAvg hAdj hLSP hSpectralMeasureExists g v h r' σ' hgen (K x) μ V₀ P0 ψ0 μ0 hPc hH hWh ι hF hFlc hx2
