import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.Reindexing
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Vn
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces
def RkB : Prop := SysCen → Conv → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O =>
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) i μ, IsSupportedOffS T Tw n gc μ →
    ∀ r ∈ Finset.Icc 1 n,
      ∫ u in (g.Z (2 * n + 1)).DU, (∑' p : GL (Fin r) k × ArtinGaloisProofs.RankOrbits.RankSectionQuotient k (2 * n + 1) r,
          S.Φ i μ (g.act (ArtinGaloisProofs.RankOrbits.gQ (ArtinGalois.KA.sCirc (cmComplexConjugation k) (2 * n + 1) r p.1.val))
            (ArtinGaloisProofs.RankOrbits.gQ p.2.out.1 * u.1))) * ((g.Z (2 * n + 1)).χ u.1)⁻¹ ∂(g.Z (2 * n + 1)).μU =
        GeometricRankTerm g (2 * n + 1) r (S.Φ i μ)
def RankOrbitUnfolding : Prop := SysCen → Conv → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O =>
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) i μ, IsSupportedOffS T Tw n gc μ →
    ∀ r ∈ Finset.Icc 1 n, partI g (S.Φ i μ) (RkSet g _ r) = GeometricRankTerm g _ r (S.Φ i μ)
end ArtinGalois.AutomorphicHeckeAnalysis.Vn
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA

theorem rankOrbitUnfolding_of_rkB (hB : RkB) : RankOrbitUnfolding := by
  intro hSC hConv hCS hUM
  have hB' := hB hSC hConv hCS hUM
  have hS' := hSC
  unfold SysCen at hS'
  unfold ForallGlobalChoices ForallTwistData at hB' hS' ⊢
  intro k _ _ k' L K _ _ hS T gc hb g n O hn
  obtain ⟨κ1, h1⟩ := hB' k k' L K hS T gc hb g n O hn
  obtain ⟨κ2, h2⟩ := hS' k k' L K hS T gc hb g n O hn
  refine ⟨max κ1 κ2, fun κ hκ Tw hTw S i μ hoff r hr => ?_⟩
  have hr' := Finset.mem_Icc.mp hr
  have hcc : ∀ x, g.c (g.c x) = x := (hCS k g.c g.hc).1
  have hZ := ((h2 κ (le_trans (le_max_right _ _) hκ) Tw hTw S i).2 μ)
  rw [← h1 κ (le_trans (le_max_left _ _) hκ) Tw hTw S i μ hoff r hr]
  unfold partI
  congr 1
  funext u
  rw [rkA g (r := r) (by omega) (S.Φ i μ) hcc (fun s z hs hz => hZ s z hoff hs hz) u.1]

theorem rank_orbits_of_unfolding (hU : RankOrbitUnfolding) : ArtinGalois.AutomorphicHeckeAnalysis.Vn.XRk := by
  intro hSC hConv hCS hUM hV hK1 hK1d
  have hV' := hV hSC hConv
  have hU' := hU hSC hConv hCS hUM
  have hC' := hConv
  unfold ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.Conv at hC'
  unfold ForallGlobalChoices ForallTwistData at hV' hU' hC' ⊢
  intro k _ _ k' L K _ _ hS T gc hb g n O hn
  obtain ⟨κ1, h1⟩ := hV' k k' L K hS T gc hb g n O hn
  obtain ⟨κ2, h2⟩ := hU' k k' L K hS T gc hb g n O hn
  obtain ⟨κ3, h3⟩ := hC' k k' L K hS T gc hb g n O hn
  refine ⟨max κ1 (max κ2 κ3), fun κ hκ Tw hTw S i μ hoff r hr => ?_⟩
  have hr' := Finset.mem_Icc.mp hr
  have hcv := h3 κ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ) Tw hTw S i μ hoff
  have hsub : RkSet g (2 * n + 1) r ⊆ rankOrbitPart g (2 * n + 1) r := fun s hs =>
    ⟨(inUnipotentCentreOrbit_inR hr'.1 (by omega) hs).2, (inUnipotentCentreOrbit_inR hr'.1 (by omega) hs).1⟩
  have hInv : IsUnipotentStable g (rankOrbitPart g (2 * n + 1) r \ RkSet g (2 * n + 1) r) := by
    rintro s ⟨⟨hno, hR⟩, hns⟩ s' u v z hu hvu hz h
    exact ⟨⟨fun h1 => hno (inOne_pull hu hvu hz h h1), inR_push hu hvu hz h hR⟩,
      fun h1 => hns (inUnipotentCentreOrbit_pull hu hvu hz h h1)⟩
  have hNC : ∀ s ∈ rankOrbitPart g (2 * n + 1) r \ RkSet g (2 * n + 1) r, IsNonContributing (representativeRationalMatrix g s) := by
    rintro s ⟨⟨hno, hR⟩, hns⟩
    exact noncontributing_of_orbit_condition hK1 ⟨n, rfl⟩ (rationalMatrix_mem_symmetricSpace_complexConj g s) hR hno hns
  rw [← Set.union_sdiff_cancel hsub, partialIntegral_union g _ hcv Set.disjoint_sdiff_right,
    h2 κ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ) Tw hTw S i μ hoff r hr,
    h1 κ (le_trans (le_max_left _ _) hκ) Tw hTw S i μ hoff _ hInv hNC, add_zero]

theorem xRk_of (hB : RkB) : ArtinGalois.AutomorphicHeckeAnalysis.Vn.XRk := rank_orbits_of_unfolding (rankOrbitUnfolding_of_rkB hB)

end ArtinGaloisProofs.RankOrbits
