import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.OrbitRepresentatives
import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.DeterminantInvariant
import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.BoundedVectors
import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.HaarMeasure
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.ThetaIntegrability
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingAssembly
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

theorem unf2_of_thU_fixIso_phiInt : ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → ArtinGalois.AutomorphicHeckeAnalysis.ThetaSlabIntegrability.PhiInt → EventualUnfoldingIdentity := by
  intro hThU hFix hAbs hH
  have hA := hAbs hH
  obtain ⟨-, -, -, hCS, -, hSC, -, -, -, -, -, hIn, hSubgroupTreeOfCharts, hSat, -, -, -, hFam, -⟩ := hH
  have hT := hThU hIn hSubgroupTreeOfCharts hSat hFam
  intro k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₁, hT1⟩ := hT k k' L K hS T gc hB g n O hn
  obtain ⟨κ₂, hSC1⟩ := hSC k k' L K hS T gc hB g n O hn
  obtain ⟨κ₃, hA1⟩ := hA k k' L K hS T gc hB g n O hn
  obtain ⟨μF, DF, h1, h2, h3, h4, h5⟩ := ArtinGaloisProofs.MeanTestUnfolding.exists_biinvariant_measure_fundamentalDomain hFix g (2 * n + 1)
  obtain ⟨R, hRGQ, hdec, e, he⟩ := ArtinGaloisProofs.MeanTestUnfolding.exists_orbit_representative k g (2 * n + 1)
  have hcc : ∀ a, g.c (g.c a) = a := (hCS k g.c g.hc).1
  have hGQc : (RationalGeneralLinear k (2 * n + 1) : Set (RamanujanSelberg.G k (2 * n + 1))).Countable :=
    Set.countable_coe_iff.mp (ArtinGaloisProofs.MeanTestUnfolding.countable_GQ (k := k) (N := 2 * n + 1))
  have hRc : Countable R := (Set.Countable.mono hRGQ hGQc).to_subtype
  have := (g.Z (2 * n + 1)).h
  refine ⟨⟨μF, DF, ⋃ ρ : R, ρ.1 • (g.Z (2 * n + 1)).D⟩, ⟨h1, h2, h3, h4, h5, ?_⟩, 1, max κ₁ (max κ₂ κ₃), ?_⟩
  · exact ArtinGaloisProofs.MeanTestUnfolding.fd_union (g.Z (2 * n + 1)).μ (RationalGeneralLinear k (2 * n + 1)) _
      (sup_le inf_le_left (ArtinGaloisProofs.MeanTestUnfolding.rationalCentre_le_rationalPoints (k := k))) R hRGQ hdec _ (g.Z (2 * n + 1)).fd
  intro κ hκ Tw hTw S i τ φ hφ
  have hκ1 : κ ≥ κ₁ := le_trans (le_max_left _ _) hκ
  have hκ2 : κ ≥ κ₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ
  have hκ3 : κ ≥ κ₃ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ
  have hoff : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
  rw [one_mul]
  show _ = ∫ x in (⋃ ρ : R, ρ.1 • (g.Z (2 * n + 1)).D) ∩ determinantSlab₂, S.Φ i 0 (g.act 1 x) * conj (φ x) ∂(g.Z (2 * n + 1)).μ
  obtain ⟨f, -, hf⟩ := hφ
  obtain ⟨hc, hinv, hbdd⟩ := ArtinGaloisProofs.MeanTestUnfolding.rational_invariant_and_bounded_of_mem_space f φ hf
  refine ArtinGaloisProofs.MeanTestUnfolding.kernel_unfolding_gluing g hcc R hRGQ hdec e he (ArtinGaloisProofs.MeanTestUnfolding.absDet_rational_mul k (2 * n + 1))
    (S.Φ i 0) φ (fun s z hz hs => (hSC1 κ hκ2 Tw hTw S i).2 0 s z hoff hs hz)
    ((hT1 κ hκ1 Tw hTw S i 0 hoff).1) hc ?_ hbdd (hA1 κ hκ3 Tw hTw S i)
  rintro γ ⟨γ', rfl⟩ x
  exact hinv γ' x
end ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingAssembly
