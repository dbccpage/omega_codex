import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.EulerFactorIdentities
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part16
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz

theorem rankinSelbergResiduePos_of (hA4 : ArtinGalois.PW.A4true) (hPl : ArtinGalois.PW.PlAx) : ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.RankinSelbergResiduePos := by
  intro hH
  unfold ForallGlobalChoices ForallTwistData
  intro k i1 i2 k' L K i3 i4 hS T gc hB g n O hn
  exact ⟨0, fun κ _ Tw hN S hSY i τ π hm => (sys_facts hA4 hPl hH k k' L K hS T gc hB g n O κ Tw S hSY π).1⟩

theorem asFac_of (hA4 : ArtinGalois.PW.A4true) (hPl : ArtinGalois.PW.PlAx) : ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.AsFac := by
  intro hH
  unfold ForallGlobalChoices ForallTwistData
  intro k i1 i2 k' L K i3 i4 hS T gc hB g n O hn
  exact ⟨0, fun κ _ Tw hN S hSY i τ π hm => (sys_facts hA4 hPl hH k k' L K hS T gc hB g n O κ Tw S hSY π).2.1⟩

theorem rankinSelbergFactor_of (hA4 : ArtinGalois.PW.A4true) (hPl : ArtinGalois.PW.PlAx) : ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.RankinSelbergFactorisation := by
  intro hH
  unfold ForallGlobalChoices ForallTwistData
  intro k i1 i2 k' L K i3 i4 hS T gc hB g n O hn
  exact ⟨0, fun κ _ Tw hN S hSY i τ π hm => (sys_facts hA4 hPl hH k k' L K hS T gc hB g n O κ Tw S hSY π).2.2⟩

theorem head_of (hW : ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.KirillovWitnessesOfInputs) (hT : ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.XWt) : ArtinGalois.ConditionalImplications.KirillovWitnessesOfPlancherel := by
  intro hA4 hL1 hPl hE hSp hSU hSp2
  exact ⟨hW hA4 hL1 hPl hE hSp hSU hSp2, unramifiedFactors_holds (rankinSelbergResiduePos_of hA4 hPl) (asFac_of hA4 hPl)
    (rankinSelbergFactor_of hA4 hPl) (hT hA4 hL1 hPl hE hSp hSU hSp2)⟩

end ArtinGaloisProofs.MeanTestUnramified
