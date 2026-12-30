import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianCharacters.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.Operations
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinOperations.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.Induction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.InducedTrivial
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.CharacterGroup
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.Splitting
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.Main
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.Restriction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.Assembly.CyclicBaseChange.Prerequisites
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.DeligneLocalConstants
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinLocalFactors
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.NearEquivalence
set_option autoImplicit false
namespace ArtinGaloisProofs.nearT
open ArtinGalois.LocalGlobalCompatibilityInputs

theorem loc_holds : ArtinGalois.DeligneLocalConstants.Loc := by
  obtain ⟨h1, h2, _⟩ := ArtinGalois.EJ.jLent_holds
  exact ArtinGalois.ComparisonReductions.nLoc_holds h2 h1 h2.cond h2.checks

theorem pack (hM : Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) : ArtinGalois.E.Ops ∧ ArtinGalois.AbelianExtensionCharacters.StepChars ∧ ArtinGalois.FamilyRanksAndTraces.Ranks := by
  have hL := loc_holds
  have llc := hM.llc
  have wda : ArtinGalois.EL.WDa := ArtinGalois.EL.weilRepFirstReduction_holds llc
  have ranks : ArtinGalois.FamilyRanksAndTraces.Ranks := ArtinGalois.FamilyRanksAndTraces.nRanks_holds llc
  have indtr : ArtinGalois.InducedFamilyCharacter.IndTr := ArtinGalois.InducedFamilyCharacter.nIndTr_holds llc
  have artind : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility := ArtinGalois.ArtinFamilyInduction.artinInductionReduction_holds llc indtr ranks wda
  have opsex : ArtinGalois.E.OpsEx := ArtinGalois.EN.nOpsEx_holds llc
  have opsproj : ArtinGalois.E.OpsProj := ArtinGalois.EN.nOpsProj_holds llc
  have opsfe : ArtinGalois.E.FunctionalEquationOperations₂ := ArtinGalois.LocalConstantReductions.nOpsFE_holds hL llc opsex
  have opsart : ArtinGalois.E.ArtinFamiliesStable := ArtinGalois.ConditionalReductions.artinOperationsReduction_holds artind hM hB opsex
  have r1 : ArtinGalois.EL.R1 := ArtinGalois.EL.rankOneReduction_holds hM hB.nearPar hB.hk hB.tw
  have detone : ArtinGalois.InducedDeterminant.DetOne := ArtinGalois.InducedDeterminant.nDetOne_holds hM hB opsex opsproj artind
  have detgrp : ArtinGalois.InducedDeterminant.DetGrp := ArtinGalois.InducedDeterminant.nDetGrp_holds hM hB opsex r1
  have indsplit : ArtinGalois.InducedDeterminant.IndSplit := ArtinGalois.InducedDeterminant.nIndSplit_holds llc
  have loc3 := ArtinGalois.WeilDeligneLocalFacts.nLoc3_holds llc wda
  have detrk1 : ArtinGalois.InducedDeterminant.DetRk1 := ArtinGalois.InducedDeterminant.nDetRk1_holds hL hM hB opsex r1 ArtinGalois.InducedDeterminant.heckeCharacterRestriction₂_holds detone detgrp indsplit loc3.2.1
  have detind : ArtinGalois.BaseChangeIntermediate.DetInd := ArtinGalois.ConditionalReductions.nDetInd_holds detone detrk1 detgrp indsplit hL hM hB
  have opskeep : ArtinGalois.E.OpsKeep := ArtinGalois.EN.nOpsKeep_holds hM hB opsex detind
  have ops : ArtinGalois.E.Ops := ⟨opsex, opskeep, opsproj, opsart, opsfe⟩
  exact ⟨ops, ArtinGalois.AbelianExtensionCharacters.nStepChars_holds hM hB ops artind ranks wda, ranks⟩
end ArtinGaloisProofs.nearT
