import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.VerticalStripBounds.RamifiedPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NearEquivalence.Hypotheses
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupOpenSubgroups.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.CharacterFiniteness.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.LocalEquality
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.Main
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.GammaQuotient
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.SumsTensorsInductions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.Multiplicities
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateComponents.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TwistsAndBoundedness
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.Induction
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.Shape
import Gln.ArtinConjecture.GaloisFields.TraceFormula.EllipticTerms.Localization
import Gln.ArtinConjecture.GaloisFields.Assembly.LocalParameters.BaseCase
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.GaloisSide
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.EllipticSupercuspidal
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.SupercuspidalGeneric
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.LocalReciprocity.NormCompatibility
import Gln.ArtinConjecture.GaloisFields.LocalFields.CharacterExtension.Conductor
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ArtinGaloisProofs.TripleAssemblyAbovePlaces

theorem triple (hCompF : ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂) (hLev : ArtinGalois.AutomorphicAnalyticInputs.LevCond) (hSpan : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc)
    (htemperedMember : ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces) (hSmallParameterNoCommonPole : ArtinGalois.E.SmallParameterNoCommonPole) (hPolesDetermineSmallParameter : ArtinGalois.E.PolesDetermineSmallParameter) (hJor : ArtinGalois.WeilRepBoundedConductorFiniteness.Jordan)
    (hTen : ArtinGalois.LocalGlobalCompatibilityInputs.TensorConductorBound) (hE2b : ArtinGalois.EllipticWhittakerLocal.EllipticEpsilonConductor) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) :
    ArtinGalois.RamifiedPlaceBounds.LocBdW ∧ ArtinGalois.RamifiedPlaceBounds.RamifiedConductorPartBound ∧ ArtinGalois.RamifiedPlaceBounds.MemCondW := by
  obtain ⟨hLent, hLent2, _⟩ := ArtinGalois.EJ.jLent_holds
  have llc : LocalCorrespondence.LLC := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have hCs : WeilDeligneDictionary.Conductors := WeilDeligneDictionary.conductorsS LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have hAll : LocalCorrespondence.All := llc.1
  have hL : ArtinGalois.DeligneLocalConstants.Loc := ArtinGaloisProofs.nearT.loc_holds
  have hB : ArtinGalois.BaseChangeIntermediate.Base := ArtinGalois.StepConductorPieces.localParametersBaseCase_holds hM
  obtain ⟨ops, step, ranks⟩ := ArtinGaloisProofs.nearT.pack hM hB
  have wda : ArtinGalois.EL.WDa := ArtinGalois.EL.weilRepFirstReduction_holds llc
  have wdb : ArtinGalois.EL.WDb := ArtinGalois.EL.weilRepSecondReduction_holds llc wda
  have wdc : ArtinGalois.EL.WDc := ArtinGalois.EL.weilRepThirdReduction_holds llc wda
  have indtr : ArtinGalois.InducedFamilyCharacter.IndTr := ArtinGalois.InducedFamilyCharacter.nIndTr_holds llc
  have conj := ArtinGalois.AbelianExtensionCharacters.nConj_holds hM hB ops indtr ranks wda
  have fungam := ArtinGalois.LocalConstantReductions.nFunGam_holds hL llc
  have funsum := ArtinGalois.LocalConstantReductions.nFunSum_holds hL hM hB ops
  have finsub := ArtinGalois.WeilRepBoundedConductorFiniteness.nFinSub_holds llc hLent2
  have st := ArtinGalois.ConditionalReductions.nSt_holds finsub hLent2 hL hLent hCs
  have deteq := ArtinGalois.EN.nDetEq_holds hM hB
  have locc := ArtinGalois.ConditionalReductions.localFactorComparison_holds ArtinGalois.HeckeCharacterApproximation.heckeApproximationReduction_holds hL hM hB ops.1
  have e22 := ArtinGalois.LocalConstantReductions.local_comparison_reduction_holds hL llc st hSmallParameterNoCommonPole hPolesDetermineSmallParameter deteq locc
  have cyc := ArtinGalois.CyclicLayerMultiplicity.nCycMultR_holds hL hM hB ops fungam funsum e22 wda wdb wdc step conj
  have chr := ArtinGalois.BoundedConductorCharacters.nChrFin_holds llc hLent2 hL wdb
  have fincond := ArtinGalois.ConditionalReductions.nFinCond_holds hTen chr llc hLent2 hL wda wdb wdc hJor finsub
  have obj69 := ArtinGalois.EllipticWhittakerLocal.galoisEpsilonOfGammaFactor_holds ArtinGalois.EllipticWhittakerLocal.ellipticSupercuspidalClaim_holds ArtinGalois.EllipticWhittakerLocal.sCGenSt_holds hE2b
  have eps := ArtinGalois.DualConjugateEpsilonInputs.epsShapeX_holds hT hCs
  have ell := ArtinGalois.EntirenessBoundedConductor.ellLocN_holds hT
  exact ArtinGalois.RamifiedPlacesTop.ramifiedPlacesAssembly_holds htemperedMember llc hCs hAll hCompF hSpan hLev obj69 eps ops fungam funsum e22 cyc
    hLent hLent2 finsub fincond ArtinGalois.LocalClassFieldConductor.artinReciprocityCommutesWithNorm_holds ArtinGalois.LocalClassFieldConductor.charCond_holds ell

end ArtinGaloisProofs.TripleAssemblyAbovePlaces

theorem ArtinGalois.RamifiedAssemblyDischarged.ramifiedPlacesReducedAssembly_holds : ArtinGalois.RamifiedAssemblyDischarged.RamifiedPlacesReducedAssembly := by
  unfold ArtinGalois.RamifiedAssemblyDischarged.RamifiedPlacesReducedAssembly
  intro hCompF hLev hSpan htemperedMember hSmallParameterNoCommonPole hPolesDetermineSmallParameter hJor _ _ _ hTen hE2b
  refine ⟨fun hI => ?_, fun hI => ?_, fun hI => ?_⟩
  · exact (ArtinGaloisProofs.TripleAssemblyAbovePlaces.triple hCompF hLev hSpan htemperedMember hSmallParameterNoCommonPole hPolesDetermineSmallParameter hJor hTen hE2b hI.2.1 hI.1).1 hI
  · exact (ArtinGaloisProofs.TripleAssemblyAbovePlaces.triple hCompF hLev hSpan htemperedMember hSmallParameterNoCommonPole hPolesDetermineSmallParameter hJor hTen hE2b hI.2.1 hI.1).2.1 hI
  · exact (ArtinGaloisProofs.TripleAssemblyAbovePlaces.triple hCompF hLev hSpan htemperedMember hSmallParameterNoCommonPole hPolesDetermineSmallParameter hJor hTen hE2b hI.2.1 hI.1).2.2 hI
