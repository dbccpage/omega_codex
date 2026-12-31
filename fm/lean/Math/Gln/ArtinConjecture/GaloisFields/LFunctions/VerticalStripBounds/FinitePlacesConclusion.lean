import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.AssemblyWeakBaseChange
import Gln.ArtinConjecture.GaloisFields.LFunctions.VerticalStripBounds.Conclusion
import Gln.ArtinConjecture.GaloisFields.LFunctions.StripBounds.Variant
import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductMatching.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.FromConjugateForm
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.ConjugateForm
import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductMatching.DualMain
import Gln.ArtinConjecture.GaloisFields.LFunctions.Entireness.LocalConditions
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.Entireness.ConductorCondition
import Gln.ArtinConjecture.GaloisFields.LFunctions.Entireness.ArchimedeanCondition
import Gln.ArtinConjecture.GaloisFields.LFunctions.Entireness.LocalConditionPart04
import Gln.ArtinConjecture.GaloisFields.LFunctions.Entireness.LocalFactorNonvanishing
import Gln.ArtinConjecture.GaloisFields.LFunctions.ArchimedeanParameters.BaseChange
import Gln.ArtinConjecture.GaloisFields.LocalFields.AdditiveCharacters.TateCharacterConductor
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeConductor.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.ConductorExponent
set_option autoImplicit false
namespace ArtinGalois.InducedOftenGood
theorem oftenGoodAssemblyGammaFactors_holds : ArtinGalois.InducedOftenGood.OftenGoodAssemblyGammaFactors := by
  intro hJW hRWY hTwN hCWN hIGN hyp114 hSubgroupTreeOfCharts hMain hGW hMS hCT hE2p hA12 htemperedMember hRankinSelbergFinitePart hyp269 hDC hEps hNP hSMO hCD hCE hDCond hLoc hCW hMCW hE22
  have hBCE := ArtinGalois.InducedOftenGood.bCExact_holds
  have hEMT : EntMatchT := ArtinGalois.InducedOftenGood.entMatchB_holds hBCE hNP
  have hentireMatch : ArtinGalois.FamilyConductorBounds.EntMatchL2 := ArtinGalois.FamilyConductorBounds.entMatchL3_holds hBCE hNP
  have hTw : ArtinGalois.EntirenessBoundedConductor.TwCond := hTwN hSubgroupTreeOfCharts hNP
  have hERW : ArtinGalois.EntirenessBoundedConductor.EntRankW := hRWY hMCW hTw
  have hFix : ArtinGalois.FamilyConductorBounds.FixCondF := ArtinGalois.FamilyConductorBounds.fixedFormConductorOfDual_holds hSubgroupTreeOfCharts hCD hCE hDCond
  have hENT : EntirenessOfTempered := hJW hentireMatch hERW hFix
  have hCWF : ArtinGalois.FamilyConductorBounds.CondWF := hCWN htemperedMember hCW hNP hSMO hSubgroupTreeOfCharts
  have hBCB : ArtinGalois.FamilyConductorBounds.BCCondBd := ArtinGalois.FamilyConductorBounds.bCCondBdF_holds hCWF hFix
  have hIG : ArtinGalois.FamilyConductorBounds.InfGam := hIGN hSubgroupTreeOfCharts hMain hA12 hE22
  have hIBC : ArtinGalois.FamilyConductorBounds.BaseChangeArchimedeanBounded := ArtinGalois.FamilyConductorBounds.archimedeanBoundOfGammaFactor_holds hMS hIG
  have hEL2 : ArtinGalois.FamilyConductorBounds.EntLocal2 := ArtinGalois.FamilyConductorBounds.entLocalJ_holds (ArtinGalois.FamilyConductorBounds.localEntirenessOfLocalBound_holds hLoc)
    (ArtinGalois.FamilyConductorBounds.localEntirenessOfBaseChangeCond_holds ArtinGalois.FamilyConductorBounds.stdExC_holds hBCB) (ArtinGalois.FamilyConductorBounds.localEntirenessOfArchimedeanBound_holds hCD hIBC)
    ArtinGalois.FamilyConductorBounds.entLocD_holds ArtinGalois.FamilyConductorBounds.entLocE_holds
  have hFEc : ArtinGalois.CodiscreteFunctionalEquation.FEc := ArtinGalois.CompletedLFunctionEquation.codiscreteFEOfCompletedFE_holds (hyp114 hSubgroupTreeOfCharts hMain hGW hMS hCT hE2p hA12 htemperedMember hyp269 hDC hEps hentireMatch hEL2)
  have hFE : RankinSelbergCompletedFunctionalEq := ArtinGalois.CodiscreteFunctionalEquation.functionalEquationOfCodiscrete_holds (fun _ _ _ _ _ _ _ => hFEc) hSubgroupTreeOfCharts hMain hGW hMS hCT hE2p hA12
  exact ArtinGalois.DualConjugateEpsilonShape.oftenGoodEpsilonShapeAssembly_holds hENT ArtinGalois.InducedOftenGood.boundednessOfTemperedMatch_holds (fun _ _ _ _ _ _ _ _ _ _ _ _ => hFE)
    hSubgroupTreeOfCharts hMain hGW hMS hCT hE2p hA12 htemperedMember hRankinSelbergFinitePart hyp269 hDC hEps hEMT
end ArtinGalois.InducedOftenGood
