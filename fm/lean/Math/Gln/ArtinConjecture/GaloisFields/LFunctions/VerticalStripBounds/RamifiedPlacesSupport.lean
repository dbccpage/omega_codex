import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.Assembly
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.InertialFiniteness
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.BaseChangeNoMonodromy
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.Boundedness
import Gln.ArtinConjecture.GaloisFields.LocalFields.BoundedParameters.Support
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.UnitarySupport
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConductorTower.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.MemberConductor.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorBounds.DirectSumLowerBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.Conductor
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalParameters.ConductorAdditivity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.ConductorBound
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilDeligneConductors.InducedConductorBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.ConductorDifference
import Gln.ArtinConjecture.GaloisFields.Assembly.LocalParameters.BaseCase
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NearEquivalence.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalIdentities.RankTransport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.Existence
import Gln.ArtinConjecture.GaloisFields.LocalFields.BoundedParameters.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.TopSupport
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.CharacterSums
import Gln.ArtinConjecture.GaloisFields.LocalFields.InertialTypes.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.InertialTypes.GaloisExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorRestriction.LowerBound
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorRestriction.UpperBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.TopField
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligneRestriction.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.Supercuspidal
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorBounds.EllipticBound
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtension.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilParameters.RestrictionMap
import Gln.ArtinConjecture.GaloisFields.NumberFields.GaloisTowers.Main
import Gln.ArtinConjecture.GaloisFields.NumberFields.Globalization.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.TotallyRealTower
import Gln.ArtinConjecture.GaloisFields.FieldTheory.AbelianTower.Main
import Gln.ArtinConjecture.GaloisFields.FieldTheory.GaloisLayers.CompositumLayers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.SphericalSupport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeData.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilGroup.CharacterParameters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.LocalConsequences
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeepRestriction.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilParameters.DeepCharacterRestriction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DepthRestriction.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.NormOfUnits.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SatakeParameters.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.ConductorSupportAssembly

theorem stepCond (hCs : WeilDeligneDictionary.Conductors) (hEps : ArtinGalois.DualConjugateEpsilonShape.EpsShape) (hOps : ArtinGalois.E.Ops) (hFG : ArtinGalois.E.FunGam)
    (hFS : ArtinGalois.BaseChangeIntermediate.FunSum) (hE22 : ArtinGalois.E.ParameterEqOfGammaFactorEq) (hI : ArtinGalois.RamifiedPlaceBounds.RamifiedBaseChangeInputs) : ArtinGalois.BoundedStepLemmas.StepCond :=
  ArtinGalois.StepConductorPieces.stepCondC2_holds (ArtinGalois.SumConductorAdditivity.sumBC_holds hCs) ArtinGalois.StepConductorPieces.twistB_holds ArtinGalois.StepConductorPieces.induced_conductor_bound
    (ArtinGalois.EpsilonExponentBound.expBC_holds hEps) ArtinGalois.StepConductorPieces.localParametersBaseCase_holds
    (by unfold ArtinGalois.StepConductorPieces.TwistedIsobaricSumNear; intro hM; exact ArtinGalois.NearEquivalenceBase.nearTC_holds (ArtinGalois.StepConductorPieces.localParametersBaseCase_holds hM) hM)
    (ArtinGalois.InductionSumLocalMatch.inductionSumLocalMatchOfInputs_holds hOps hFG hFS hE22) hI.2.2.2.2.1 hI.2.1

theorem topSupp (htemperedMember : ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces) (hLLC : LocalCorrespondence.LLC) (hCs : WeilDeligneDictionary.Conductors) (hAll : LocalCorrespondence.All)
    (hCompF : ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂) (hSpan : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (hLev : ArtinGalois.AutomorphicAnalyticInputs.LevCond) (hE2b : ArtinGalois.EllipticWhittakerLocal.EllipticGaloisEpsilonConductor)
    (hOps : ArtinGalois.E.Ops) (hCyc : ArtinGalois.CyclicLayerMultiplicity.CycMultR) (hLent : ArtinGalois.AutomorphicParameterComparison.Lent) (hLent2 : ArtinGalois.LocalGlobalInputs.Lent2)
    (hFinSub : ArtinGalois.WeilRepBoundedConductorFiniteness.FinSub) (hFinCond : ArtinGalois.WeilRepBoundedConductorFiniteness.FinCond) (hArt : ArtinGalois.LocalClassFieldConductor.ArtinReciprocityCommutesWithNorm)
    (hChar : ArtinGalois.LocalClassFieldConductor.CharCond) (hIF : ArtinGalois.InertialTypesFiniteConductor.InertFinC) : ArtinGalois.BoundedStepLemmas.TopSupp := by
  unfold ArtinGalois.BoundedStepLemmas.TopSupp
  intro hI
  have hLB : ArtinGalois.DeepLocalFacts.LocBddS := ArtinGalois.LocalBoundedLanglands.localBoundedOfTemperedLanglands_holds htemperedMember hLLC hLent hLent2
  have hCS : ArtinGalois.DeepLocalFacts.MemberConductorBound := ArtinGalois.LevelConductorBound.conductorBoundOfLevel_holds hCompF hSpan hLev hE2b
  have hDZ : ArtinGalois.UniformDepthTransfer.DepthResZ :=
    ArtinGalois.PrincipalUnitNorms.depthRestrictionOfUnitNorms_holds ArtinGalois.PrincipalUnitNorms.normUnit_holds hI.1 hCs hAll hArt hChar
  have hRC : ArtinGalois.DeepRestrictionCharacters.ResCharDeep := ArtinGalois.UniformDepthTransfer.resCharDeepC3_holds hLLC hI.2.2.2.2.2.1 hDZ
  have hDR : ArtinGalois.DeepLocalFacts.DeepRes := ArtinGalois.DeepRestrictionCharacters.deepResC2_holds hRC ArtinGalois.ConductorsOfSums.condSumGe_holds
  have hLC : ArtinGalois.TopFieldSupport.LocCons := ArtinGalois.TopFieldLocalInputs.locConsR2_holds hLLC hDR hLB hCS
  have hLY : ArtinGalois.TopFieldSteps.UniformLocalGaloisExtension :=
    ArtinGalois.UnramifiedRestrictionExistence.localRestrictionStatement_holds hLB hCS ArtinGalois.UnramifiedRestrictionExistence.unrOne_holds ArtinGalois.UnramifiedRestrictionExistence.resEx_holds
  have hFl : ArtinGalois.TopFieldSteps.Fields :=
    ArtinGalois.GaloisTowerLayers.fieldsC2_holds ArtinGalois.GaloisTowerLayers.globalization_holds ArtinGalois.GaloisTowerLayers.tower_holds ArtinGalois.GaloisTowerLayers.chainAb_holds
      ArtinGalois.GaloisTowerLayers.layer_holds hLLC hLent2 hFinSub
  have hTF : ArtinGalois.TopFieldSupport.TopField :=
    ArtinGalois.TopFieldAssembly.topFieldT3_holds hLY hFl ArtinGalois.TopFieldSteps.suppK1_holds ArtinGalois.TopFieldSteps.datB_holds ArtinGalois.TopFieldSteps.parB_holds htemperedMember hLLC
  have hFS : ArtinGalois.InertialTypeConductor.FiniteInertialTypesBoundedCond :=
    ArtinGalois.InertialFinitenessGaloisExt.finiteInertialTypesOfGaloisExt_holds (hIF hLLC hCs hFinCond) ArtinGalois.InertialFinitenessGaloisExt.galExt_holds
  exact ArtinGalois.TopFieldSupport.topSuppR3_holds htemperedMember ArtinGalois.SupportRestrictionCharacters.supportRestrictsAtFinitePlaces_holds
    (ArtinGalois.CyclicMultiplicityStep.step2cB_holds hI.1 hI.2.1 hOps hCyc) hFS ArtinGalois.InertialTypeConductor.condResLow_holds
    (ArtinGalois.RestrictionConductorUpper.condResUpL_holds hLLC hCs) hTF hLC hI

theorem top (hIF : ArtinGalois.InertialTypesFiniteConductor.InertFinC) : ArtinGalois.RamifiedPlacesTop.RamifiedPlacesAssembly := by
  unfold ArtinGalois.RamifiedPlacesTop.RamifiedPlacesAssembly
  intro htemperedMember hLLC hCs hAll hCompF hSpan hLev hE2b hEps hOps hFG hFS hE22 hCyc hLent hLent2 hFinSub
    hFinCond hArt hChar _hEll
  have hTS : ArtinGalois.BoundedStepLemmas.TopSupp := topSupp htemperedMember hLLC hCs hAll hCompF hSpan hLev hE2b hOps hCyc hLent hLent2
    hFinSub hFinCond hArt hChar hIF
  refine ⟨?_, ?_, ?_⟩
  · unfold ArtinGalois.RamifiedPlaceBounds.LocBdW
    intro hI
    exact ArtinGalois.StepBoundSupport.localBoundGaloisDescent_holds htemperedMember ArtinGalois.BoundedStepLemmas.boundedParameters_holds
      (ArtinGalois.StepBoundSupport.stepBdJ_holds ArtinGalois.StepBoundSupport.bdSupp_holds ArtinGalois.StepBoundSupport.stepBdS_holds hCompF)
      ArtinGalois.BoundedStepLemmas.stepEx_holds hTS hI
  · unfold ArtinGalois.RamifiedPlaceBounds.RamifiedConductorPartBound
    intro hI
    exact ArtinGalois.TemperedBaseChangeBounds.conductorBoundOfTemperedSteps_holds htemperedMember (stepCond hCs hEps hOps hFG hFS hE22 hI) ArtinGalois.BoundedStepLemmas.stepEx_holds hTS hI
  · unfold ArtinGalois.RamifiedPlaceBounds.MemCondW
    intro hI
    have hSMO : ArtinGalois.BaseChangeIntermediate.VirtualStrongMultiplicityOne := ArtinGalois.EN.strongMultiplicityOneReduction_holds hI.2.1.orth hI.2.1.lrs ArtinGalois.Pair.adj_holds
    exact ArtinGalois.ConductorsOfSums.memberConductorOfSumBound_holds ArtinGalois.ConductorsOfSums.condSumGe_holds htemperedMember hSMO
      (stepCond hCs hEps hOps hFG hFS hE22 hI) ArtinGalois.BoundedStepLemmas.stepEx_holds hTS hI

end ArtinGaloisProofs.ConductorSupportAssembly
