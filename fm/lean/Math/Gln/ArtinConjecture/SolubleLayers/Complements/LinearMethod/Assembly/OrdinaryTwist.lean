import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.Ordinary
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.Ordinary.Hypotheses
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace ArtinSoluble
theorem L.PatchedFamilies.Ord.Line.Partner.l4_proof : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.l4_type _) := by
  chain% [
    ArtinGalois.PrincipalSeriesJacquet.l4Done_holds]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.l4 : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.l4_type _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.l4_proof

theorem L.PatchedFamilies.Ord.Line.Partner.principalSeriesEigenspaceNeZero_proof : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.principalSeriesEigenspaceNeZero_holds _) := by
  chain% [
    ArtinGalois.ParahoricJacquetModule.principalSeriesEigenspaceNeZero_holds₂]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.principalSeriesEigenspaceNeZero₂ : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.principalSeriesEigenspaceNeZero_holds _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.principalSeriesEigenspaceNeZero_proof

theorem L.PatchedFamilies.Ord.Line.Partner.invertiblePartIsoJacquet_proof : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.invertiblePartIsoJacquet_holds _) := by
  chain% [
    ArtinGalois.ParahoricJacquetModule.parahoricEigenspaceFinite_holds, ArtinGalois.ParahoricJacquetModule.invertiblePartIsoJacquetOfAdmissible_holds, ArtinGalois.ParahoricJacquetModule.jacAdm_holds]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.invertiblePartIsoJacquet₂ : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.invertiblePartIsoJacquet_holds _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.invertiblePartIsoJacquet_proof

theorem L.PatchedFamilies.Ord.Line.Partner.twistedLocalIntegrality_proof : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.twistedLocalIntegrality_holds _) := by
  chain% [
    ArtinSoluble.X.Clozel.frN, ArtinSoluble.X.F3.harmonicCochain_flath_isomorphism, ArtinSoluble.X.F3.harmonic_compactSupport_pairing, ArtinGalois.HarmonicCochainModel.classMapClausesForAll_holds,
    ArtinGalois.HarmonicCochainModel.classMapOfSphericalEigenAnyLevel_holds, ArtinGalois.HarmonicCochainModel.eigenclassHarmonicOfParts_holds, ArtinGalois.HarmonicCochainModel.harmonicSurjectiveOfParts_holds, ArtinGalois.HarmonicCochainModel.lowDegreeHarmonicVanishing_holds,
    ArtinGalois.HarmonicCochainModel.c3stab_holds, ArtinGalois.HarmonicCochainModel.harmonicDegreeOfParts_holds, ArtinGalois.HarmonicCochainModel.inflationComparison_holds, ArtinGalois.HarmonicCochainModel.core2Of3_holds,
    ArtinGalois.HarmonicCochainModel.cptEigRep_holds, ArtinGalois.HarmonicCochainModel.cptRepOf_holds, ArtinGalois.HarmonicCochainModel.eigX3_holds, ArtinGalois.HarmonicCochainModel.levConjH_holds,
    ArtinGalois.HarmonicCochainModel.nonEisM_holds, ArtinGalois.HarmonicCochainModel.harmonicCochain_eigenvectors_holds, ArtinGalois.HarmonicCochainModel.wtZero2_holds, ArtinGalois.HarmonicCochainModel.modelPart_finiteDimensional_holds,
    ArtinGalois.CuspidalCohomologyInputs.coefficientModuleIsAlgebraic_holds, ArtinGalois.CuspidalCohomologyInputs.regularAlgebraicModelOfHasWeight_holds, ArtinGalois.CuspidalCohomologyInputs.cuspidal_eigensystem_not_sum, ArtinGalois.CuspidalCohomologyInputs.cuspidalCohomologyInputsAll_holds,
    ArtinGalois.CuspidalOccurrence.burnsideSubalgebraEqTop_holds, ArtinGalois.CuspidalOccurrence.fixLocX_holds, ArtinGalois.CuspidalOccurrence.fixLoc_holds, ArtinGalois.CuspidalOccurrence.fixVec_holds,
    ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds, ArtinGalois.CuspidalOccurrence.levConj_holds, ArtinGalois.CuspidalOccurrence.locEx_holds, ArtinGalois.CuspidalOccurrence.locIrr_holds,
    ArtinGalois.CuspidalOccurrence.occurrenceOfLevelConjugation_holds, ArtinGalois.CuspidalOccurrence.occurrenceInLowestDegreeOfSome_holds, ArtinGalois.CuspidalOccurrence.cuspidalDescriptionOfOccurrence_holds, ArtinGalois.CuspidalOccurrence.sphLine_holds,
    ArtinGalois.CuspidalOccurrence.cuspFormWeightCompatibility_holds, ArtinGalois.CuspidalOccurrence.wtConv_holds, ArtinGalois.Fam.Intg.latFin_holds, ArtinGalois.Fam.centralCharacterIntegral_holds,
    ArtinGalois.Fam.eigenvalueIntegralOfLattice_holds, ArtinGalois.Fam.twistedIntegralityOfIntegrality_holds, ArtinGalois.Fam.integralityOfCentralAndEigenvalue_holds, ArtinGalois.ArchimedeanStandardDatum.psiN_holds,
    ArtinGalois.ArchimedeanStandardDatum.wignerLemmaHarmonicForms_holds, ArtinGaloisProofs.c1.modelExistsIntegralLevel_of_wtZero2]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.twistedLocalIntegrality₂ : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.twistedLocalIntegrality_holds _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.twistedLocalIntegrality_proof

theorem L.PatchedFamilies.Ord.Line.Partner.gk_dual_holds_aux : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.gelfandKazhdanDuality_holds _) := by
  chain% [
    ArtinGalois.Fam.gKDual_holds]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.gk_dual_holds : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.gelfandKazhdanDuality_holds _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.gk_dual_holds_aux

theorem L.PatchedFamilies.Ord.Line.Partner.genIn_proof : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genIn_type _) := by
  chain% [
    ArtinGalois.F3G.genLoc_holds, ArtinGalois.F3G.genOf_holds, ArtinGalois.F3G.genTwist_holds, ArtinGalois.F3G.psiW_holds,
    ArtinGalois.F3G.selfDual_holds, ArtinGalois.GlobalWhittakerIntegral.cuspI_holds, ArtinGalois.GlobalWhittakerIntegral.eqOf_holds, ArtinGalois.GlobalWhittakerIntegral.fourier_uniqueness_holds,
    ArtinGalois.GlobalWhittakerIntegral.adelicQuotientIntegralBasics_holds, ArtinGalois.GlobalWhittakerIntegral.linI_holds, ArtinGalois.GlobalWhittakerIntegral.whittakerNeZeroOfFourierUniqueness_holds, ArtinGalois.GlobalWhittakerIntegral.nonDeg_holds,
    ArtinGalois.GlobalWhittakerIntegral.shearI_holds, ArtinGaloisProofs.GlobalWhittakerFunctional.glob_of]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genIn : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genIn_type _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genIn_proof

theorem L.PatchedFamilies.Ord.Line.Partner.genTw_proof : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genTw_type _) := by
  chain% [
    ArtinGalois.Fam.genTw_holds]
theorem _root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genTw : type_of% (@_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genTw_type _) := @_root_.ArtinSoluble.L.PatchedFamilies.Ord.Line.Partner.genTw_proof

end ArtinSoluble
