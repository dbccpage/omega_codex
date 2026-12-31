import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.UnramifiedCharacterCounts
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.ImaginaryQuadraticFields
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.AlmostEverywhereTempered
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.CyclicPatching
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.NonUnitarySums
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.HeckeCharacterAction
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TensorProductBaseCase
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowers
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PointCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.CycleEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.MonomialObjects
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StabilizerField
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.InductionConfiguration
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.DescentFrobeniusTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.MonomialOrbits
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.BaseFieldChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.AlmostEverywhereMatching
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PairOfPlaces
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
section
namespace SolubleTowers.M
open UnitaryConverseTheorem.SolubleBaseChangeInduction
theorem O : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh
theorem I : AutomorphicTensorProduct.In := O.core.gl
theorem hx : TotallyRealFunctoriality.MbX := ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general O.mb
theorem hB : ArchimedeanWhittakerTheory.R.BlockParameterFunctionalEquation := TotallyRealFunctoriality.archB_of O.ab
theorem t4f : TensorProductLocalParameters.T4f := CMBaseChange.t4F O.core O.tt2
theorem t4i : TensorProductLocalParameters.T4i := O.op4.op1.t4i
theorem infO : WeakBaseChangeInfinitesimalCharacter := inf' I hx hB O.op4.ac
theorem tU : TemperedCyclicDescent := temperedCyclicDescent_of_temperedIffHalfIntegral (up' I hx hB O.op4.ac) infO tpInf
theorem tB : TemperedFromInduction := temperedFromInduction_of_halfIntegral (CMBaseChange.ramanujan_almost_all_rank_le_five O.core) t4i tpInf
theorem automorphic_induction_statement_holds : AIo := ai' I hx hB O.op4.ac
theorem bco : BaseChangeOfAutomorphicInduction := bc' I hx hB O.op4.ac
theorem core : Core := core' I hx hB O.op4.ac (AutomorphicTensorProduct.finalT1 O.core) (CMBaseChange.ramanujan_almost_all_rank_le_five O.core) t4f t4i
theorem qe : SplitImaginaryQuadraticExists₂ := splitImaginaryQuadraticExists_of_artinReciprocity xH Sh.xG art twF cmp
theorem arthur_clozel_induction_baseChange : ComplexCyclicInductionAndBaseChange := aCo (temperedOverAdmissible_of_descent_of_induction fieldX tpInf infO tU tB automorphic_induction_statement_holds bco locEx) automorphic_induction_statement_holds bco twF
theorem ac : CyclicInductionAndBaseChange := aC arthur_clozel_induction_baseChange qe cmp twF
theorem tpall : TemperedAtSphericalPlaces₂ := tpAll fieldX tpInf infO tU tB automorphic_induction_statement_holds bco locEx t4f t4i I twF
theorem nonUnitaryLifts_holds : NonUnitaryIsobaricCyclicTransfer := nonunitary_sums_cyclic_lifts I (wXa I) (wXb I)
theorem infinitesimalCharArtin_holds : CyclicTransferInfinitesimalCharacters := infA I infO arthur_clozel_induction_baseChange qe cmp twF
theorem infta : InfCharTensorAdmissible := infTa I (infTc I (TotallyRealFunctoriality.archimedean_input_of_extended_form hx) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds) infO arthur_clozel_induction_baseChange qe cmp twF
theorem bct : BCt := bCt I nonUnitaryLifts_holds ac infinitesimalCharArtin_holds twF
theorem assembled_auxiliary_statement : TPc := tPc I LocalLanglandsCorrespondence.Top.tensor.2 (step1 I algebraicTwistSeparation_holds (mark xH Sh.xG art twF cmp) (splitC I) ac nonUnitaryLifts_holds)
  (aux2 xH Sh.xG art twF cmp) bct cmp twF (splitSMO I)
theorem tpt : TensorProductsOverTowers := tPt I assembled_auxiliary_statement qe cmp twF arthur_clozel_induction_baseChange nonUnitaryLifts_holds
theorem tpu : TPu := tPu I assembled_auxiliary_statement tpt
theorem c4 : C4g := c4g I (wXt I)
end SolubleTowers.M
end
section
open NumberField
theorem CyclicBaseChange.t4A : ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K], SolubleTowers.Adm K → ∀ π : AutomorphicRepresentationsGL.UC K, CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π :=
  fun K _ ad π ae => CyclicBaseChange.TemperedWeakLiftSoluble.sol SolubleTowers.M.O.op4.op3.supercuspidalCorrespondenceExists_holds (TotallyRealFunctoriality.smf SolubleTowers.M.I) UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf π
    (CyclicBaseChange.TemperedWeakLiftSoluble.core SolubleTowers.M.I UnitaryConverseTheorem.SolubleBaseChangeInduction.fieldX UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf SolubleTowers.M.infO SolubleTowers.M.tU SolubleTowers.M.tB SolubleTowers.M.automorphic_induction_statement_holds SolubleTowers.M.bco UnitaryConverseTheorem.SolubleBaseChangeInduction.locEx
      SolubleTowers.M.t4f SolubleTowers.M.t4i K ad (TotallyRealFunctoriality.ofUnitaryCusp π) π.2.2 ae)
end
section
namespace SolubleTowers.M
theorem mA : MtA := Sh.mtA I
theorem mB : MtB := Sh.mtB I
theorem v1 : VirtualIrreducibleCuspidal := Sh.virtualIrreducibleCuspidal_holds I
theorem xU : ExU := Sh.exU I LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
theorem vg : VAg := vAg mA
theorem rf : Ref := ref I monI xU (wXb I) art mtE
theorem first_auxiliary_transfer_holds : AxB := axB Sh.xG eig mA
theorem second_auxiliary_transfer_holds : AxI := axI monI ac mA mB v1 vg twF
theorem kp : Kap := kap Sh.xG twF mtE
theorem upp : Up := up I twF cmp bct ac mA mB v1 vg monI
theorem solubleStepInduction_holds : SolubleStepInductionAllDegrees := pAll first_auxiliary_transfer_holds second_auxiliary_transfer_holds (axE I monI ac mA eig twF art rf second_auxiliary_transfer_holds) (axP monI xU (wXb I) mtE)
  (axT I mA ac twF tpu (wXb I) (wXt I) xU eig monI equalOrbitSums_holds mtE rf first_auxiliary_transfer_holds) (l6 eig) (l7 eig) (l8 eig) (l9 eig) (m9 rf mtE monI)
  (m10 rf mtE monI kp upp) (m11 Sh.rtG eig monI xU kp upp mtE twF rf) (m12 eig tpu mA monI vg mtE) (m4 mono vg v1 art mA) twF
theorem strongArtinTotallyComplex_holds : StrongArtinTotallyComplex := strongArtinTotallyComplex_of solubleStepInduction_holds vg mA
theorem strongArtinTower_holds : StrongArtinTower := strongArtinTower_of I strongArtinTotallyComplex_holds qe ac nonUnitaryLifts_holds cmp twF mA mB xU mtE eig art vg
theorem strongArtinTotallyReal_holds : StrongArtinSolubleTotallyReal := strongArtinTotallyReal_of_weakInduction strongArtinTower_holds (brQ eig monI vg) O.aiW mB vg v1
theorem inf00 : ArtinInfinityTypeOfMatching := infinitesimalChar_zero_of_baseChange I bct twF mA mB O.bcW (TotallyRealFunctoriality.real_place_restriction hx ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms O.aiW O.op4.op3.reI')
end SolubleTowers.M
end
