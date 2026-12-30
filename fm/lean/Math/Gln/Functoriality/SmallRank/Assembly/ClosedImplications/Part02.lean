import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace CyclicBaseChange
namespace T
end T
open T
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.automorphic_half_thmB0 : PrimeRankAutomorphicBaseChange := primeRankAutomorphicBaseChange_holds (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl (bcF (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl) (ClosedImplications.AutomorphicImplications.T.inf hGA1) (ClosedImplications.AutomorphicImplications.tb0 hGA1)
end CyclicBaseChange
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.modFld : ModularityTotallyRealSubfields := (ClosedImplications.FirstModularityImplications.modF hGA1) (ClosedImplications.FirstModularityImplications.setup hCoh) (ClosedImplications.FirstModularityImplications.lift2 hGA1 hSBg)
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField
namespace CyclicBaseChange
namespace C
include hGA1 in
theorem _root_.FurtherClosedImplications.FurtherAutomorphicImplications.C.acTC : C.ArthurClozel₂ C.TCx := C.acC ((ClosedImplications.AutomorphicImplications.C.auxiliary_case_of_hypotheses hGA1) C.centralCharacter_aux_statement)
end C
end CyclicBaseChange
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace SolubleTowers.M
open SolubleTowers.N
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.ws : WsA := wsA (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.xw : ExactLiftsAreWeakLifts := exactLiftsAreWeakLifts_holds (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.spt : FamilySpansTotallyComplex := spanT (ClosedImplications.SO.M.I hGA1) art (ClosedImplications.SO.M.artin_auxiliary_of_hypothesis hGA1) xH globL
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.xv : VirtualRealizationExact := xV (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1) (FurtherClosedImplications.SO.M.spt hGA1) (recSp (FurtherClosedImplications.SO.M.Z hGA1))
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.xc : WeakCyclicLiftsExact₂ := xC (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1) (FurtherClosedImplications.SO.M.spt hGA1) (recSp (FurtherClosedImplications.SO.M.Z hGA1)) (ClosedImplications.SO.M.ac hGA1) twF (FurtherClosedImplications.SO.M.ws hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.xt : WeakTensorProductsExact := weak_tensor_products_exact (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1) (FurtherClosedImplications.SO.M.spt hGA1) (recSp (FurtherClosedImplications.SO.M.Z hGA1)) (ClosedImplications.SO.M.tpu hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.forall_statement_of_hypotheses (hV : SolubleTowers.N.Conv) (hV1 : ConverseTheoremRankOne) : ExactLiftsAllDegrees :=
  qAll (allDescentProperties_of_hypotheses (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (FurtherClosedImplications.SO.M.xw hGA1) syA (FurtherClosedImplications.SO.M.xc hGA1) (ClosedImplications.SO.M.ac hGA1) (ClosedImplications.SO.M.mA hGA1) twF) (gDiag (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (FurtherClosedImplications.SO.M.xw hGA1) syA invU (FurtherClosedImplications.SO.M.xc hGA1) (FurtherClosedImplications.SO.M.xt hGA1) (ClosedImplications.SO.M.ac hGA1) twF art) (allFlatSystemBase_of_hypotheses (FurtherClosedImplications.SO.M.ws hGA1) syA art eig monI (ClosedImplications.SO.M.artin_auxiliary_of_hypothesis hGA1) (FurtherClosedImplications.SO.M.xv hGA1))
    (gEx (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) syA art (ClosedImplications.SO.M.second_consequence_of_closed_hypothesis hGA1) twF de cliffU cliffE invU (FurtherClosedImplications.SO.M.xw hGA1) (FurtherClosedImplications.SO.M.xc hGA1)) (gMul (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) syA art de invU) (gP (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) syA)
    (g0' (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (FurtherClosedImplications.SO.M.xw hGA1) syA (FurtherClosedImplications.SO.M.xc hGA1) (ClosedImplications.SO.M.ac hGA1) art (ClosedImplications.SO.M.mA hGA1) twF eig mtE cmp kp (rtU extA) (FurtherClosedImplications.SO.M.xv hGA1) de invU) (gRes (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (FurtherClosedImplications.SO.M.xw hGA1) syA de cliffU (FurtherClosedImplications.SO.M.xc hGA1) art (ClosedImplications.SO.M.ac hGA1) (ClosedImplications.SO.M.mA hGA1) twF)
    (gA (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (FurtherClosedImplications.SO.M.xw hGA1) syA (FurtherClosedImplications.SO.M.xc hGA1) (ClosedImplications.SO.M.ac hGA1) (ClosedImplications.SO.M.auxiliary_statement_of_hypothesis hGA1) (infTc (ClosedImplications.SO.M.I hGA1) (TotallyRealFunctoriality.archimedean_input_of_extended_form (ClosedImplications.SO.M.hx hGA1)) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds) twF art ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms equalOrbitSums_holds hV hV1)
    (gCand (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (FurtherClosedImplications.SO.M.xw hGA1) syA de cliffU (splitC (ClosedImplications.SO.M.I hGA1)) (ClosedImplications.SO.M.ac hGA1) twF art equalOrbitSums_holds) (gT (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (ClosedImplications.SO.M.ac hGA1) twF art) (gPair (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (FurtherClosedImplications.SO.M.xw hGA1) syA (FurtherClosedImplications.SO.M.xc hGA1) (ClosedImplications.SO.M.ac hGA1) art twF cmp) (FurtherClosedImplications.SO.M.xt hGA1) twF cmp (FurtherClosedImplications.SO.M.ws hGA1) syA
end SolubleTowers.M
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace SolubleTowers.N
open SolubleTowers.M SolubleTowers.Cv UnitaryConverseTheorem.SolubleBaseChangeInduction
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.N.closed_unconditional_statement : TpS := tpS fieldX tpInf (ClosedImplications.SO.M.infO hGA1) (ClosedImplications.SO.M.tU hGA1) (ClosedImplications.SO.M.tB hGA1) (ClosedImplications.SO.M.automorphic_induction_of_closed_hypothesis hGA1) (ClosedImplications.SO.M.bco hGA1) locEx (CMBaseChange.ramanujan_almost_all_rank_le_five (ClosedImplications.SO.M.O hGA1).core) (ClosedImplications.SO.M.t4f hGA1) (ClosedImplications.SO.M.t4i hGA1) (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)
variable (W : WsA) (X : ExactLiftsAreWeakLifts) (Y : SyA) (D : DeepEx)
include hGA1 in
include W in
theorem _root_.FurtherClosedImplications.SO.N.globalFunctionalEquationOfPair_holds : GlobalFunctionalEquationOfPair := gFE localFactorInductivity_holds (ClosedImplications.SO.M.hx hGA1) (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) W
include W X Y D
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.N.cvp : CvP := cvP (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) Y D W X (ClosedImplications.SO.M.ac hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.N.conv' : Conv :=
  conv (converseRankGeThree_of_functionalEquation (converseTheoremUnitary_of_simpleSupercuspidal SimpleTraceFormula.simpleSupercuspidal_types (ClosedImplications.SO.M.I hGA1)) ((FurtherClosedImplications.SO.N.cvp hGA1) W X Y D) (cvD (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)) (FurtherClosedImplications.SO.N.closed_unconditional_statement hGA1) ((FurtherClosedImplications.SO.N.globalFunctionalEquationOfPair_holds hGA1) W) (monomialLocalFactor_holds (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)) (supportsToSystems_of_correspondence (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) W) (ClosedImplications.SO.M.O hGA1).op4.ac
      SimpleTraceFormula.simpleSupercuspidal_types twF)
    (converseRankTwo_of_functionalEquation (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) converseTheoremRankTwoUnitary_holds BaseChangeAndInduction.psc ((FurtherClosedImplications.SO.N.cvp hGA1) W X Y D) (cvD (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)) ((FurtherClosedImplications.SO.N.globalFunctionalEquationOfPair_holds hGA1) W) (monomialLocalFactor_holds (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)) (supportsToSystems_of_correspondence (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) W) xH W Y twF)
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.N.conv1A (A : G1A) : ConverseTheoremRankOne := converseRankOne_of_hypotheses (ClosedImplications.SO.M.I hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) A ((FurtherClosedImplications.SO.N.cvp hGA1) W X Y D) ((FurtherClosedImplications.SO.N.globalFunctionalEquationOfPair_holds hGA1) W) W xH twF
end SolubleTowers.N
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace SolubleTowers.M
open SolubleTowers.N
variable (A : SolubleTowers.Cv.G1A)
include A
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.qa : ExactLiftsAllDegrees := (FurtherClosedImplications.SO.M.forall_statement_of_hypotheses hGA1) ((FurtherClosedImplications.SO.N.conv' hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (FurtherClosedImplications.SO.M.xw hGA1) syA de) ((FurtherClosedImplications.SO.N.conv1A hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (FurtherClosedImplications.SO.M.xw hGA1) syA de A)
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.ex : ExactTransferSolubleClosure := endX (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1) (FurtherClosedImplications.SO.M.ws hGA1) syA (wXa (ClosedImplications.SO.M.I hGA1)) qe cmp twF (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hGA1) ((FurtherClosedImplications.SO.M.qa hGA1) A)
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.ew : WeakTransferSolubleClosure := endW (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1) (FurtherClosedImplications.SO.M.ws hGA1) syA (wXa (ClosedImplications.SO.M.I hGA1)) qe cmp twF (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hGA1) ((FurtherClosedImplications.SO.M.qa hGA1) A) (ClosedImplications.SO.M.auxiliary_statement_of_hypothesis hGA1) (ClosedImplications.SO.M.bct hGA1) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.aa : StrongArtinAdmissible := strongArtinAdmissible_holds ((FurtherClosedImplications.SO.M.ew hGA1) A) eig monI (ClosedImplications.SO.M.vg hGA1) (ClosedImplications.SO.M.mA hGA1) (ClosedImplications.SO.M.mB hGA1) (ClosedImplications.SO.M.v1 hGA1) art
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.nn : NonNormal := SolubleTowers.N.nonNormal automorphicTransferInputs_holds (ClosedImplications.SO.M.I hGA1) (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hGA1)) twF ((FurtherClosedImplications.SO.M.ew hGA1) A) ((FurtherClosedImplications.SO.M.aa hGA1) A) (wXa (ClosedImplications.SO.M.I hGA1)) (wXt (ClosedImplications.SO.M.I hGA1)) (ClosedImplications.SO.M.tpall hGA1) (ClosedImplications.SO.M.infta hGA1) (ClosedImplications.SO.M.c4 hGA1) (ClosedImplications.SO.M.core hGA1) (ClosedImplications.SO.M.ab hGA1) (ClosedImplications.SO.M.inf00 hGA1)
end SolubleTowers.M
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace SolubleTowers
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.nonNormal : NonNormal := (FurtherClosedImplications.SO.M.nn hGA1) N.g1A
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.exactLifts : N.ExactTransferSolubleClosure := (FurtherClosedImplications.SO.M.ex hGA1) N.g1A
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.weakLifts : N.WeakTransferSolubleClosure := (FurtherClosedImplications.SO.M.ew hGA1) N.g1A
end SolubleTowers
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace SolubleTowers
open M N
namespace M
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.second_assembled_auxiliary_statement : TPa := tPa (ClosedImplications.SO.M.I hGA1) (tPn (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1) (t3n (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1) (FurtherClosedImplications.SO.M.spt hGA1) (recSp (FurtherClosedImplications.SO.M.Z hGA1)) (ClosedImplications.SO.M.tpu hGA1)) (bCn (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (FurtherClosedImplications.SO.M.xw hGA1) (FurtherClosedImplications.SO.exactLifts hGA1) (FurtherClosedImplications.SO.weakLifts hGA1)) (baseChange_conjugate_members_finite_descents (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (FurtherClosedImplications.SO.M.xw hGA1) (FurtherClosedImplications.SO.exactLifts hGA1) (FurtherClosedImplications.SO.weakLifts hGA1))
  (deep_characters_unramified_at_places xH art) (ClosedImplications.SO.M.assembled_auxiliary_statement hGA1) (FurtherClosedImplications.SO.exactLifts hGA1) (FurtherClosedImplications.SO.M.ws hGA1) syA (wXa (ClosedImplications.SO.M.I hGA1)) twF art) qe cmp twF (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hGA1) (ClosedImplications.SO.M.nonunitary_of_hypothesis hGA1)
end M
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.tensorAll' : TensorAll := tensorAll automorphicTransferInputs_holds (ClosedImplications.SO.M.I hGA1) (modelsInAlgClosure_of_towers twF) (plD (ClosedImplications.SO.M.I hGA1)) twF (FurtherClosedImplications.SO.M.second_assembled_auxiliary_statement hGA1) (ClosedImplications.SO.M.tpall hGA1) (wXt (ClosedImplications.SO.M.I hGA1)) (ClosedImplications.SO.M.infta hGA1)
end SolubleTowers
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace SolubleTowers
open M N
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.temperedAll' : TemperedAll := temperedAll automorphicTransferInputs_holds (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1) (modelsInAlgClosure_of_towers twF) UnitaryConverseTheorem.SolubleBaseChangeInduction.fieldX UnitaryConverseTheorem.SolubleBaseChangeInduction.tpInf (ClosedImplications.SO.M.infO hGA1) (ClosedImplications.SO.M.tU hGA1) (ClosedImplications.SO.M.tB hGA1) (ClosedImplications.SO.M.automorphic_induction_of_closed_hypothesis hGA1) (ClosedImplications.SO.M.bco hGA1) UnitaryConverseTheorem.SolubleBaseChangeInduction.locEx (ClosedImplications.SO.M.t4f hGA1) (ClosedImplications.SO.M.t4i hGA1)
variable (S : OneVariableTwistSeparation)
include S
namespace M
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.mx : ExactTransferTotallyRealCompositum := mixX (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1) (FurtherClosedImplications.SO.M.ws hGA1) syA (wXa (ClosedImplications.SO.M.I hGA1)) qe cmp twF (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hGA1)
  (g86 (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) syA art cmp twF S (finiteDeepCandidates_holds (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (FurtherClosedImplications.SO.M.xw hGA1) syA cliffU (splitC (ClosedImplications.SO.M.I hGA1)) (ClosedImplications.SO.M.ac hGA1) twF art equalOrbitSums_holds (ClosedImplications.SO.M.mA hGA1) (FurtherClosedImplications.SO.M.xc hGA1) (allDescentProperties_of_hypotheses (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.ws hGA1) (FurtherClosedImplications.SO.M.xw hGA1) syA (FurtherClosedImplications.SO.M.xc hGA1) (ClosedImplications.SO.M.ac hGA1) (ClosedImplications.SO.M.mA hGA1) twF) ((FurtherClosedImplications.SO.M.qa hGA1) g1A)) ((FurtherClosedImplications.SO.M.qa hGA1) g1A) de)
  (xCM (FurtherClosedImplications.SO.M.ws hGA1) syA (ClosedImplications.SO.M.O hGA1).aiW (ClosedImplications.SO.M.O hGA1).bcW (ClosedImplications.SO.M.O hGA1).op4.op3.X2') (FurtherClosedImplications.SO.exactLifts hGA1)
end M
namespace M
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.mw : WeakTransferTotallyRealCompositum := mixW (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1) (FurtherClosedImplications.SO.M.ws hGA1) syA qe cmp twF (ClosedImplications.SO.M.arthur_clozel_induction_baseChange hGA1) (ClosedImplications.SO.M.auxiliary_statement_of_hypothesis hGA1) (infTc (ClosedImplications.SO.M.I hGA1) (TotallyRealFunctoriality.archimedean_input_of_extended_form (ClosedImplications.SO.M.hx hGA1)) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds ((FurtherClosedImplications.SO.M.mx hGA1) S)
end M
namespace M
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.mt : MixedTransfers := mixedTransfers automorphicTransferInputs_holds (ClosedImplications.SO.M.I hGA1) (plD (ClosedImplications.SO.M.I hGA1)) ((FurtherClosedImplications.SO.M.mw hGA1) S) (wXa (ClosedImplications.SO.M.I hGA1)) (modelsInAlgClosure_of_towers twF)
end M
namespace M
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.si : StrongInside := strongInside (ClosedImplications.SO.M.ab hGA1) (strongArtinRadical_holds (ClosedImplications.SO.M.I hGA1) twF ((FurtherClosedImplications.SO.M.mw hGA1) S) ((FurtherClosedImplications.SO.M.aa hGA1) g1A) (brQ eig monI (ClosedImplications.SO.M.vg hGA1)) (ClosedImplications.SO.M.mA hGA1) (ClosedImplications.SO.M.mB hGA1) (ClosedImplications.SO.M.vg hGA1) (ClosedImplications.SO.M.v1 hGA1) (ClosedImplications.SO.M.inf00 hGA1)) (modelsInAlgClosure_of_towers twF)
end M
end SolubleTowers
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace SolubleTowers
open M N
namespace M
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.M.s1 : OneVariableTwistSeparation := sep1 (ClosedImplications.SO.M.I hGA1) (FurtherClosedImplications.SO.M.Z hGA1) (FurtherClosedImplications.SO.M.ws hGA1) syA art algebraicTwistSeparation_holds Sh.xG twF (FurtherClosedImplications.SO.exactLifts hGA1) de
end M
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.mixedTransfers' : MixedTransfers := (FurtherClosedImplications.SO.M.mt hGA1) (FurtherClosedImplications.SO.M.s1 hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.strongInside' : StrongInside := (FurtherClosedImplications.SO.M.si hGA1) (FurtherClosedImplications.SO.M.s1 hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.SO.all : BaseChange ∧ Towers ∧ Radical ∧ ArtinInside ∧ DedekindInside ∧ SerreSoluble ∧ NonNormal ∧ TensorAll ∧ MixedTransfers ∧
    StrongInside ∧ TemperedAll :=
  ⟨(ClosedImplications.SO.baseChange hGA1), (ClosedImplications.SO.towers hGA1), (ClosedImplications.SO.radical' hGA1), (ClosedImplications.SO.artinIn hGA1), (ClosedImplications.SO.dedekindIn hGA1), (ClosedImplications.SO.serreSoluble hGA1), (FurtherClosedImplications.SO.nonNormal hGA1), (FurtherClosedImplications.SO.tensorAll' hGA1), (FurtherClosedImplications.SO.mixedTransfers' hGA1), (FurtherClosedImplications.SO.strongInside' hGA1), (FurtherClosedImplications.SO.temperedAll' hGA1)⟩
end SolubleTowers
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.realJInvariantModularity_holds₃ : RealJInvariantModularity := realJInvariantModularityOfInputs_holds gm (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (ClosedImplications.FirstModularityImplications.bcX hGA1) trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW tw1 gSpl tw2 totallyRealApproximation_holds qCh (ClosedImplications.FirstModularityImplications.exS' hGA1)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.realJAll : RealJModularityCMField := realJAllOf (ClosedImplications.FirstModularityImplications.realJInvariant_of_galoisReps hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.realJInvariantModularity_holds₃ hGA1 hCoh hSBg) j0 EllipticTateModule.mainCM (EllipticTateModule.UnitaryHeckeCharacterCM.partialLFunction_entire RankinSelbergTheory.Main.part BaseChangeAndInduction.Main.glob)
end TotallyRealModularity
end
