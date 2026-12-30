import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part03
set_option linter.unusedSectionVars false
section
namespace QuaternionJacquetLanglands
theorem _root_.BundledImplications.L.BundledTotallyRealBaseChange.totallyRealBaseChangeCuspidal_of_bundle (hG : _root_.BundledImplications.A2) : WeightTwoTotallyRealBaseChangeCuspidal :=
  (BundledImplications.L.BundledTotallyRealBaseChange.baseChange_totallyReal_of_inputs hG) BaseChangeAndInduction.Main.glob ⟨(BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hG), BundledImplications.K.tensorProduct_hypotheses_of hG, LocalLanglandsCorrespondence.galA, LocalLanglandsCorrespondence.galB LocalLanglandsCorrespondence.galA⟩ (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.recT (BundledImplications.L.BundledAutomorphicImplications.tb0 hG)
end QuaternionJacquetLanglands
end
section
namespace QuaternionJacquetLanglands.U
theorem _root_.BundledImplications.L.BundledTotallyRealBaseChange.U.totallyRealBaseChangeCuspidal_of_bundle_restated (hG : _root_.BundledImplications.A2) : WeightTwoTotallyRealBaseChangeCuspidal := (BundledImplications.L.BundledTotallyRealBaseChange.totallyRealBaseChangeCuspidal_of_bundle hG)
end QuaternionJacquetLanglands.U
end
section
namespace HilbertGaloisRepresentation.A.M
open CyclicBaseChange.T in
theorem _root_.BundledImplications.L.BundledAuxiliaryAscent.A.M.locT (hG : _root_.BundledImplications.A2) : SplitPlaceLocalDictionary := HilbertGaloisRepresentation.A.splitPlaceLocalDictionary_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.recS (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.recT QuaternionJacquetLanglands.U.quaternion_fixed_vector_globalization QuaternionJacquetLanglands.U.uRes
open CyclicBaseChange.T in
theorem _root_.BundledImplications.L.BundledAuxiliaryAscent.A.M.inT (hG : _root_.BundledImplications.A2) : InT := HilbertGaloisRepresentation.A.inT (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.recS (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.recT QuaternionJacquetLanglands.U.quaternion_fixed_vector_globalization QuaternionJacquetLanglands.U.uRes
open CyclicBaseChange.T in
theorem _root_.BundledImplications.L.BundledAuxiliaryAscent.A.M.upT (hG : _root_.BundledImplications.A2) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) : UpT := HilbertGaloisRepresentation.A.upT (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.X2' (BundledImplications.L.BundledTotallyRealBaseChange.U.totallyRealBaseChangeCuspidal_of_bundle_restated hG) ji QuaternionJacquetLanglands.U.ss QuaternionJacquetLanglands.U.uRes QuaternionJacquetLanglands.U.quaternion_fixed_vector_globalization
theorem _root_.BundledImplications.L.BundledAuxiliaryAscent.A.M.key (hG : _root_.BundledImplications.A2) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) (h : GaloisRepSupercuspidalPlace) : Key := HilbertGaloisRepresentation.A.key QuaternionJacquetLanglands.U.uRes (g0 h) (BundledImplications.L.BundledAuxiliaryAscent.A.M.locT hG) aeS fld ((BundledImplications.L.BundledAuxiliaryAscent.A.M.upT hG) ji)
theorem _root_.BundledImplications.L.BundledAuxiliaryAscent.A.M.galU (hG : _root_.BundledImplications.A2) (gj : QuaternionJacquetLanglands.QuaternionToGL2Transfer) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) (h : GaloisRepSupercuspidalPlace) : UnitaryGaloisCompatibilityAwayFromL := HilbertGaloisRepresentation.A.galoisRep_unitary_of_split_inert_dictionaries gj (g0 h) (BundledImplications.L.BundledAuxiliaryAscent.A.M.locT hG) (BundledImplications.L.BundledAuxiliaryAscent.A.M.inT hG) ((BundledImplications.L.BundledAuxiliaryAscent.A.M.key hG) ji h)
end HilbertGaloisRepresentation.A.M
end
section
namespace QuaternionJacquetLanglands
theorem _root_.BundledImplications.L.BundledTotallyRealBaseChange.gj (hG : _root_.BundledImplications.A2) : QuaternionToGL2Transfer := Z.gjG (BundledImplications.K.CohomologicalTemperedness.mainCoh hG)
theorem _root_.BundledImplications.L.BundledTotallyRealBaseChange.ji (hG : _root_.BundledImplications.A2) : GL2ToQuaternionTransfer := Z.jiG (BundledImplications.K.CohomologicalTemperedness.mainCoh hG)
end QuaternionJacquetLanglands
end
section
namespace TotallyRealModularity
theorem _root_.BundledImplications.L.BundledModularity.lift2_of_count (hG : _root_.BundledImplications.A2) (h : HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace) (h' : HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : Lift2 :=
  RankTwoModularityLifting.lift2 ⟨(BundledImplications.L.BundledTotallyRealBaseChange.gj hG), (BundledImplications.L.BundledTotallyRealBaseChange.ji hG), HilbertGaloisRepresentation.A.M.auxiliaryStatements_hold, HilbertGaloisRepresentation.A.M.notDet, (BundledImplications.L.BundledAuxiliaryAscent.A.M.galU hG) (BundledImplications.L.BundledTotallyRealBaseChange.gj hG) (BundledImplications.L.BundledTotallyRealBaseChange.ji hG) h, HilbertGaloisRepresentation.A.M.crisU h'⟩
end TotallyRealModularity
end
section
namespace TotallyRealModularity
theorem _root_.BundledImplications.L.BundledModularity.lift2 (hG : _root_.BundledImplications.A2) (hS : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : Lift2 := (BundledImplications.L.BundledModularity.lift2_of_count hG) hS.1 hS.2
theorem _root_.BundledImplications.L.BundledModularity.main (hG : _root_.BundledImplications.A2) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (hS : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : Main := (BundledImplications.L.BundledModularity.main_of hG hC) (BundledImplications.L.BundledModularity.lift2 hG hS)
theorem _root_.BundledImplications.L.BundledModularity.satoTateCM (hG : _root_.BundledImplications.A2) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (hS : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : SatoTateNonCMTotallyReal := (BundledImplications.L.BundledModularity.satoTateCM_lift hG hC) (BundledImplications.L.BundledModularity.lift2 hG hS)
theorem _root_.BundledImplications.L.BundledModularity.realJInvariant_of_galoisReps_of_bundle (hG : _root_.BundledImplications.A2) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (hS : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : RealJModularityAwayFrom0And1728 := (BundledImplications.L.BundledModularity.realJInvariant_of_lifting_of_bundle hG hC) (BundledImplications.L.BundledModularity.lift2 hG hS)
theorem _root_.BundledImplications.L.BundledModularity.genus2 (hG : _root_.BundledImplications.A2) (hC : _root_.UnitarySimilitudeShimura.HasCoh) (hS : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) : ReciprocalGenusTwoModularity := (BundledImplications.L.BundledModularity.genus2_of hG hC) (BundledImplications.L.BundledModularity.lift2 hG hS)
end TotallyRealModularity
end
section
namespace SolubleTowers.M
open UnitaryConverseTheorem.SolubleBaseChangeInduction
theorem _root_.BundledImplications.L.SO.M.O (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.Open := (BundledImplications.K.LL.LocalLanglandsResults.op hG)
theorem _root_.BundledImplications.L.SO.M.I (hG : _root_.BundledImplications.A2) : AutomorphicTensorProduct.In := (BundledImplications.L.SO.M.O hG).core.gl
theorem _root_.BundledImplications.L.SO.M.hx (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.MbX := ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general (BundledImplications.L.SO.M.O hG).mb
theorem _root_.BundledImplications.L.SO.M.hB (hG : _root_.BundledImplications.A2) : ArchimedeanWhittakerTheory.R.BlockParameterFunctionalEquation := TotallyRealFunctoriality.archB_of (BundledImplications.L.SO.M.O hG).ab
theorem _root_.BundledImplications.L.SO.M.t4f (hG : _root_.BundledImplications.A2) : TensorProductLocalParameters.T4f := CMBaseChange.t4F (BundledImplications.L.SO.M.O hG).core (BundledImplications.L.SO.M.O hG).tt2
theorem _root_.BundledImplications.L.SO.M.t4i (hG : _root_.BundledImplications.A2) : TensorProductLocalParameters.T4i := (BundledImplications.L.SO.M.O hG).op4.op1.t4i
theorem _root_.BundledImplications.L.SO.M.infO (hG : _root_.BundledImplications.A2) : WeakBaseChangeInfinitesimalCharacter := inf' (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.hx hG) (BundledImplications.L.SO.M.hB hG) (BundledImplications.L.SO.M.O hG).op4.ac
theorem _root_.BundledImplications.L.SO.M.tU (hG : _root_.BundledImplications.A2) : TemperedCyclicDescent := temperedCyclicDescent_of_temperedIffHalfIntegral (up' (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.hx hG) (BundledImplications.L.SO.M.hB hG) (BundledImplications.L.SO.M.O hG).op4.ac) (BundledImplications.L.SO.M.infO hG) tpInf
theorem _root_.BundledImplications.L.SO.M.tB (hG : _root_.BundledImplications.A2) : TemperedFromInduction := temperedFromInduction_of_halfIntegral (CMBaseChange.ramanujan_almost_all_rank_le_five (BundledImplications.L.SO.M.O hG).core) (BundledImplications.L.SO.M.t4i hG) tpInf
theorem _root_.BundledImplications.L.SO.M.automorphic_induction_of_bundled_hypothesis (hG : _root_.BundledImplications.A2) : AIo := ai' (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.hx hG) (BundledImplications.L.SO.M.hB hG) (BundledImplications.L.SO.M.O hG).op4.ac
theorem _root_.BundledImplications.L.SO.M.bco (hG : _root_.BundledImplications.A2) : BaseChangeOfAutomorphicInduction := bc' (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.hx hG) (BundledImplications.L.SO.M.hB hG) (BundledImplications.L.SO.M.O hG).op4.ac
theorem _root_.BundledImplications.L.SO.M.core (hG : _root_.BundledImplications.A2) : Core := core' (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.hx hG) (BundledImplications.L.SO.M.hB hG) (BundledImplications.L.SO.M.O hG).op4.ac (AutomorphicTensorProduct.finalT1 (BundledImplications.L.SO.M.O hG).core) (CMBaseChange.ramanujan_almost_all_rank_le_five (BundledImplications.L.SO.M.O hG).core) (BundledImplications.L.SO.M.t4f hG) (BundledImplications.L.SO.M.t4i hG)
theorem _root_.BundledImplications.L.SO.M.arthur_clozel_induction_baseChange (hG : _root_.BundledImplications.A2) : ComplexCyclicInductionAndBaseChange := aCo (temperedOverAdmissible_of_descent_of_induction fieldX tpInf (BundledImplications.L.SO.M.infO hG) (BundledImplications.L.SO.M.tU hG) (BundledImplications.L.SO.M.tB hG) (BundledImplications.L.SO.M.automorphic_induction_of_bundled_hypothesis hG) (BundledImplications.L.SO.M.bco hG) locEx) (BundledImplications.L.SO.M.automorphic_induction_of_bundled_hypothesis hG) (BundledImplications.L.SO.M.bco hG) twF
theorem _root_.BundledImplications.L.SO.M.ac (hG : _root_.BundledImplications.A2) : CyclicInductionAndBaseChange := aC (BundledImplications.L.SO.M.arthur_clozel_induction_baseChange hG) qe cmp twF
theorem _root_.BundledImplications.L.SO.M.tpall (hG : _root_.BundledImplications.A2) : TemperedAtSphericalPlaces₂ := tpAll fieldX tpInf (BundledImplications.L.SO.M.infO hG) (BundledImplications.L.SO.M.tU hG) (BundledImplications.L.SO.M.tB hG) (BundledImplications.L.SO.M.automorphic_induction_of_bundled_hypothesis hG) (BundledImplications.L.SO.M.bco hG) locEx (BundledImplications.L.SO.M.t4f hG) (BundledImplications.L.SO.M.t4i hG) (BundledImplications.L.SO.M.I hG) twF
theorem _root_.BundledImplications.L.SO.M.nonunitary_of_bundle (hG : _root_.BundledImplications.A2) : NonUnitaryIsobaricCyclicTransfer := nonunitary_sums_cyclic_lifts (BundledImplications.L.SO.M.I hG) (wXa (BundledImplications.L.SO.M.I hG)) (wXb (BundledImplications.L.SO.M.I hG))
theorem _root_.BundledImplications.L.SO.M.auxiliary_statement_of_bundle (hG : _root_.BundledImplications.A2) : CyclicTransferInfinitesimalCharacters := infA (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.infO hG) (BundledImplications.L.SO.M.arthur_clozel_induction_baseChange hG) qe cmp twF
theorem _root_.BundledImplications.L.SO.M.infta (hG : _root_.BundledImplications.A2) : InfCharTensorAdmissible := infTa (BundledImplications.L.SO.M.I hG) (infTc (BundledImplications.L.SO.M.I hG) (TotallyRealFunctoriality.archimedean_input_of_extended_form (BundledImplications.L.SO.M.hx hG)) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds) (BundledImplications.L.SO.M.infO hG) (BundledImplications.L.SO.M.arthur_clozel_induction_baseChange hG) qe cmp twF
theorem _root_.BundledImplications.L.SO.M.bct (hG : _root_.BundledImplications.A2) : BCt := bCt (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.nonunitary_of_bundle hG) (BundledImplications.L.SO.M.ac hG) (BundledImplications.L.SO.M.auxiliary_statement_of_bundle hG) twF
theorem _root_.BundledImplications.L.SO.M.assembled_auxiliary_statement (hG : _root_.BundledImplications.A2) : TPc := tPc (BundledImplications.L.SO.M.I hG) (BundledImplications.K.LL.LocalLanglandsResults.tensor hG).2 (step1 (BundledImplications.L.SO.M.I hG) algebraicTwistSeparation_holds (mark xH Sh.xG art twF cmp) (splitC (BundledImplications.L.SO.M.I hG)) (BundledImplications.L.SO.M.ac hG) (BundledImplications.L.SO.M.nonunitary_of_bundle hG))
  (aux2 xH Sh.xG art twF cmp) (BundledImplications.L.SO.M.bct hG) cmp twF (splitSMO (BundledImplications.L.SO.M.I hG))
theorem _root_.BundledImplications.L.SO.M.tpt (hG : _root_.BundledImplications.A2) : TensorProductsOverTowers := tPt (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.assembled_auxiliary_statement hG) qe cmp twF (BundledImplications.L.SO.M.arthur_clozel_induction_baseChange hG) (BundledImplications.L.SO.M.nonunitary_of_bundle hG)
theorem _root_.BundledImplications.L.SO.M.tpu (hG : _root_.BundledImplications.A2) : TPu := tPu (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.assembled_auxiliary_statement hG) (BundledImplications.L.SO.M.tpt hG)
theorem _root_.BundledImplications.L.SO.M.c4 (hG : _root_.BundledImplications.A2) : C4g := c4g (BundledImplications.L.SO.M.I hG) (wXt (BundledImplications.L.SO.M.I hG))
end SolubleTowers.M
end
section
namespace SolubleTowers.M
theorem _root_.BundledImplications.L.SO.M.mA (hG : _root_.BundledImplications.A2) : MtA := Sh.mtA (BundledImplications.L.SO.M.I hG)
theorem _root_.BundledImplications.L.SO.M.mB (hG : _root_.BundledImplications.A2) : MtB := Sh.mtB (BundledImplications.L.SO.M.I hG)
theorem _root_.BundledImplications.L.SO.M.v1 (hG : _root_.BundledImplications.A2) : VirtualIrreducibleCuspidal := Sh.virtualIrreducibleCuspidal_holds (BundledImplications.L.SO.M.I hG)
theorem _root_.BundledImplications.L.SO.M.xU (hG : _root_.BundledImplications.A2) : ExU := Sh.exU (BundledImplications.L.SO.M.I hG) (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hG)
theorem _root_.BundledImplications.L.SO.M.vg (hG : _root_.BundledImplications.A2) : VAg := vAg (BundledImplications.L.SO.M.mA hG)
theorem _root_.BundledImplications.L.SO.M.rf (hG : _root_.BundledImplications.A2) : Ref := ref (BundledImplications.L.SO.M.I hG) monI (BundledImplications.L.SO.M.xU hG) (wXb (BundledImplications.L.SO.M.I hG)) art mtE
theorem _root_.BundledImplications.L.SO.M.second_consequence_of_bundled_hypothesis (hG : _root_.BundledImplications.A2) : AxB := axB Sh.xG eig (BundledImplications.L.SO.M.mA hG)
theorem _root_.BundledImplications.L.SO.M.third_consequence_of_bundled_hypothesis (hG : _root_.BundledImplications.A2) : AxI := axI monI (BundledImplications.L.SO.M.ac hG) (BundledImplications.L.SO.M.mA hG) (BundledImplications.L.SO.M.mB hG) (BundledImplications.L.SO.M.v1 hG) (BundledImplications.L.SO.M.vg hG) twF
theorem _root_.BundledImplications.L.SO.M.upp (hG : _root_.BundledImplications.A2) : Up := up (BundledImplications.L.SO.M.I hG) twF cmp (BundledImplications.L.SO.M.bct hG) (BundledImplications.L.SO.M.ac hG) (BundledImplications.L.SO.M.mA hG) (BundledImplications.L.SO.M.mB hG) (BundledImplications.L.SO.M.v1 hG) (BundledImplications.L.SO.M.vg hG) monI
theorem _root_.BundledImplications.L.SO.M.inductive_statement_forall_of_bundle (hG : _root_.BundledImplications.A2) : SolubleStepInductionAllDegrees := pAll (BundledImplications.L.SO.M.second_consequence_of_bundled_hypothesis hG) (BundledImplications.L.SO.M.third_consequence_of_bundled_hypothesis hG) (axE (BundledImplications.L.SO.M.I hG) monI (BundledImplications.L.SO.M.ac hG) (BundledImplications.L.SO.M.mA hG) eig twF art (BundledImplications.L.SO.M.rf hG) (BundledImplications.L.SO.M.third_consequence_of_bundled_hypothesis hG)) (axP monI (BundledImplications.L.SO.M.xU hG) (wXb (BundledImplications.L.SO.M.I hG)) mtE)
  (axT (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.mA hG) (BundledImplications.L.SO.M.ac hG) twF (BundledImplications.L.SO.M.tpu hG) (wXb (BundledImplications.L.SO.M.I hG)) (wXt (BundledImplications.L.SO.M.I hG)) (BundledImplications.L.SO.M.xU hG) eig monI equalOrbitSums_holds mtE (BundledImplications.L.SO.M.rf hG) (BundledImplications.L.SO.M.second_consequence_of_bundled_hypothesis hG)) (l6 eig) (l7 eig) (l8 eig) (l9 eig) (m9 (BundledImplications.L.SO.M.rf hG) mtE monI)
  (m10 (BundledImplications.L.SO.M.rf hG) mtE monI kp (BundledImplications.L.SO.M.upp hG)) (m11 Sh.rtG eig monI (BundledImplications.L.SO.M.xU hG) kp (BundledImplications.L.SO.M.upp hG) mtE twF (BundledImplications.L.SO.M.rf hG)) (m12 eig (BundledImplications.L.SO.M.tpu hG) (BundledImplications.L.SO.M.mA hG) monI (BundledImplications.L.SO.M.vg hG) mtE) (m4 mono (BundledImplications.L.SO.M.vg hG) (BundledImplications.L.SO.M.v1 hG) art (BundledImplications.L.SO.M.mA hG)) twF
theorem _root_.BundledImplications.L.SO.M.artin_auxiliary_of_bundle (hG : _root_.BundledImplications.A2) : StrongArtinTotallyComplex := strongArtinTotallyComplex_of (BundledImplications.L.SO.M.inductive_statement_forall_of_bundle hG) (BundledImplications.L.SO.M.vg hG) (BundledImplications.L.SO.M.mA hG)
theorem _root_.BundledImplications.L.SO.M.artin_statement_of_bundle (hG : _root_.BundledImplications.A2) : StrongArtinTower := strongArtinTower_of (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.artin_auxiliary_of_bundle hG) qe (BundledImplications.L.SO.M.ac hG) (BundledImplications.L.SO.M.nonunitary_of_bundle hG) cmp twF (BundledImplications.L.SO.M.mA hG) (BundledImplications.L.SO.M.mB hG) (BundledImplications.L.SO.M.xU hG) mtE eig art (BundledImplications.L.SO.M.vg hG)
theorem _root_.BundledImplications.L.SO.M.inf00 (hG : _root_.BundledImplications.A2) : ArtinInfinityTypeOfMatching := infinitesimalChar_zero_of_baseChange (BundledImplications.L.SO.M.I hG) (BundledImplications.L.SO.M.bct hG) twF (BundledImplications.L.SO.M.mA hG) (BundledImplications.L.SO.M.mB hG) (BundledImplications.L.SO.M.O hG).bcW (TotallyRealFunctoriality.real_place_restriction (BundledImplications.L.SO.M.hx hG) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms (BundledImplications.L.SO.M.O hG).aiW (BundledImplications.L.SO.M.O hG).op4.op3.reI')
end SolubleTowers.M
end
section
namespace SolubleTowers
open M
theorem _root_.BundledImplications.L.SO.M.ab (hG : _root_.BundledImplications.A2) : ContragredientTransport := contragredientTransport_of_hypotheses automorphicTransferInputs_holds (BundledImplications.L.SO.M.xU hG) (lFac (BundledImplications.L.SO.M.I hG) (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hG)) (BundledImplications.L.SO.M.mA hG) mtE (BundledImplications.K.AuxiliaryResults.intL hG) ArtinSatoTate.frobeniusContragredientCompat₂ (ArtinSatoTate.nonTriv ArtinSatoTate.openKer (ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds)) ArtinSatoTate.openKer
  ArtinSatoTate.roots ArtinSatoTate.hol (ArtinSatoTate.indep ArtinSatoTate.profiniteHilbertTheory_holds)
theorem _root_.BundledImplications.L.SO.towers (hG : _root_.BundledImplications.A2) : Towers := fun F K _ _ _ _ _ _ h =>
  ⟨e3 (BundledImplications.L.SO.M.I hG) automorphicTransferInputs_holds (modelsInAlgClosure_of_towers twF) (plD (BundledImplications.L.SO.M.I hG)) twF (BundledImplications.L.SO.M.tpt hG) (BundledImplications.L.SO.M.tpall hG) (wXt (BundledImplications.L.SO.M.I hG)) (BundledImplications.L.SO.M.infta hG) F K h, e4 (BundledImplications.L.SO.M.I hG) automorphicTransferInputs_holds (modelsInAlgClosure_of_towers twF) (plD (BundledImplications.L.SO.M.I hG)) twF (BundledImplications.L.SO.M.tpu hG) (BundledImplications.L.SO.M.c4 hG) (BundledImplications.L.SO.M.core hG) (BundledImplications.L.SO.M.infta hG) F K h,
    e5 (BundledImplications.L.SO.M.ab hG) (modelsInAlgClosure_of_towers twF) (BundledImplications.L.SO.M.artin_statement_of_bundle hG) (BundledImplications.L.SO.M.v1 hG) (BundledImplications.L.SO.M.vg hG) (BundledImplications.L.SO.M.inf00 hG) twF F K h⟩
end SolubleTowers
end
section
open NumberField Filter
namespace CyclicBaseChange
open TotallyRealFunctoriality (ofUnitaryCusp)
namespace Top
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.o3 (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.FunctorialityHypotheses := (BundledImplications.K.LL.LocalLanglandsResults.op hG).op4.op3
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.o2 (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.FunctorialityClauseHypotheses := (BundledImplications.L.BundledAutomorphicImplications.Top.o3 hG).op2
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.inn (hG : _root_.BundledImplications.A2) : AutomorphicTensorProduct.In := (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).core.gl
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.hy (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.TemperednessDescent.Hy := ⟨(BundledImplications.L.BundledAutomorphicImplications.Top.inn hG), (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).sch, TotallyRealFunctoriality.v4, (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).toOp1.bcN, (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).smF, TotallyRealFunctoriality.inf4 (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG) (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).mb, CMBaseChange.t4F (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).core (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).tt2, (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).t4i, RankinSelbergTheory.Main.ms⟩
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.sh0 (hG : _root_.BundledImplications.A2) : ExtremalShiftBound := CyclicBaseChange.sh0 (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.sym (hG : _root_.BundledImplications.A2) : Sym := CyclicBaseChange.symS (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.sh (hG : _root_.BundledImplications.A2) : Sh := CyclicBaseChange.sh (BundledImplications.L.BundledAutomorphicImplications.Top.sh0 hG) (BundledImplications.L.BundledAutomorphicImplications.Top.sym hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.delT (hG : _root_.BundledImplications.A2) : ExponentBelowHalfExists := CyclicBaseChange.delT (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.pow (hG : _root_.BundledImplications.A2) : Pow := CyclicBaseChange.pow (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.tGx (hG : _root_.BundledImplications.A2) : TGx := CyclicBaseChange.tGx (BundledImplications.K.LL.LocalLanglandsResults.tensor hG).1 (BundledImplications.K.LL.LocalLanglandsResults.tensor hG).2
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.invF (hG : _root_.BundledImplications.A2) : FiniteExponentInvariance := CyclicBaseChange.invF (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).sch (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).t3F
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.invI (hG : _root_.BundledImplications.A2) : InfiniteExponentInvariance := CyclicBaseChange.invI (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG) (CMBaseChange.ArchimedeanSeparation.aux_statement_of_cm_statement (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).mb)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.cls (hG : _root_.BundledImplications.A2) : Cls := CyclicBaseChange.cls (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG) (BundledImplications.L.BundledAutomorphicImplications.Top.sym hG) (BundledImplications.L.BundledAutomorphicImplications.Top.sh hG) (BundledImplications.L.BundledAutomorphicImplications.Top.delT hG) (BundledImplications.L.BundledAutomorphicImplications.Top.pow hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.t4S (hG : _root_.BundledImplications.A2) : T4S := CyclicBaseChange.t4S (BundledImplications.L.BundledAutomorphicImplications.Top.hy hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.bdDn (hG : _root_.BundledImplications.A2) : BdDn := CyclicBaseChange.bdDn (BundledImplications.L.BundledAutomorphicImplications.Top.hy hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.pInf (hG : _root_.BundledImplications.A2) : TemperedOfCongruentAtInfinity := CyclicBaseChange.pInf (BundledImplications.L.BundledAutomorphicImplications.Top.hy hG) (BundledImplications.L.BundledAutomorphicImplications.Top.tGx hG) (BundledImplications.L.BundledAutomorphicImplications.Top.cls hG) (BundledImplications.L.BundledAutomorphicImplications.Top.invF hG) (BundledImplications.L.BundledAutomorphicImplications.Top.invI hG) (BundledImplications.L.BundledAutomorphicImplications.Top.t4S hG) (BundledImplications.L.BundledAutomorphicImplications.Top.bdDn hG)
end Top
end CyclicBaseChange
end
section
namespace CyclicBaseChange
namespace Top
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.Top.exponentDictionary_of_bundle (hG : _root_.BundledImplications.A2) : ExponentDictionary := CyclicBaseChange.exponentDictionary_of_supercuspidal (BundledImplications.L.BundledAutomorphicImplications.Top.inn hG) (BundledImplications.L.BundledAutomorphicImplications.Top.o2 hG).sch
end Top
end CyclicBaseChange
end
section
namespace NonSolubleDescent.B
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.O (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.Open := (BundledImplications.K.LL.LocalLanglandsResults.op hG)
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.I (hG : _root_.BundledImplications.A2) : AutomorphicTensorProduct.In := (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).core.gl
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.au (hG : _root_.BundledImplications.A2) : AuA := auA (BundledImplications.L.BundledAuxiliaryAutomorphy.B.I hG)
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.ia (hG : _root_.BundledImplications.A2) : ClassFunctionEmbeddingProperties := inA fsA fsR (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) ag fl
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.ins (hG : _root_.BundledImplications.A2) : Inst := inst (BundledImplications.L.BundledAuxiliaryAutomorphy.B.ia hG) (inB fsA fsR fi (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) fl (BundledImplications.L.BundledAuxiliaryAutomorphy.B.ia hG) (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).aiW (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).bcW) (inC exE fsA fi (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) fl (BundledImplications.L.BundledAuxiliaryAutomorphy.B.ia hG) BaseChangeAndInduction.Main.poleX (BundledImplications.L.BundledAuxiliaryAutomorphy.B.I hG).smo)
  (inD fsA fsR fi (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) fl (BundledImplications.L.BundledAuxiliaryAutomorphy.B.ia hG) (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).aiW (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).bcW)
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.fib (hG : _root_.BundledImplications.A2) : CuspFormFibres := cuspFormFibres_holds A.fib bas (BundledImplications.L.BundledAuxiliaryAutomorphy.B.ins hG) (modEx fsA) fsA (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) fl
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.rd (hG : _root_.BundledImplications.A2) (hT : TwistedTraceFormulaCriterion) : Red := red hT (BundledImplications.L.BundledAuxiliaryAutomorphy.B.I hG) (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).bcW (BundledImplications.L.BundledAuxiliaryAutomorphy.B.O hG).op4.op3.X2' (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hG) LocalLanglandsCorrespondence.M.rs LocalLanglandsCorrespondence.M.rf LocalLanglandsCorrespondence.galA
  LocalLanglandsCorrespondence.M.is (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) hCj
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.B.desc (hG : _root_.BundledImplications.A2) (hT : TwistedTraceFormulaCriterion) : CuspFormDescent₂ := cuspFormDescent_holds A.desc A.crc (BundledImplications.L.BundledAuxiliaryAutomorphy.B.ins hG) (inR (hilbertNinetyDichotomy_of_extC (SolubleTowers.extC SolubleTowers.extA)) ((BundledImplications.L.BundledAuxiliaryAutomorphy.B.rd hG) hT) fsA fsR (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) hCj fl (BundledImplications.L.BundledAuxiliaryAutomorphy.B.I hG) (BundledImplications.L.BundledAuxiliaryAutomorphy.B.I hG).smo)
  (modEx fsA) invariantCharNormTimesFiniteOrder_holds fsA fsR (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hG) ag hCj fl
end NonSolubleDescent.B
end
section
namespace NonSolubleDescent
namespace C
open B
theorem _root_.BundledImplications.L.BundledAuxiliaryAutomorphy.C.tf (hG : _root_.BundledImplications.A2) : TwistedTraceFormulaCriterion := twistedTraceFormulaCriterion_of_inputs simpleTwistedTraceFormula_holds admissibleLeftTranslate_holds (geometricSideVanishes_of_inputs gV gA1 (gT (rT (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) determinantMultiplierProperties_holds) determinantMultiplierProperties_holds) determinantMultiplierProperties_holds (intertwinerPreservesCuspSpace_of_determinantMultiplier determinantMultiplierProperties_holds)
  (separationAwayFromFinitePlaces_of_smo (SimpleTraceFormula.strongMultiplicityOne_of_isobaric₄ (BundledImplications.L.BundledAuxiliaryAutomorphy.B.I hG).smo (BundledImplications.L.BundledAuxiliaryAutomorphy.B.I hG).glob)) (sPX tz bur) (ell BaseChangeAndInduction.Main.localJacquetLanglandsTransfer_holds exD) nZ fact_holds pLC
end C
end NonSolubleDescent
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.modFld : ModularityTotallyRealSubfields := (BundledImplications.L.BundledModularity.modF hGA1) (ClosedImplications.FirstModularityImplications.setup hCoh) (BundledImplications.L.BundledModularity.lift2 hGA1 hSBg)
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.realJInvariantModularity_holds₂ : RealJInvariantModularity := realJInvariantModularityOfInputs_holds gm (BundledImplications.L.BundledModularity.modFld hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.bcX hGA1) trEq' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW tw1 gSpl tw2 totallyRealApproximation_holds qCh (BundledImplications.L.BundledModularity.exS' hGA1)
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.realJAll : RealJModularityCMField := realJAllOf (BundledImplications.L.BundledModularity.realJInvariant_of_galoisReps_of_bundle hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.realJInvariantModularity_holds₂ hGA1 hCoh hSBg) j0 EllipticTateModule.mainCM (EllipticTateModule.UnitaryHeckeCharacterCM.partialLFunction_entire RankinSelbergTheory.Main.part BaseChangeAndInduction.Main.glob)
end TotallyRealModularity
end
