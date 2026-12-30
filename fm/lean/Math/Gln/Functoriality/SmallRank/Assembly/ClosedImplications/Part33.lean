import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part05
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part06
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part07
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part11
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part16
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part17
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part18
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part19
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part20
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part29
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part31
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part32
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DerivedPatching
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.lift8 (hV : MiddleDegreeVanishing.Van) : ModularityOverCMFields.ModularityLiftingOnePlaceBound := (FurtherClosedImplications.LocalGlobalAtP₂.lift6 hGA1 hCRe htwistedSpectral) ((FurtherClosedImplications.VH.degreeShiftingUniform_of_vanishing hGA1 htwistedSpectral) hV)
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.localGlobal_at_p_of_vanishing (hV : MiddleDegreeVanishing.Van) : ModularityOverCMFields.LGp := (FurtherClosedImplications.LocalGlobalAtP₂.localGlobal_at_p_of_degreeShifting hGA1 htwistedSpectral) ((FurtherClosedImplications.VH.degreeShiftingUniform_of_vanishing hGA1 htwistedSpectral) hV)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.lift08 (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (hV : MiddleDegreeVanishing.Van) : ModularityOverCMFields.Lift := (FurtherClosedImplications.LocalGlobalAtP₂.lift0 hGA1 hCRe htwistedSpectral) ho ((FurtherClosedImplications.VH.degreeShiftingUniform_of_vanishing hGA1 htwistedSpectral) hV)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.galF8 (hV : MiddleDegreeVanishing.Van) (hr : ModularityOverCMFields.Q.ResidualHypothesesHold) : Q.WeightZeroCrystallineGaloisRep := (FurtherClosedImplications.LocalGlobalAtP₂.galF6 hGA1 hCRe htwistedSpectral) ((FurtherClosedImplications.VH.degreeShiftingUniform_of_vanishing hGA1 htwistedSpectral) hV) hr
end DerivedPatching
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocalGlobalTorsion.FinalU
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.AttachedRepresentations.FinalU.coreU : T.RankTwoFactorUnramified := T.rankTwoFactorUnramified_of_galoisFamilyExists T.coefficient_extension_holds T.sep_holds₂ T.splitting_statement_holds T.surjectiveOfResidualTraceNe_holds₂
  (T.galoisFamilyExistsUnramified_of_ext_of_cft_of_galW T.coefficient_extension_holds T.cft_holds (FurtherClosedImplications.GaloisRepImplications.Top.galW hGA1 htwistedSpectral)) (T.admExU_of_chr T.chebotarev_degree_one_places_holds) T.cft_holds
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.AttachedRepresentations.FinalU.pieceU : T.PieceU := T.pieceU_of (FurtherClosedImplications.AttachedRepresentations.FinalU.coreU hGA1 htwistedSpectral) (T.galoisFamilyExistsUnramified_of_ext_of_cft_of_galW T.coefficient_extension_holds T.cft_holds (FurtherClosedImplications.GaloisRepImplications.Top.galW hGA1 htwistedSpectral)) (T.admExU_of_chr T.chebotarev_degree_one_places_holds)
  T.quoOf_holds (T.tWof_of_quoOf T.quoOf_holds) T.ihOf2_holds T.fLtU_holds T.fontaineLaffailleUntwistCover_holds T.localTwistCharacterCrystalline_holds (FurtherClosedImplications.AttachedRepresentations.T.galois_eigenvector_statement_holds hGA1 htwistedSpectral) (FurtherClosedImplications.AttachedRepresentations.T.galoisInertiaSeparatedBlocks_main hGA1 htwistedSpectral) (FurtherClosedImplications.Crystallinity₂.crW hGA1 hCRe htwistedSpectral) T.cft_holds
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.AttachedRepresentations.FinalU.main2U : Main2U := T.main2U_of T.glueU_holds (FurtherClosedImplications.AttachedRepresentations.FinalU.pieceU hGA1 hCRe htwistedSpectral)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.AttachedRepresentations.FinalU.th2U (hds : DegreeShiftingUniformUnramified) : DerivedPatching.U.WeightZeroLiftingTheorem := U.localGlobalCompatibility_of_degreeShifting (FurtherClosedImplications.AttachedRepresentations.FinalU.main2U hGA1 hCRe htwistedSpectral) hds (ModularityOverCMFields.resOfU ModularityOverCMFields.imIrr)
end LocalGlobalTorsion.FinalU
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace MiddleDegreeVanishing
include hGA1 htwistedSpectral in
open _root_.ArithmeticGroupCohomology in
theorem _root_.FurtherClosedImplications.VanishingConsequences.midU3_of_van (hV : Van) : LocallySymmetricDeRham.MiddleDegreeUnitary3 :=
  LocallySymmetricDeRham.midU3_fin BaseChangeAndInduction.Main.glob (diesOverFiniteFieldOfVanishing_holds hV genNe) devChi levDesc baseChU_holds (FurtherClosedImplications.AuxiliaryImplications.chr_holds hGA1 htwistedSpectral) (LocallySymmetricDeRham.s6abs_of diesLift) steinF steinDv
    (strDies l4) (transpU locStr locComm actMk locGlob) topBd topSt geoU' shapiroLemma_holds topFin
end MiddleDegreeVanishing
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding SiegelStratumEmbedding₂ RunEx2 PGLCohomologyFinite PGLLevelDescent siegelStratumEmbedding_of_embedding parabolicLocalCoordinates_of_residueMap blocksU psiEx2 fsEx stablePlaceSetExists_holds lrgSplit runEx2_of shapeEx_of opsEx'_of subEx_of
  satAlg pglDescent_of_levelDescent degreeShiftingUniform_of
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.VanishingConsequences.VH.degreeShifting_unramified_of_vanishing (hV : Van) : LocalGlobalTorsion.DegreeShiftingUniformUnramified :=
  degreeShiftingUniformUnramified_of (MiddleDegreeVanishing.UnramifiedPieceExistence.pieceEx_of runEx2_unr ((FurtherClosedImplications.VanishingConsequences.midU3_of_van hGA1 htwistedSpectral) hV) localHeckeRingExists_holds lrgSplit resMap) levelCoefficientDescent_holds siegelSystemExists_holds finiteAndVanishingAboveDim_holds
    (chevalleySplitModuli_of_chebotarev (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) (psiEx2 resMap (nrmGl resMap) (tauEx resMap)) lamEx lrgSplit (fsEx resMap)
    (stablePlaceSetExists_of_global_norm (nrmGl resMap))
end VH
end MiddleDegreeVanishing
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocallySymmetricDeRham
include hGA1 in
theorem _root_.FurtherClosedImplications.AuxiliaryImplications.a2outP_of (h : ArchimedeanTorusAlgebraicCharacters) : A2outP := a2outPOf_holds ((FurtherClosedImplications.AuxiliaryImplications.inTwo_of hGA1) archCoch_holds)
  (eis3Of_holds calc_holds h ctF_holds GLTwoDatum.torusHeckeOnInvariantForms_holds GLTwoDatum.algH_holds cusp2_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2) harmonicStatementGL2_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.AuxiliaryImplications.classToCuspFormWithoutTemperedness_of (h : ArchimedeanTorusAlgebraicCharacters) : ClassToCuspFormWithoutTemperedness := classToCuspFormWithoutTemperedOfInputs_holds ((FurtherClosedImplications.AuxiliaryImplications.a2outP_of hGA1) h) UnitaryTraceFormula.galoisAlgebraicCharacter_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 UnitaryTraceFormula.localTraceProperties_holds
end LocallySymmetricDeRham
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocallySymmetricDeRham
include hGA1 in
theorem _root_.FurtherClosedImplications.AuxiliaryImplications.classToCuspFormWithoutTemperedness_holds : ClassToCuspFormWithoutTemperedness := (FurtherClosedImplications.AuxiliaryImplications.classToCuspFormWithoutTemperedness_of hGA1) archH_holds
end LocallySymmetricDeRham
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DerivedPatching
variable (hV : MiddleDegreeVanishing.Van)
include hV
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.liftV : ModularityOverCMFields.Lift := (FurtherClosedImplications.LocalGlobalAtP₂.lift08 hGA1 hCRe htwistedSpectral) (FurtherClosedImplications.AuxiliaryImplications.classToCuspFormWithoutTemperedness_holds hGA1) hV
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.lift1UV : ModularityOverCMFields.Lift1U := (FurtherClosedImplications.LocalGlobalAtP₂.lift1U hGA1) ((FurtherClosedImplications.AttachedRepresentations.FinalU.th2U hGA1 hCRe htwistedSpectral) ((FurtherClosedImplications.VanishingConsequences.VH.degreeShifting_unramified_of_vanishing hGA1 htwistedSpectral) hV))
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.lift0UV : ModularityOverCMFields.Lift0U := (FurtherClosedImplications.LocalGlobalAtP₂.lift0U hGA1) (FurtherClosedImplications.AuxiliaryImplications.classToCuspFormWithoutTemperedness_holds hGA1) ((FurtherClosedImplications.AttachedRepresentations.FinalU.th2U hGA1 hCRe htwistedSpectral) ((FurtherClosedImplications.VanishingConsequences.VH.degreeShifting_unramified_of_vanishing hGA1 htwistedSpectral) hV))
include hGA1 htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.congruences_all_degrees_holds : ModularityOverCMFields.U.CgAllD := (FurtherClosedImplications.LocalGlobalAtP₂.cgAllD hGA1 htwistedSpectral) ((FurtherClosedImplications.VanishingConsequences.VH.degreeShifting_unramified_of_vanishing hGA1 htwistedSpectral) hV)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.galoisRep_rank_two_holds : Q.WeightZeroCrystallineGaloisRep := (FurtherClosedImplications.LocalGlobalAtP₂.galF8 hGA1 hCRe htwistedSpectral) hV (ModularityOverCMFields.Q.residualHypotheses_of_imageIrreducible ModularityOverCMFields.imIrr)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.LocalGlobalAtP₂.allV : ModularityOverCMFields.ModularityLiftingOnePlaceBound ∧ ModularityOverCMFields.LGp ∧ ModularityOverCMFields.Lift ∧ ModularityOverCMFields.Lift1U ∧ ModularityOverCMFields.Lift0U ∧ ModularityOverCMFields.U.CgAllD ∧ ModularityOverCMFields.Q.GaloisRepOverBaseField :=
  ⟨(FurtherClosedImplications.LocalGlobalAtP₂.lift8 hGA1 hCRe htwistedSpectral) hV, (FurtherClosedImplications.LocalGlobalAtP₂.localGlobal_at_p_of_vanishing hGA1 htwistedSpectral) hV, (FurtherClosedImplications.LocalGlobalAtP₂.liftV hGA1 hCRe htwistedSpectral) hV, (FurtherClosedImplications.LocalGlobalAtP₂.lift1UV hGA1 hCRe htwistedSpectral) hV, (FurtherClosedImplications.LocalGlobalAtP₂.lift0UV hGA1 hCRe htwistedSpectral) hV, (FurtherClosedImplications.LocalGlobalAtP₂.congruences_all_degrees_holds hGA1 htwistedSpectral) hV, Q.galois_representation_base_field ((FurtherClosedImplications.LocalGlobalAtP₂.galoisRep_rank_two_holds hGA1 hCRe htwistedSpectral) hV)⟩
end DerivedPatching
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.fontaineMazur_of_vanishing (v : MiddleDegreeVanishing.Van) : WithoutGenericity.FontaineMazurCrystallineCMSplit ∧ FontaineMazurWithoutRamanujan ∧ ModularityLiftingWithoutRamanujan ∧ CrystallineAutomorphyCMField.Main ∧ OrdinaryModularityCMField.Main ∧ (U.FontaineLaffailleInertialCharsUnram → WithoutGenericity.FontaineMazurGL2CMUnramified) := by
  obtain ⟨h, g, s, -, u, w, -⟩ := (FurtherClosedImplications.LocalGlobalAtP₂.allV hGA1 hCRe htwistedSpectral) v
  have f := (FurtherClosedImplications.PotentialModularityResults.U.fontaineMazur_of_lifting hGA1 hCoh) h g s u w
  exact ⟨f.1, (FurtherClosedImplications.PotentialModularityResults.U.fontaineMazur_of_lifting_of_localGlobal hGA1 hCoh) h g s u w, (FurtherClosedImplications.PotentialModularityResults.U.modLift0 hGA1) s, f.2.1, f.2.2, (FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurGL2CMUnramified_of_lifting hGA1 hCoh) h g u w⟩
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.freeOfVan (v : MiddleDegreeVanishing.Van) : FontaineMazurOrdinaryCMNoGenericity ∧ ModularityLiftingOrdinaryNoGenericity ∧ WeightZeroGaloisRepCM ∧ (U.FontaineLaffailleInertialCharsUnram → WithoutGenericity.FontaineMazurCrystallineCMNoGenericity) := by
  obtain ⟨h, g, s, -, u, w, f⟩ := (FurtherClosedImplications.LocalGlobalAtP₂.allV hGA1 hCRe htwistedSpectral) v
  have t := U.torElOf TotallyRealModularity.inertia_preserves_SL2_holds
  obtain ⟨a, b, c⟩ := (U.freeOf RamanujanSelberg.up).2 (U.genFreeOf t TotallyRealModularity.mdlEx)
  exact ⟨a ((FurtherClosedImplications.PotentialModularityResults.U.fontaineMazur_of_lifting_of_localGlobal hGA1 hCoh) h g s u w), b ((FurtherClosedImplications.PotentialModularityResults.U.modLift0 hGA1) s), c ((FurtherClosedImplications.PotentialModularityResults.galCMOf hGA1) f),
    fun x => (U.freeOf RamanujanSelberg.up).1 (U.genAutoOf t) ((FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurUnram_of_lifting hGA1 hCoh) False h g (U.liftOf.2.2.2 u) w x)⟩
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.surfOfVan (v : MiddleDegreeVanishing.Van) : PotentialRMSurfaceModularity ∧ AbelianSurfaceModularityStatement.Main ∧ DerivedPatching.CompatibleSystemModularity.RankTwoCompatibleSystemModularityCM := by
  obtain ⟨h, g, s, -, u, w, -⟩ := (FurtherClosedImplications.LocalGlobalAtP₂.allV hGA1 hCRe htwistedSpectral) v
  have f := S.surfOf (S.deltaOf (S.gl2KOf S.ordinaryFullOrReducible_holds S.muO S.membersPotentiallyAbelian_holds
    (S.full_ordinary_modular_reduction RamanujanSelberg.up ((FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurCrystalline_of_lifting hGA1 hCoh) h g s u w) (U.genAutoOf (U.torElOf TotallyRealModularity.inertia_preserves_SL2_holds)) TotallyRealModularity.FontaineLaffaille.ordBox) AbelianSurfaceModularity.pac)
    AbelianSurfaceModularity.endomorphismActionPieces_holds AbelianSurfaceModularity.ordinaryDistinguishedPrimes_holds AbelianSurfaceModularity.ord (FurtherClosedImplications.ModularInductionTensor.L.pa hGA1) (AbelianSurfaceModularity.pord AbelianSurfaceModularity.endomorphismActionPieces_holds) AbelianSurfaceModularity.pac (FurtherClosedImplications.ModularInductionTensor.modularSumInduction_holds₂ hGA1)) (FurtherClosedImplications.ModularInductionTensor.i4T hGA1 hCoh hSBg) AbelianSurfaceModularity.ok2 AbelianSurfaceModularity.endomorphismActionPieces_holds AbelianSurfaceModularity.L.sys AbelianSurfaceModularity.L.nilpotentGivesRealProjector_holds
  exact ⟨f, S.abelianSurfaceModularity_of_surf f, DerivedPatching.sysOf' ((FurtherClosedImplications.PotentialModularityResults.U.fontaineMazur_of_lifting hGA1 hCoh) h g s u w).1⟩
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.surfLOfVan (v : MiddleDegreeVanishing.Van) : PotentialRMSurfaceLFunction := by
  obtain ⟨h, g, s, -, u, w, -⟩ := (FurtherClosedImplications.LocalGlobalAtP₂.allV hGA1 hCRe htwistedSpectral) v
  exact S.surfLOf (S.deltacOf (S.gl2Type_modular_cmField_variant_reduction S.ordinaryFullOrReducible_holds S.muO S.membersPotentiallyAbelian_holds
    (S.full_ordinary_modular_variant_reduction RamanujanSelberg.up ((FurtherClosedImplications.PotentialModularityResults.U.fontaineMazurCrystalline_of_lifting hGA1 hCoh) h g s u w) (U.genAutoOf (U.torElOf TotallyRealModularity.inertia_preserves_SL2_holds)) TotallyRealModularity.FontaineLaffaille.ordBox) AbelianSurfaceModularity.pac)
    AbelianSurfaceModularity.endomorphismActionPieces_holds AbelianSurfaceModularity.ordinaryDistinguishedPrimes_holds AbelianSurfaceModularity.ord (FurtherClosedImplications.ModularInductionTensor.L.pacc hGA1) (AbelianSurfaceModularity.pord AbelianSurfaceModularity.endomorphismActionPieces_holds) AbelianSurfaceModularity.pac (FurtherClosedImplications.ModularInductionTensor.modularSumInductionExact_holds hGA1))
    ((FurtherClosedImplications.ModularInductionTensor.L.i4c hGA1) 0 (AbelianSurfaceModularity.fontaineMazur_ordinary_exact_zero ((FurtherClosedImplications.ModularInductionTensor.fontaineMazurOrdinary_of_shape hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.fontaineMazur_ordinary_unramified hGA1 hCoh hSBg) TotallyRealModularity.shapeO TotallyRealModularity.FontaineLaffaille.ordBox))) AbelianSurfaceModularity.ok2 AbelianSurfaceModularity.endomorphismActionPieces_holds AbelianSurfaceModularity.L.sys AbelianSurfaceModularity.L.nilpotentGivesRealProjector_holds AbelianSurfaceModularity.ent
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.PotentialModularityResults.endsOfVan (v : MiddleDegreeVanishing.Van) : Ends := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := (FurtherClosedImplications.PotentialModularityResults.main_results_of_degreeShifting hGA1 hCoh hCRe htwistedSpectral) ((FurtherClosedImplications.VH.degreeShiftingUniform_of_vanishing hGA1 htwistedSpectral) v)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := (FurtherClosedImplications.PotentialModularityResults.fontaineMazur_of_vanishing hGA1 hCoh hCRe htwistedSpectral) v
  obtain ⟨c1, c2, c3, c4⟩ := (FurtherClosedImplications.PotentialModularityResults.freeOfVan hGA1 hCoh hCRe htwistedSpectral) v
  obtain ⟨d1, d2, d3⟩ := (FurtherClosedImplications.PotentialModularityResults.surfOfVan hGA1 hCoh hSBg hCRe htwistedSpectral) v
  exact ⟨a1, a2, a4, a5, a6, a7, b3, c2, a8, c3, b2, c1, b1, b6 DerivedPatching.boxFlU, c4 DerivedPatching.boxFlU, d3, d1, (FurtherClosedImplications.PotentialModularityResults.surfLOfVan hGA1 hCoh hSBg hCRe htwistedSpectral) v, a3, b5, b4, d2⟩
end ModularityOverCMFields
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.hasseWeilConductorAwaySix_of_epsilonExponents (h1 : EpsilonExponentSemistable) (h2 : EpsilonExponentPotMultiplicative) (h3 : EpsilonExponentPotGood) : HasseWeilConductorAwaySix :=
  hasseWeilConductorAssembly_holds (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsA hGA1) (FurtherClosedImplications.ModularityImplications.locZ hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.locM hGA1 hCoh hSBg) cc gm goodModelTransport_holds RamanujanSelberg.tr RamanujanSelberg.mod (ModusPonensForm.ConditionalMainTheorem.parU hGA1) (ClosedImplications.FirstModularityImplications.modE hGA1) h1 h2 h3
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
noncomputable section
namespace TotallyRealModularity
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.epsilonExponentPotGood_of₂ (h : TateModuleLocalGlobalCompatibility) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (fa : TotallyRealFieldWithFrobeniusPower)
    (tg : EllipticTateModule.T.TateModuleGoodReduction) (br : EllipticTateModule.T.MinimalModelComparison) : EpsilonExponentPotGood :=
  (FurtherClosedImplications.ModularityImplications.ExponentAuxiliary.exp_of hGA1) h S mf C sm pu fa PadicAlgClValuationRing.tateModuleExistence_holds₂ tg br PotGoodIrreducibleCase.epsilonIrreducibleRankTwo_holds
end TotallyRealModularity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.epsilonExponentSemistable_holds : EpsilonExponentSemistable := epsilonExponentSemistable_of_tateModuleGoodReduction (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ RamanujanSelberg.unramifiedParameterRestriction_holds (ModusPonensForm.ConditionalMainTheorem.parU hGA1) totallyRealFieldWithFrobeniusPower_holds mulZ (FurtherClosedImplications.ClosedPatchingImplications.Top.stU hGA1 hSBg)
  MoretBaillyTheory.bigImageChebotarev_holds oddOrderPrimesChebotarev_holds EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.epsilonExponentPotMultiplicative_holds : EpsilonExponentPotMultiplicative := epsilonExponentPotMultiplicative_of (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ RamanujanSelberg.unramifiedParameterRestriction_holds (ModusPonensForm.ConditionalMainTheorem.parU hGA1) totallyRealFieldWithFrobeniusPower_holds (FurtherClosedImplications.ClosedPatchingImplications.Top.stU hGA1 hSBg)
  MoretBaillyTheory.bigImageChebotarev_holds oddOrderPrimesChebotarev_holds EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.epsilonExponentPotGood_holds : EpsilonExponentPotGood := (FurtherClosedImplications.ModularityImplications.epsilonExponentPotGood_of₂ hGA1) (FurtherClosedImplications.ModularityImplications.auxiliaryCompatibilityDatum hGA1 hCoh hSBg) (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1) (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (ModusPonensForm.main_theorem_of_hypothesis hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (ModusPonensForm.ConditionalMainTheorem.parU hGA1) totallyRealFieldWithFrobeniusPower_holds EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.hasseWeilConductorAwaySix_holds₂ : HasseWeilConductorAwaySix := (FurtherClosedImplications.ModularityImplications.hasseWeilConductorAwaySix_of_epsilonExponents hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsilonExponentSemistable_holds hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsilonExponentPotMultiplicative_holds hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.epsilonExponentPotGood_holds hGA1 hCoh hSBg)
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp UC Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und fd)
open AutomorphyLifting.E (IsAttachedHalfExponent hp)
open AutomorphyLifting.E.HalfExponentBaseChange (sq tF isAttachedHalfExponent_iff baseChange_iff_isAttachedHalfExponent)
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.DescentFromCMFields
open PrimeCyclicDescent G CyclicDescentNormLemmas
variable {l : ℕ} [Fact l.Prime] {k K : Fld} [NumberField k] [NumberField K]
end TotallyRealModularity.DescentFromCMFields
namespace TotallyRealModularity.G
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.solWOf : SolWOf := fun gw ib AC C f T Tb _ _ _ F _ _ _ ι _ _ hh tF tB ss rep un irr m =>
  DescentFromCMFields.attached_descent_soluble gw (CyclicDescentNormLemmas.cyclicPrimeDegreeUnitaryDescent_of_traces ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of hCoh, (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)⟩ AC C f T Tb) ib ι hh tB irr m _ F rfl tF ss rep un
end TotallyRealModularity.G
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.galW : GaloisRepRegularParitiousWeight := galWOf ((FurtherClosedImplications.LF.E.galS hGA1) ((FurtherClosedImplications.LF.E.inp hGA1 hCRe) (FurtherClosedImplications.ModularityImplications.G.spec htwistedSpectral))) centralCharacterAtInfinity_holds existsUnitaryTwistingCharacter_holds (FurtherClosedImplications.ModularityImplications.G.infB' hGA1) ((FurtherClosedImplications.ModularityImplications.G.bcU hGA1) (ModusPonensForm.main_theorem_of_hypothesis hGA1)) twoCharactersRegularWeight_holds BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂
  HilbertGaloisRepresentation.patchG (HilbertGaloisRepresentation.splitCMFieldFamilyExists_holds QuaternionJacquetLanglands.U.exQ)
include hGA1 hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.egW : DisjointCMDescentRegular := disjointCMDescentRegularImplication_holds ⟨(ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl, (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds⟩ (FurtherClosedImplications.ModularityImplications.G.galW hGA1 hCRe htwistedSpectral) (FurtherClosedImplications.ModularityImplications.G.auxiliary_statement_holds hGA1) cuspidalityRegularWeight_holds (FurtherClosedImplications.ModularityImplications.G.infB' hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW
  (ClosedImplications.AutomorphicImplications.T.op hGA1).op4.op3.op2.tensorSymmetricClause_cmField (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl) (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1)
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.solW : SolubleDescentRegularWeight := (FurtherClosedImplications.ModularityImplications.G.solWOf hGA1 hCoh) (FurtherClosedImplications.ModularityImplications.G.galW hGA1 hCRe htwistedSpectral) (FurtherClosedImplications.ModularityImplications.G.infB' hGA1) (ClosedImplications.SO.M.ac hGA1) (ModusPonensForm.main_theorem_of_hypothesis hGA1) (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl) trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.residualPotentialAutomorphy_six : ResidualPotAutomorphyCyclotomicDegree 6 entriesInPrimeField := residual_potential_automorphy_cyclotomic_implication MoretBaillyTheory.twistedModularCurvePoint_holds (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) lgK intersectionSolubleTotallyReal_holds cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds (ClosedImplications.FirstModularityImplications.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.fontaineMazurFiniteInertia_of_residualPotentialAutomorphy (C : ℕ) (Q : ResidualMatrixCondition) (h : 6 ≤ C) (r : ResidualPotentialAutomorphy C Q) : FontaineMazurFiniteInertia C Q :=
  fontaineMazurFiniteInertiaImplication_holds ((FurtherClosedImplications.LF.X.lifting_any_weight_cm_field hGA1 hCRe) (FurtherClosedImplications.ModularityImplications.G.spec htwistedSpectral)) AutomorphyLifting.E.at' lgK (thXOfUnitaryTwistingCharacter_holds existsUnitaryTwistingCharacter_holds) (FurtherClosedImplications.ModularityImplications.G.egW hGA1 hCRe htwistedSpectral) (FurtherClosedImplications.ModularityImplications.G.solW hGA1 hCoh hCRe htwistedSpectral) C Q h r
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.fontaineMazurAnyRamification_of_potential_automorphy (C : ℕ) (Q : ResidualMatrixCondition) (h : 6 ≤ C) (r : ResidualPotAutomorphyCyclotomicDegree C Q) : FontaineMazurAnyRamification Q :=
  fontaineMazurAnyRamificationImplication_holds ((FurtherClosedImplications.LF.X.lifting_monodromy_cm_field hGA1 hCRe) (FurtherClosedImplications.ModularityImplications.G.spec htwistedSpectral)) AutomorphyLifting.E.at' lgK (thXOfUnitaryTwistingCharacter_holds existsUnitaryTwistingCharacter_holds) (FurtherClosedImplications.ModularityImplications.G.egW hGA1 hCRe htwistedSpectral) (FurtherClosedImplications.ModularityImplications.G.solW hGA1 hCoh hCRe htwistedSpectral) C Q h r
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.fontaineMazur_third_statement : FontaineMazurStatements.FontaineMazurGL2FiniteInertia₂ := fontaineMazur_regularWeight_of_finiteInertia ((FurtherClosedImplications.ModularityImplications.G.fontaineMazurFiniteInertia_of_residualPotentialAutomorphy hGA1 hCoh hCRe htwistedSpectral) 6 entriesInPrimeField le_rfl (FurtherClosedImplications.ModularityImplications.G.residualPotentialAutomorphy_six₂ hGA1 hCoh hSBg)) RamanujanSelberg.up
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.fontaineMazur_fourth_statement : FontaineMazurStatements.FontaineMazurGL2LargePrime := fontaineMazur_any_ramification_of_primeField ((FurtherClosedImplications.ModularityImplications.G.fontaineMazurAnyRamification_of_potential_automorphy hGA1 hCoh hCRe htwistedSpectral) 6 entriesInPrimeField le_rfl (FurtherClosedImplications.ModularityImplications.G.residualPotentialAutomorphy_six hGA1 hCoh hSBg)) RamanujanSelberg.up
end TotallyRealModularity.G
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.D
include hGA1 hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.D.residualPotentialAutomorphy_finiteField_cyclotomicIndex : G.ResidualPotAutomorphyCyclotomicDegree 24 G.cT := top2Of DworkFamily.G.fam₂ existsCoprimeModulusOfOrder_holds TotallyRealModularity.D.mon dworkFibreDeterminant_holds (curveTracelessFrobenius_implication MoretBaillyTheory.moretBaillyTotallyReal_holds dworkFibreDeterminant_holds) (wtOf DworkFamily.Z.stk)
  ((FurtherClosedImplications.ModularityImplications.D.seedOf hGA1) DworkFamily.Z.stk (ModusPonensForm.main_theorem_of_hypothesis hGA1) cc) (prime_switch_implication (FurtherClosedImplications.ModularityImplications.galGL hGA1 hSBg) (residual_automorphy_implication (ClosedImplications.FirstModularityImplications.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) qCh BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂))
  (liftingStepReduction_holds (FurtherClosedImplications.ModularityImplications.lift1 hGA1 hSBg) ((FurtherClosedImplications.ModularityImplications.iwahoriLevelBaseChange_of hGA1) (ClosedImplications.AutomorphicImplications.tb0 hGA1)) splitAbsorbingFieldTower_holds RankTwoModularityLifting.uni) G.lgK G.intersectionSolubleTotallyReal_holds chebotarevDegreeOne_holds
end TotallyRealModularity.D
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.fontaineMazur_finite_inertia_any_residue_field : FontaineMazurStatements.FontaineMazurGL2FiniteInertia := fontaineMazur_finite_inertia_any_residue_field_of ((FurtherClosedImplications.ModularityImplications.G.fontaineMazurFiniteInertia_of_residualPotentialAutomorphy hGA1 hCoh hCRe htwistedSpectral) 24 cT (by norm_num) (FurtherClosedImplications.ModularityImplications.D.residualPotentialAutomorphy_finiteField hGA1 hSBg)) RamanujanSelberg.up
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.G.fontaineMazur_any_ramification_any_residue_field : FontaineMazurStatements.FontaineMazurGL2AnyRamification := fontaineMazur_any_ramification_any_residue_field_of ((FurtherClosedImplications.ModularityImplications.G.fontaineMazurAnyRamification_of_potential_automorphy hGA1 hCoh hCRe htwistedSpectral) 24 cT (by norm_num) (FurtherClosedImplications.ModularityImplications.D.residualPotentialAutomorphy_finiteField_cyclotomicIndex hGA1 hSBg)) RamanujanSelberg.up
end TotallyRealModularity.G
end
