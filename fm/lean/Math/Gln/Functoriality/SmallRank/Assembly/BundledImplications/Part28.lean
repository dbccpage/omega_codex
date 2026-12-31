import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part06
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part07
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part08
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part19
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part22
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part25
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part27
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.U.fontaineMazurCrystalline_of_lifting₂ (b : Prop) (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : SplitLiftingStep b) (u : UnramifiedLiftingStep₂ b) (w : CgAllD) : FontaineMazurCrystalline₂ b :=
  fontaine_mazur_cm_reduction b ((BundledImplications.L.BundledPotentialModularity.U.potentialModularity_of_potentialModularity hGA1) b (potential_modularity_reduction (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) TotallyRealModularity.chebotarevDegreeOne_holds b u curveC auxiliaryField_exists ((BundledImplications.L.BundledPotentialModularity.modF hGA1 hCoh) h g) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.tmp hGA1) L.quasiUnipotentInertia_holds L.genOf (BundledImplications.L.BundledPotentialModularity.U.bcL' hGA1) (Z.localParameterDetOne_of (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds)
    TotallyRealModularity.inertia_preserves_SL2_holds TotallyRealModularity.FontaineLaffaille.boxFl imIrr)) (BundledImplications.L.BundledPotentialModularity.U.desc hGA1) ((BundledImplications.L.BundledPotentialModularity.U.cgK hGA1) w) ((BundledImplications.L.BundledPotentialModularity.U.modularityLiftingOverBase_of_lift₂ hGA1) b s) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.U.fontaineMazurCrystalline_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : Lift) (u : Lift0U) (w : CgAllD) : FontaineMazurCrystalline₂ False :=
  (BundledImplications.L.BundledPotentialModularity.U.fontaineMazurCrystalline_of_lifting₂ hGA1 hCoh) False h g (liftOf.2.1 s) (liftOf.2.2.2 u) w
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.U.fontaineMazur_of_lifting_of_localGlobal_bundled (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : Lift) (u : Lift0U) (w : CgAllD) : FontaineMazurWithoutRamanujan := tru.2.1 ((BundledImplications.L.BundledPotentialModularity.U.fontaineMazurCrystalline_of_lifting hGA1 hCoh) h g s u w)
include hGA1 in
theorem _root_.BundledImplications.L.BundledPotentialModularity.U.modLift0 (s : Lift) : ModularityLiftingWithoutRamanujan := tru.2.2 ((BundledImplications.L.BundledPotentialModularity.U.modularityLiftingOverBase_of_lift₂ hGA1) False (liftOf.2.1 s))
end ModularityOverCMFields.U
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace ModularityOverCMFields.U
open CyclicBaseChange.T (op)
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.U.fontaineMazur_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (s : Lift) (u : Lift0U) (w : CgAllD) : WithoutGenericity.FontaineMazurCrystallineCMSplit ∧ CrystallineAutomorphyCMField.Main ∧ OrdinaryModularityCMField.Main :=
  have f := (BundledImplications.L.BundledPotentialModularity.U.fontaineMazurCrystalline_of_lifting hGA1 hCoh) h g s u w
  ⟨(fontaine_mazur_transport RamanujanSelberg.up).1 f, crystallineAutomorphy_of_fontaineMazur ((fontaine_mazur_transport RamanujanSelberg.up).1 f), fontaineMazur_automorphy_cmField TotallyRealModularity.FontaineLaffaille.ordBox TotallyRealModularity.mdlEx TotallyRealModularity.lat RamanujanSelberg.tr f⟩
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.U.fontaineMazurUnram_of_lifting (b : Prop) (h : ModularityLiftingOnePlaceBound) (g : LGp) (u : UnramifiedLiftingStep₂ b) (w : CgAllD) (x : FontaineLaffailleInertialCharsUnram) : FontaineMazurUnram b :=
  have S := (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.supercuspidalCorrespondenceExists_holds
  fontaine_mazur_unram_reduction b (potential_modularity_galois_unram_reduction ⟨(BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl, S⟩ b (potential_modularity_unram_reduction (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) TotallyRealModularity.chebotarevDegreeOne_holds b u curveV equalResidueDegreeFieldExists_holds ((BundledImplications.L.BundledPotentialModularity.modF hGA1 hCoh) h g) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.tmp hGA1) L.quasiUnipotentInertia_holds L.genOf (BundledImplications.L.BundledPotentialModularity.U.bcL' hGA1)
      (Z.localParameterDetOne_of S) TotallyRealModularity.inertia_preserves_SL2_holds x imIrr) ModularityAssembly.cusp (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1) TotallyRealModularity.inertia_preserves_SL2_holds imIrr) (BundledImplications.L.BundledPotentialModularity.U.desc hGA1)
    (congruenceCMFieldUnramImplication_holds w (bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl S (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).op4.op3.X2' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.w0 hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.wt hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1)) equalResidueDegreeFieldExists_holds L.genOf L.decomposedGenericPrimeAvoidsFinite_holds
      resU (Z.localParameterDetOne_of S) TotallyRealModularity.inertia_preserves_SL2_holds imIrr)
    (modularity_lifting_unram_reduction b u (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.tmp hGA1) L.quasiUnipotentInertia_holds equalResidueDegreeFieldExists_holds L.genOf (BundledImplications.L.BundledPotentialModularity.U.bcL' hGA1) (Z.localParameterDetOne_of S) L.decomposedGenericPrimeAvoidsFinite_holds ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.potentialModularity_galoisCMField_of hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1)) ((BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.bundled_conditional_consequence hGA1) (BundledImplications.L.BundledPotentialModularity.BundledModularityAssembly.ex hGA1)) imIrr) TotallyRealModularity.inertia_preserves_SL2_holds imIrr
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledPotentialModularity.U.fontaineMazurGL2CMUnramified_of_lifting (h : ModularityLiftingOnePlaceBound) (g : LGp) (u : Lift0U) (w : CgAllD) (x : FontaineLaffailleInertialCharsUnram) : WithoutGenericity.FontaineMazurGL2CMUnramified :=
  (trV RamanujanSelberg.up).1 ((BundledImplications.L.BundledPotentialModularity.U.fontaineMazurUnram_of_lifting hGA1 hCoh) False h g (liftOf.2.2.2 u) w x)
end ModularityOverCMFields.U
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace MiddleDegreeVanishing
include hGA1 htwistedSpectral in
open _root_.ArithmeticGroupCohomology in
theorem _root_.BundledImplications.L.BundledVanishingConsequences.midU3_of_van (hV : Van) : LocallySymmetricDeRham.MiddleDegreeUnitary3 :=
  LocallySymmetricDeRham.midU3_fin BaseChangeAndInduction.Main.glob (diesOverFiniteFieldOfVanishing_holds hV genNe) devChi levDesc baseChU_holds (BundledImplications.L.BundledAuxiliaryImplications.chr_holds hGA1 htwistedSpectral) (LocallySymmetricDeRham.s6abs_of diesLift) steinF steinDv
    (strDies l4) (transpU locStr locComm actMk locGlob) topBd topSt geoU' shapiroLemma_holds topFin
end MiddleDegreeVanishing
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace MiddleDegreeVanishing
namespace VH
open _root_.ArithmeticGroupCohomology hiding SiegelStratumEmbedding₂ RunEx2 PGLCohomologyFinite PGLLevelDescent siegelStratumEmbedding_of_embedding parabolicLocalCoordinates_of_residueMap blocksU psiEx2 fsEx stablePlaceSetExists_holds lrgSplit runEx2_of shapeEx_of opsEx'_of subEx_of
  satAlg pglDescent_of_levelDescent degreeShiftingUniform_of
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.L.BundledVanishingConsequences.VH.degreeShifting_unramified_of_vanishing (hV : Van) : LocalGlobalTorsion.DegreeShiftingUniformUnramified :=
  degreeShiftingUniformUnramified_of (MiddleDegreeVanishing.UnramifiedPieceExistence.pieceEx_of runEx2_unr ((BundledImplications.L.BundledVanishingConsequences.midU3_of_van hGA1 htwistedSpectral) hV) localHeckeRingExists_holds lrgSplit resMap) levelCoefficientDescent_holds siegelSystemExists_holds finiteAndVanishingAboveDim_holds
    (chevalleySplitModuli_of_chebotarev (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)) (psiEx2 resMap (nrmGl resMap) (tauEx resMap)) lamEx lrgSplit (fsEx resMap)
    (stablePlaceSetExists_of_global_norm (nrmGl resMap))
end VH
end MiddleDegreeVanishing
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocallySymmetricDeRham
include hGA1 in
theorem _root_.BundledImplications.L.BundledAuxiliaryImplications.a2outP_of (h : ArchimedeanTorusAlgebraicCharacters) : A2outP := a2outPOf_holds ((BundledImplications.L.BundledAuxiliaryImplications.inTwo_of hGA1) archCoch_holds)
  (eis3Of_holds calc_holds h ctF_holds GLTwoDatum.torusHeckeOnInvariantForms_holds GLTwoDatum.algH_holds cusp2_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2) harmonicStatementGL2_holds
include hGA1 in
theorem _root_.BundledImplications.L.BundledAuxiliaryImplications.classToCuspFormWithoutTemperedness_of (h : ArchimedeanTorusAlgebraicCharacters) : ClassToCuspFormWithoutTemperedness := classToCuspFormWithoutTemperedOfInputs_holds ((BundledImplications.L.BundledAuxiliaryImplications.a2outP_of hGA1) h) UnitaryTraceFormula.galoisAlgebraicCharacter_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 UnitaryTraceFormula.localTraceProperties_holds
end LocallySymmetricDeRham
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace LocallySymmetricDeRham
include hGA1 in
theorem _root_.BundledImplications.L.BundledAuxiliaryImplications.classToCuspFormWithoutTemperedness_holds : ClassToCuspFormWithoutTemperedness := (BundledImplications.L.BundledAuxiliaryImplications.classToCuspFormWithoutTemperedness_of hGA1) archH_holds
end LocallySymmetricDeRham
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.hasseWeilConductorAwaySix_of_epsilonExponent (h1 : EpsilonExponentSemistable) (h2 : EpsilonExponentPotMultiplicative) (h3 : EpsilonExponentPotGood) : HasseWeilConductorAwaySix :=
  hasseWeilConductorAssembly_holds (BundledImplications.L.BundledModularity.modFld hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.epsA hGA1) (BundledImplications.L.BundledModularity.locZ hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.locM hGA1 hCoh hSBg) cc gm goodModelTransport_holds RamanujanSelberg.tr RamanujanSelberg.mod (BundledImplications.K.BundledLowRankResults.parU hGA1) (BundledImplications.L.BundledModularity.modE hGA1) h1 h2 h3
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
noncomputable section
namespace TotallyRealModularity
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.epsilonExponentPotGood_of_multiplicityOne (h : TateModuleLocalGlobalCompatibility) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (fa : TotallyRealFieldWithFrobeniusPower)
    (tg : EllipticTateModule.T.TateModuleGoodReduction) (br : EllipticTateModule.T.MinimalModelComparison) : EpsilonExponentPotGood :=
  (BundledImplications.L.BundledModularity.BundledExponentAuxiliary.exp_of hGA1) h S mf C sm pu fa PadicAlgClValuationRing.tateModuleExistence_holds₂ tg br PotGoodIrreducibleCase.epsilonIrreducibleRankTwo_holds
end TotallyRealModularity
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.epsilonExponentSemistable_holds : EpsilonExponentSemistable := epsilonExponentSemistable_of_tateModuleGoodReduction (BundledImplications.L.BundledModularity.modFld hGA1 hCoh hSBg) (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ RamanujanSelberg.unramifiedParameterRestriction_holds (BundledImplications.K.BundledLowRankResults.parU hGA1) totallyRealFieldWithFrobeniusPower_holds mulZ (BundledImplications.L.AuxiliaryInputs.Top.stU hGA1 hSBg)
  MoretBaillyTheory.bigImageChebotarev_holds oddOrderPrimesChebotarev_holds EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.epsilonExponentPotMultiplicative_holds : EpsilonExponentPotMultiplicative := epsilonExponentPotMultiplicative_of (BundledImplications.L.BundledModularity.modFld hGA1 hCoh hSBg) (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ RamanujanSelberg.unramifiedParameterRestriction_holds (BundledImplications.K.BundledLowRankResults.parU hGA1) totallyRealFieldWithFrobeniusPower_holds (BundledImplications.L.AuxiliaryInputs.Top.stU hGA1 hSBg)
  MoretBaillyTheory.bigImageChebotarev_holds oddOrderPrimesChebotarev_holds EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.epsilonExponentPotGood_holds : EpsilonExponentPotGood := (BundledImplications.L.BundledModularity.epsilonExponentPotGood_of_multiplicityOne hGA1) (BundledImplications.L.BundledModularity.auxiliaryCompatibilityDatum hGA1 hCoh hSBg) (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1) (BundledImplications.L.BundledModularity.modFld hGA1 hCoh hSBg) (BundledImplications.K.main_theorem_of_hypothesis hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (BundledImplications.K.BundledLowRankResults.parU hGA1) totallyRealFieldWithFrobeniusPower_holds EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.br
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.hasseWeilConductorAwaySix_holds₃ : HasseWeilConductorAwaySix := (BundledImplications.L.BundledModularity.hasseWeilConductorAwaySix_of_epsilonExponent hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.epsilonExponentSemistable_holds hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.epsilonExponentPotMultiplicative_holds hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.epsilonExponentPotGood_holds hGA1 hCoh hSBg)
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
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
theorem _root_.BundledImplications.L.BundledModularity.G.solWOf : SolWOf := fun gw ib AC C f T Tb _ _ _ F _ _ _ ι _ _ hh tF tB ss rep un irr m =>
  DescentFromCMFields.attached_descent_soluble gw (CyclicDescentNormLemmas.cyclicPrimeDegreeUnitaryDescent_of_traces ⟨AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of hCoh, (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1)⟩ AC C f T Tb) ib ι hh tB irr m _ F rfl tF ss rep un
end TotallyRealModularity.G
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.G.residualPotentialAutomorphy_six_bundled : ResidualPotAutomorphyCyclotomicDegree 6 entriesInPrimeField := residual_potential_automorphy_cyclotomic_implication MoretBaillyTheory.twistedModularCurvePoint_holds (BundledImplications.L.BundledModularity.modFld hGA1 hCoh hSBg) lgK intersectionSolubleTotallyReal_holds cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds (BundledImplications.L.BundledModularity.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob
end TotallyRealModularity.G
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.D
include hGA1 hSBg in
theorem _root_.BundledImplications.L.BundledModularity.D.residualPotentialAutomorphy_finiteField_cyclotomicIndex : G.ResidualPotAutomorphyCyclotomicDegree 24 G.cT := top2Of DworkFamily.G.fam₂ existsCoprimeModulusOfOrder_holds TotallyRealModularity.D.mon dworkFibreDeterminant_holds (curveTracelessFrobenius_implication MoretBaillyTheory.moretBaillyTotallyReal_holds dworkFibreDeterminant_holds) (wtOf DworkFamily.Z.stk)
  ((BundledImplications.L.BundledModularity.D.seedOf hGA1) DworkFamily.Z.stk (BundledImplications.K.main_theorem_of_hypothesis hGA1) cc) (prime_switch_implication (BundledImplications.L.BundledModularity.galGL hGA1 hSBg) (residual_automorphy_implication (BundledImplications.L.BundledModularity.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) qCh BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂))
  (liftingStepReduction_holds (BundledImplications.L.BundledModularity.lift1 hGA1 hSBg) ((BundledImplications.L.BundledModularity.iwahoriLevelBaseChange_of₂ hGA1) (BundledImplications.L.BundledAutomorphicImplications.tb0 hGA1)) splitAbsorbingFieldTower_holds RankTwoModularityLifting.uni) G.lgK G.intersectionSolubleTotallyReal_holds chebotarevDegreeOne_holds
end TotallyRealModularity.D
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.ResiduallyIrreducible.IrreducibleAssembly
open TotallyRealModularity.G
include hGA1 hSBg in
theorem _root_.BundledImplications.L.BundledModularity.ResidualPotentialAutomorphy₂.ResidualAutomorphyAssembly.residualPotentialAutomorphyDisjoint_of_curve (c : CurveFrobeniusGenerating) : ResidualPotentialAutomorphyDisjoint := TotallyRealModularity.potAutomorphyDisjointImplication_holds DworkFamily.G.fam₂ D.mon D.dworkFibreDeterminant_holds c (D.wtOf DworkFamily.Z.stk)
  ((BundledImplications.L.BundledModularity.D.seedOf hGA1) DworkFamily.Z.stk (BundledImplications.K.main_theorem_of_hypothesis hGA1) cc) (D.prime_switch_implication (BundledImplications.L.BundledModularity.galGL hGA1 hSBg) (D.residual_automorphy_implication (BundledImplications.L.BundledModularity.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) qCh BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂))
  (D.liftingStepReduction_holds (BundledImplications.L.BundledModularity.lift1 hGA1 hSBg) ((BundledImplications.L.BundledModularity.iwahoriLevelBaseChange_of₂ hGA1) (BundledImplications.L.BundledAutomorphicImplications.tb0 hGA1)) splitAbsorbingFieldTower_holds RankTwoModularityLifting.uni)
end TotallyRealModularity.ResiduallyIrreducible.IrreducibleAssembly
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.EllipticConductor.ConductorExponentAssembly.ConductorExponentClosure
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledConductorAndLevel.BundledConductorExponents.ConductorExponentClosure.expAll_closed (h : Hilb) (q : Quot) : ExpAll :=
  ArtinEpsilonExponent.expAll_of h q (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1) (BundledImplications.L.BundledModularity.auxiliaryCompatibilityDatum hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.locZ hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.locM hGA1 hCoh hSBg) TotallyRealModularity.mulZ TotallyRealModularity.potentiallyGoodReduction_holds EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ (BundledImplications.L.BundledModularity.epsilonExponentSemistable_holds hGA1 hCoh hSBg) TotallyRealModularity.gm TotallyRealModularity.goodModelTransport_holds
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledConductorAndLevel.BundledConductorExponents.ConductorExponentClosure.upL_closed : UpL := prescribedLocalVectorsImplication_holds (TotallyRealModularity.toWeightTwoOfLowering_holds (BundledImplications.K.CohomologicalTemperedness.mainCoh hGA1) TotallyRealModularity.low)
end TotallyRealModularity.EllipticConductor.ConductorExponentAssembly.ConductorExponentClosure
namespace TotallyRealModularity.EllipticConductor
open ConductorExponentAssembly.ConductorExponentClosure
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledConductorAndLevel.mainCond_of (h : Hilb) (q : Quot) : FunctionalEquationWithConductor :=
  condOf (BundledImplications.L.BundledModularity.modFld hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.epsA hGA1) (BundledImplications.L.BundledModularity.locZ hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.locM hGA1 hCoh hSBg) TotallyRealModularity.cc TotallyRealModularity.gm TotallyRealModularity.goodModelTransport_holds RamanujanSelberg.tr RamanujanSelberg.mod (BundledImplications.K.BundledLowRankResults.parU hGA1) (BundledImplications.L.BundledModularity.modE hGA1) ((BundledImplications.L.BundledModularity.BundledConductorAndLevel.BundledConductorExponents.ConductorExponentClosure.expAll_closed hGA1 hCoh hSBg) h q)
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledConductorAndLevel.semistableModularityLevel_of_hilbert_quotient_newVector (h : Hilb) (q : Quot) (n : NewVectorExistsExponentOne) : SemistableModularityLevel :=
  semistableLevelImplication_holds (BundledImplications.L.BundledModularity.modFld hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.epsA hGA1) (BundledImplications.L.BundledModularity.locZ hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.locM hGA1 hCoh hSBg) TotallyRealModularity.cc TotallyRealModularity.gm TotallyRealModularity.goodModelTransport_holds RamanujanSelberg.tr RamanujanSelberg.mod (BundledImplications.K.BundledLowRankResults.parU hGA1) (BundledImplications.L.BundledModularity.modE hGA1) ((BundledImplications.L.BundledModularity.BundledConductorAndLevel.BundledConductorExponents.ConductorExponentClosure.expAll_closed hGA1 hCoh hSBg) h q) n (BundledImplications.L.BundledModularity.BundledConductorAndLevel.BundledConductorExponents.ConductorExponentClosure.upL_closed hGA1)
    TotallyRealModularity.weightTwoIffInfinitesimalCharacter_holds
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledConductorAndLevel.mainLevel_of (h : Hilb) (q : Quot) (n : CasselmanNewVectorExists) : ModularityLevelEqConductor :=
  levelOf (BundledImplications.L.BundledModularity.modFld hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.epsA hGA1) (BundledImplications.L.BundledModularity.locZ hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.locM hGA1 hCoh hSBg) TotallyRealModularity.cc TotallyRealModularity.gm TotallyRealModularity.goodModelTransport_holds RamanujanSelberg.tr RamanujanSelberg.mod (BundledImplications.K.BundledLowRankResults.parU hGA1) (BundledImplications.L.BundledModularity.modE hGA1) ((BundledImplications.L.BundledModularity.BundledConductorAndLevel.BundledConductorExponents.ConductorExponentClosure.expAll_closed hGA1 hCoh hSBg) h q) n (BundledImplications.L.BundledModularity.BundledConductorAndLevel.BundledConductorExponents.ConductorExponentClosure.upL_closed hGA1)
    TotallyRealModularity.weightTwoIffInfinitesimalCharacter_holds
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledConductorAndLevel.mainCond_ofH (h : Hilb) : FunctionalEquationWithConductor := (BundledImplications.L.BundledModularity.BundledConductorAndLevel.mainCond_of hGA1 hCoh hSBg) h (quotOf ramF)
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledConductorAndLevel.semistableModularityLevel_of_hilbert_newVector (h : Hilb) (n : NewVectorExistsExponentOne) : SemistableModularityLevel := (BundledImplications.L.BundledModularity.BundledConductorAndLevel.semistableModularityLevel_of_hilbert_quotient_newVector hGA1 hCoh hSBg) h (quotOf ramF) n
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledConductorAndLevel.mainLevel_ofH (h : Hilb) (n : CasselmanNewVectorExists) : ModularityLevelEqConductor := (BundledImplications.L.BundledModularity.BundledConductorAndLevel.mainLevel_of hGA1 hCoh hSBg) h (quotOf ramF) n
end TotallyRealModularity.EllipticConductor
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.EllipticConductor
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledConductorAndLevel.mainCond : FunctionalEquationWithConductor := (BundledImplications.L.BundledModularity.BundledConductorAndLevel.mainCond_ofH hGA1 hCoh hSBg) hilb
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledConductorAndLevel.semistableModularityLevel_holds₃ : SemistableModularityLevel :=
  (BundledImplications.L.BundledModularity.BundledConductorAndLevel.semistableModularityLevel_of_hilbert_newVector hGA1 hCoh hSBg) hilb (newVectorExistsExponentOne_holds (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1) epsF (artEpsOf epsF (quotOf ramF) (aIndOf ramF hilb)
    (chrOf epsF ramF (quotOf ramF) (aIndOf ramF hilb))) ramF)
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledConductorAndLevel.mainLevelNew (n : CasselmanNewVectorExists) : ModularityLevelEqConductor := (BundledImplications.L.BundledModularity.BundledConductorAndLevel.mainLevel_ofH hGA1 hCoh hSBg) hilb n
end TotallyRealModularity.EllipticConductor
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.CasselmanNewVector₂
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledNewvector.newV : EllipticConductor.CasselmanNewVectorExists := newVectorOfLocalNewVector_holds (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1) EllipticConductor.epsF epsilonExponentArtinConductor_holds EllipticConductor.ramF localNewVector_holds
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.BundledNewvector.mainLevel : ModularityLevelEqConductor := (BundledImplications.L.BundledModularity.BundledConductorAndLevel.mainLevelNew hGA1 hCoh hSBg) (BundledImplications.L.BundledModularity.BundledNewvector.newV hGA1)
end TotallyRealModularity.CasselmanNewVector₂
end
