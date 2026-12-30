import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part02
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.fontaineMazurOrd_of_lift (L : UnramifiedLiftingStep) (O : OrdBox) : FontaineMazurOrd := (BundledImplications.E.P1.fontaineMazurOrdinary hGA1.p1 hCoh) (BundledImplications.E.P2.fontaineMazur_modularField hGA1.p2 hCoh hSBg) (BundledImplications.E.P2.fontaineMazur_galoisGL hGA1.p2 hSBg) curveA shapeO L O
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.fontaineMazurOrdL_of_lift (L : UnramifiedLiftingStep) (O : OrdBox) : FontaineMazurOrdinaryLevelPrimeToP := (BundledImplications.E.P1.fontaineMazurOrdOfModularity hGA1.p1 hCoh) (BundledImplications.E.P2.fontaineMazur_modularField hGA1.p2 hCoh hSBg) (BundledImplications.E.P2.fontaineMazur_galoisGL hGA1.p2 hSBg) curveA shapeO L O
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.compatOrd_of_lift (L : UnramifiedLiftingStep) (O : OrdBox) : OrdinaryCompatibleSystemModular := ordinaryCompatibleSystemImplication_holds ((BundledImplications.E.FontaineMazurFromLifting.fontaineMazurOrd_of_lift hGA1 hCoh hSBg) L O) mdlEx bigS
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.fm3 (A : CurveA2) (L : UnramifiedLiftingStep) : FontaineMazurFlatLevelPrimeToL :=
  (BundledImplications.E.P1.fontaineMazurReduction hGA1.p1) ((BundledImplications.E.P2.fromLifting_potentialModularity hGA1.p2 hCoh hSBg) A) L RankTwoModularityLifting.uni inertia_preserves_SL2_holds adequate_conj_SL2_holds ((BundledImplications.E.P1.fontaineMazur_thirdAuxImplication hGA1.p1) (BundledImplications.E.P2.fontaineMazur_galoisGL hGA1.p2 hSBg)) ((BundledImplications.E.P1.fromLifting_solvableDescent hGA1.p1 hCoh) (BundledImplications.E.P2.fontaineMazur_galoisGL hGA1.p2 hSBg)) (BundledImplications.K.main_theorem_of_hypothesis hGA1.toA2) (BundledImplications.E.P2.fontaineMazur_secondAuxImplication hGA1.p2) trEq' (BundledImplications.E.P2.fromLifting_secondBaseChange hGA1.p2) (cuspCMOf chebotarevDegreeOne_holds)
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.serreFlat_of (A : CurveA2) (S : ShapeF) (L : UnramifiedLiftingStep) (c : LocalCrystallineLiftSplit) (f : KhareWintenbergerLifts.T.FinitenessInCharacteristicL) : SerreFlat :=
  serreFOf (liftF2_of S ((BundledImplications.E.P2.fromLifting_potentialModularity hGA1.p2 hCoh hSBg) A) inertia_preserves_SL2_holds adequate_conj_SL2_holds c f) ((BundledImplications.E.FontaineMazurFromLifting.fm3 hGA1 hCoh hSBg) A L) S (BundledImplications.E.P1.fromLifting_form hGA1.p1) mdlEx
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.fontaineMazur_flat_unramified : FontaineMazurFlatLevelPrimeToL := (BundledImplications.E.FontaineMazurFromLifting.fm3 hGA1 hCoh hSBg) curveA2 (BundledImplications.E.P2.fontaineMazur_liftOne hGA1.p2 hSBg)
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.fontaineMazurOrdL : FontaineMazurOrdinaryLevelPrimeToP := (BundledImplications.E.FontaineMazurFromLifting.fontaineMazurOrdL_of_lift hGA1 hCoh hSBg) (BundledImplications.E.P2.fontaineMazur_liftOne hGA1.p2 hSBg) FontaineLaffaille.ordBox
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.ordinaryCompatibleSystemModular_holds₃ : OrdinaryCompatibleSystemModular := (BundledImplications.E.FontaineMazurFromLifting.compatOrd_of_lift hGA1 hCoh hSBg) (BundledImplications.E.P2.fontaineMazur_liftOne hGA1.p2 hSBg) FontaineLaffaille.ordBox
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.serreFlat : SerreFlat := (BundledImplications.E.FontaineMazurFromLifting.serreFlat_of hGA1 hCoh hSBg) curveA2 shapeF (BundledImplications.E.P2.fontaineMazur_liftOne hGA1.p2 hSBg) FontaineLaffaille.localCrystallineLiftSplit_holds (BundledImplications.E.P2.fromLifting_secondAuxImplication hGA1.p2 hSBg)
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.SerreNebentypus
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.DescentAuxiliary.desc : T.Desc := (BundledImplications.E.P1.fromLifting_descentOf hGA1.p1 hCoh) (BundledImplications.E.FontaineMazurFromLifting.fontaineMazur_flat_unramified hGA1 hCoh hSBg) shapeF adequate_conj_SL2_holds (BundledImplications.E.P2.fontaineMazur_galoisGL hGA1.p2 hSBg) (BundledImplications.E.P1.fromLifting_cyclicDescent hGA1.p1 hCoh) (BundledImplications.K.main_theorem_of_hypothesis hGA1.toA2) (BundledImplications.E.P2.fontaineMazur_secondAuxImplication hGA1.p2) trEq' (BundledImplications.E.P2.fontaineMazur_auxImplication hGA1.p2) (BundledImplications.E.P2.auxiliaryImplication₂ hGA1.p2).bcW
end TotallyRealModularity.SerreNebentypus
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.serreFlatN : SerreFiniteFlatAnyCharacter := SerreNebentypus.serreOf (BundledImplications.E.P2.fromLifting_lift hGA1.p2 hCoh hSBg) SerreNebentypus.fw (BundledImplications.E.FontaineMazurFromLifting.DescentAuxiliary.desc hGA1 hCoh hSBg) (BundledImplications.E.P2.fromLifting_secondForm hGA1.p2) mdlEx
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.fontaineMazurOrdN : FontaineMazurOrdinaryAnyCharacter := SerreNebentypus.nebentypus_fontaineMazurOrdImplication SerreNebentypus.ordBox SerreNebentypus.flat.2 (BundledImplications.E.FontaineMazurFromLifting.DescentAuxiliary.desc hGA1 hCoh hSBg) (BundledImplications.E.P2.fromLifting_secondForm hGA1.p2) mdlEx
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.liftGS : LiftG := ((BundledImplications.E.P1.liftImplication hGA1.p1) ((BundledImplications.E.P1.liftingInputs hGA1.p1 hCRe) s))
end AutomorphyLifting
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.E
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (s : SpectralCrystallineHypotheses)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.E.sys1 : SystemSmallAuxiliaryLevel := systemSmallAuxiliaryLevel_of_attachedProperties ((BundledImplications.E.P1.unitaryDatumImplication hGA1.p1) s) ((BundledImplications.E.P1.automorphyImplication₂ hGA1.p1) s) taylorWilesSystemExistsEveryRank_holds T.out0_holds ((BundledImplications.E.P1.fourthAuxImplication hGA1.p1 hCRe) s) _root_.TameTaylorWilesSystems.finIdx at' global_property_holds
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.E.first_lifting_theorem_of_spectral : MinimalLiftingEveryRank := minimalLiftingEveryRank_of_attachedProperties RankTwoModularityLifting.LI.patchMain ((BundledImplications.E.LF.E.sys1 hGA1 hCRe) s) (AutomorphyLifting.T.suppV_of_copIrr PolarisedDeformation.C.copIrr) (AutomorphyLifting.T.smoothUnramifiedPoint_of_tameGalois _root_.TameTaylorWilesSystems.tameGal)
  PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta PerfectRingCohomology.dimLe at' exponent_finite_place_holds
end AutomorphyLifting.E
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.E
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (s : SpectralCrystallineHypotheses)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.E.hsGS : T.HsG := T.hsG ((BundledImplications.E.LF.E.first_lifting_theorem_of_spectral hGA1 hCRe) s)
  (T.crystallineExpectedWeightsEveryRank_of_attached ((BundledImplications.E.LF.E.first_lifting_theorem_of_spectral hGA1 hCRe) s) fiG inG AutomorphyLifting.T.adT bf ((BundledImplications.E.P1.galoisImplication hGA1.p1) s) at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds PolarisedDeformation.K.sim PolarisedDeformation.H.imUp fieldConstructions_unconditional)
  (T.harrisInducedPairEveryRank_of_inducedUnramified fieldConstructions_unconditional PolarisedDeformation.K.sim fiG AutomorphyLifting.T.adT PolarisedDeformation.H.imUp) inG ((BundledImplications.E.P1.everyRankLiftingClause hGA1.p1) lifting_first_hypotheses_hold ((BundledImplications.E.P1.galoisImplication hGA1.p1) s) at') bf ((BundledImplications.E.P1.galoisImplication hGA1.p1) s) at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.E.liftGS : LiftG :=
  liftG_of_attachedPropertiesHalfExponent ((BundledImplications.E.P1.fifthAuxImplication hGA1.p1) s) ((BundledImplications.E.LF.E.hsGS hGA1 hCRe) s) ((BundledImplications.E.P1.towerDescentImplication hGA1.p1) s) (BundledImplications.E.P1.potentiallyIwahoriImplication hGA1.p1) bf tw at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
end AutomorphyLifting.E
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.E
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.E.automorphy_lifting_step_cm : AutomorphyLiftingStepCM := automorphyLiftingStepCM_of ((BundledImplications.E.LF.E.liftGS hGA1 hCRe) ((BundledImplications.E.P1.liftingInputsEveryRank hGA1.p1 hCRe) s)) ((BundledImplications.E.LF.liftGS hGA1 hCRe) s) (BundledImplications.E.P1.ascentImplication hGA1.p1) ((BundledImplications.E.P1.descentImplication₂ hGA1.p1 hCRe) s) at'
end AutomorphyLifting.E
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.egU : DisjointCMDescent := disjointCMDescentImplication_holds ⟨(BundledImplications.E.P2.auxiliaryImplication₂ hGA1.p2).core.gl, (BundledImplications.E.P2.auxiliaryImplication₂ hGA1.p2).op4.op3.supercuspidalCorrespondenceExists_holds⟩ ((BundledImplications.E.P1.fromLifting_galois hGA1.p1 hCRe) s) (BundledImplications.E.P1.fromLifting_auxImplication hGA1.p1) cuspidalityParallelWeight_holds (BundledImplications.E.P2.fromLifting_thirdAuxImplication hGA1.p2) (BundledImplications.E.P2.auxiliaryImplication₂ hGA1.p2).bcW
  (BundledImplications.E.P2.auxiliaryImplication₂ hGA1.p2).op4.op3.op2.tensorSymmetricClause_cmField (CyclicBaseChange.bcF (BundledImplications.E.P2.auxiliaryImplication₂ hGA1.p2).core.gl) (BundledImplications.E.P2.fontaineMazur_auxImplication hGA1.p2) cc
include hGA1 hCoh hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.solU : SolubleDescentParallelWeight := (BundledImplications.E.P1.fromLifting_solvableOf hGA1.p1 hCoh) ((BundledImplications.E.P1.fromLifting_galois hGA1.p1 hCRe) s) (BundledImplications.E.P2.fromLifting_thirdAuxImplication hGA1.p2) (BundledImplications.E.P1.f_SO_M_ac hGA1.p1) (BundledImplications.K.main_theorem_of_hypothesis hGA1.toA2) (CyclicBaseChange.bcF (BundledImplications.E.P2.auxiliaryImplication₂ hGA1.p2).core.gl) trEq' (BundledImplications.E.P2.fontaineMazur_auxImplication hGA1.p2)
include hGA1 hCoh hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.fontaineMazurOddWeight_of_residualAutomorphy (k : LgK) (C : ℕ) (Q : ResidualMatrixCondition) (h : 6 ≤ C) (r : ResidualPotentialAutomorphy C Q) : FontaineMazurOddWeight C Q :=
  fontaineMazur_oddWeight_implication ((BundledImplications.E.LF.E.automorphy_lifting_step_cm hGA1 hCRe) s) k ((BundledImplications.E.FontaineMazurFromLifting.G.egU hGA1 hCRe) s) ((BundledImplications.E.FontaineMazurFromLifting.G.solU hGA1 hCoh hCRe) s) C Q h r
end TotallyRealModularity.G
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCoh hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.fontaineMazurOddWeight_of_residualPotentialAutomorphy (C : ℕ) (Q : ResidualMatrixCondition) (h : 6 ≤ C) (r : ResidualPotentialAutomorphy C Q) : FontaineMazurOddWeight C Q := (BundledImplications.E.FontaineMazurFromLifting.G.fontaineMazurOddWeight_of_residualAutomorphy hGA1 hCoh hCRe) s lgK C Q h r
include hGA1 hCoh hSBg hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.fmS : FontaineMazurStatements.FontaineMazurParallelWeight := fontaineMazur_of_oddWeight ((BundledImplications.E.FontaineMazurFromLifting.G.fontaineMazurOddWeight_of_residualPotentialAutomorphy hGA1 hCoh hCRe) s 6 entriesInPrimeField le_rfl (BundledImplications.E.P2.residualPotentialAutomorphy₃ hGA1.p2 hCoh hSBg)) lgK RamanujanSelberg.up
include hGA1 hCoh hSBg hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.sysS : FontaineMazurStatements.CompatibleSystemModularityParallel := sysOf ((BundledImplications.E.FontaineMazurFromLifting.G.fmS hGA1 hCoh hSBg hCRe) s) bigImageParallelWeight_holds
end TotallyRealModularity.G
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.fm : FontaineMazurStatements.FontaineMazurParallelWeight := (BundledImplications.E.FontaineMazurFromLifting.G.fmS hGA1 hCoh hSBg hCRe) (FurtherClosedImplications.ModularityImplications.G.spec htwistedSpectral)
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.G.sys : FontaineMazurStatements.CompatibleSystemModularityParallel := (BundledImplications.E.FontaineMazurFromLifting.G.sysS hGA1 hCoh hSBg hCRe) (FurtherClosedImplications.ModularityImplications.G.spec htwistedSpectral)
end TotallyRealModularity.G
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.H
open AutomorphicTensorProduct.TensorProductFromCohomology AutomorphyLifting AutomorphyLifting.E
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.H.automorphyLiftingFiniteness_holds : AutomorphyLiftingFiniteness := automorphyLiftingFiniteness_of_DimLe_of_At_of_ExpF RankTwoModularityLifting.LI.patchMain ((BundledImplications.E.LF.E.sys1 hGA1 hCRe) ((BundledImplications.E.P1.liftingInputsEveryRank hGA1.p1 hCRe) s)) (AutomorphyLifting.T.suppV_of_copIrr PolarisedDeformation.C.copIrr) (AutomorphyLifting.T.smoothUnramifiedPoint_of_tameGalois _root_.TameTaylorWilesSystems.tameGal)
  PolarisedDeformation.C.copFlat PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta PerfectRingCohomology.dimLe at' exponent_finite_place_holds
include hGA1 hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.H.serreLiftFiniteness_holds : KnF := knF global_property_holds (BundledImplications.E.P1.ascentImplication hGA1.p1) ((BundledImplications.E.P1.fifthAuxImplication hGA1.p1) ((BundledImplications.E.P1.liftingInputsEveryRank hGA1.p1 hCRe) s)) (BundledImplications.E.P1.potentiallyIwahoriImplication hGA1.p1) bf AutomorphyLifting.tw at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
include hGA1 hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.H.finC (h : RankTwoLocalRepLiftingStatement) : FinitenessOverCMField := finCOf BreuilKisin.deformationRing_hypotheses_holds lifting_auxiliary_third_holds fieldConstructions_unconditional ((BundledImplications.E.FontaineMazurFromLifting.H.automorphyLiftingFiniteness_holds hGA1 hCRe) s) ((BundledImplications.E.FontaineMazurFromLifting.H.serreLiftFiniteness_holds hGA1 hCRe) s) h (closureConditionsTensorRestrict_holds PolarisedDeformation.K.sim)
  (AutomorphyLifting.E.T.crystallineExpectedWeightsEveryRank_of_attached ((BundledImplications.E.LF.E.first_lifting_theorem_of_spectral hGA1 hCRe) ((BundledImplications.E.P1.liftingInputsEveryRank hGA1.p1 hCRe) s)) fiG inG AutomorphyLifting.T.adT bf ((BundledImplications.E.P1.galoisImplication hGA1.p1) ((BundledImplications.E.P1.liftingInputsEveryRank hGA1.p1 hCRe) s)) at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds PolarisedDeformation.K.sim PolarisedDeformation.H.imUp fieldConstructions_unconditional)
  inG bf ((BundledImplications.E.P1.galoisImplication hGA1.p1) ((BundledImplications.E.P1.liftingInputsEveryRank hGA1.p1 hCRe) s)) at'
include hGA1 hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.H.liftG2 (h : RankTwoLocalRepLiftingStatement) (d : PotCrystallineLiftingRingDimension) (c : CrystallineDeterminant) (C : ℕ) (Q : G.ResidualMatrixCondition) (hC : 6 ≤ C) (r : G.ResidualPotentialAutomorphy C Q) : LiftG2 C Q :=
  potCrystallineLiftImplicationC_holds SerreNebentypus.kw (famSOf PolarisedDeformation.K.sim BreuilKisin.kisin_potentially_crystalline_lifting_rings d c SerreNebentypus.retr) localComponentAwayFromL_holds ((BundledImplications.E.FontaineMazurFromLifting.H.finC hGA1 hCRe) s h) G.lgK C Q hC r
include hGA1 hCoh hSBg hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.H.serre_of (h : RankTwoLocalRepLiftingStatement) (d : PotCrystallineLiftingRingDimension) (c : CrystallineDeterminant) (i : PtI) (r : ReducibleLocalLiftExists) : SerreAny :=
  serreOf ((BundledImplications.E.FontaineMazurFromLifting.H.liftG2 hGA1 hCRe) s h d c 6 G.entriesInPrimeField le_rfl ((BundledImplications.E.P2.residualPotAutomorphyPrimeField hGA1.p2 hCoh hSBg) G.lgK G.intersectionSolubleTotallyReal_holds)) i r ptV
    ((BundledImplications.E.FontaineMazurFromLifting.G.fontaineMazurOddWeight_of_residualAutomorphy hGA1 hCoh hCRe) s G.lgK 6 G.entriesInPrimeField le_rfl ((BundledImplications.E.P2.residualPotAutomorphyPrimeField hGA1.p2 hCoh hSBg) G.lgK G.intersectionSolubleTotallyReal_holds)) (BundledImplications.E.P2.fromLifting_secondForm hGA1.p2) weightTwoIffInfinitesimalCharacter_holds mdlEx
end TotallyRealModularity.H
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.X
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.g4S : G4W := g4W ((BundledImplications.E.P1.secondUnitaryDatumImplication hGA1.p1 hCRe) s) ((BundledImplications.E.P1.secondAutomorphyImplication hGA1.p1 hCRe) s) AutomorphyLifting.LR.interpolation_holds bf E.at' lifting_auxiliary_first_holds global_property_holds fieldConstructions_unconditional lifting_auxiliary_third_holds
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.s1S : MinimalSystemAnyWeightDeepLevel := minimalSystemAnyWeightDeepLevel_of_finiteIndex ((BundledImplications.E.P1.secondUnitaryDatumImplication hGA1.p1 hCRe) s) ((BundledImplications.E.P1.secondAutomorphyImplication hGA1.p1 hCRe) s) E.taylorWilesSystemExistsEveryRank_holds E.T.out0_holds _root_.TameTaylorWilesSystems.finIdx E.at' global_property_holds fieldConstructions_unconditional
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.sxS : IharaSystemAnyWeight := iharaSystemAnyWeight_of_iwahoriBlockCharacter ((BundledImplications.E.P1.secondUnitaryDatumImplication hGA1.p1 hCRe) s) ((BundledImplications.E.P1.secondAutomorphyImplication hGA1.p1 hCRe) s) sysTx E.T.out0_holds ((BundledImplications.E.LF.X.g4S hGA1 hCRe) s) _root_.TameTaylorWilesSystems.finIdx
  (_root_.TameTaylorWilesSystems.uComm _root_.TameTaylorWilesSystems.finIdx) _root_.TameTaylorWilesSystems.jac _root_.TameTaylorWilesSystems.T.psi E.at' global_property_holds unitaryCuspSmallCentres_holds _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds
  _root_.TameTaylorWilesSystems.h1 _root_.TameTaylorWilesSystems.ParahoricCharacters.blkIw lifting_auxiliary_first_holds
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.raiseS : LevelRaisingWithDrift := raise patching_local_products ((BundledImplications.E.LF.X.sxS hGA1 hCRe) s) uni (patchedSupportRaising_of_coproduct PolarisedDeformation.C.copIrr PolarisedDeformation.C.copFlat) box _root_.TameTaylorWilesSystems.TameRingJordanTypes.tDim
  _root_.TameTaylorWilesSystems.chi _root_.TameTaylorWilesSystems.tameGal ((BundledImplications.E.P1.secondGaloisImplication hGA1.p1 hCRe) s)
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.first_lifting_unipotent_type_of_spectral : L1U := l1U patching_local_products ((BundledImplications.E.LF.X.sxS hGA1 hCRe) s) uni box (AutomorphyLifting.T.suppV_of_copIrr PolarisedDeformation.C.copIrr) _root_.TameTaylorWilesSystems.TameRingJordanTypes.tDim _root_.TameTaylorWilesSystems.chi
  _root_.TameTaylorWilesSystems.tameGal ((BundledImplications.E.P1.secondGaloisImplication hGA1.p1 hCRe) s) PerfectRingCohomology.dimLe
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.first_lifting_any_weight_of_spectral : L1W := l1W RankTwoModularityLifting.LI.patchMain ((BundledImplications.E.LF.X.s1S hGA1 hCRe) s) box (AutomorphyLifting.T.suppV_of_copIrr PolarisedDeformation.C.copIrr) (AutomorphyLifting.T.smoothUnramifiedPoint_of_tameGalois _root_.TameTaylorWilesSystems.tameGal)
  ((BundledImplications.E.P1.secondGaloisImplication hGA1.p1 hCRe) s) E.at' exponent_finite_place_holds
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.first_lifting_variant_of_spectral : L1A := l1A RankTwoModularityLifting.LI.patchMain ((BundledImplications.E.LF.X.s1S hGA1 hCRe) s) ((BundledImplications.E.P1.fourthAuxImplication hGA1.p1 hCRe) ((BundledImplications.E.P1.liftingInputsEveryRank hGA1.p1 hCRe) s)) (tameLiftingRingDimension_of_tameGalois _root_.TameTaylorWilesSystems.tameGal) PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta
  PerfectRingCohomology.dimLe ((BundledImplications.E.P1.secondGaloisImplication hGA1.p1 hCRe) s)
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.exact_weights_odd_step : ExactWeightsOddStep := exactWeightsOddStep_of_tower ((BundledImplications.E.LF.X.first_lifting_variant_of_spectral hGA1 hCRe) s) fil inW AutomorphyLifting.T.adT bf tw ((BundledImplications.E.P1.secondGaloisImplication hGA1.p1 hCRe) s) E.at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds PolarisedDeformation.K.sim PolarisedDeformation.H.imUp fieldConstructions_unconditional
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.harris_step_any_weight : HsW := hsW ((BundledImplications.E.LF.X.first_lifting_any_weight_of_spectral hGA1 hCRe) s) ((BundledImplications.E.LF.X.exact_weights_odd_step hGA1 hCRe) s) hsb inW ((BundledImplications.E.P1.sixthAuxImplication hGA1.p1 hCRe) s) wtEx ((BundledImplications.E.P1.crystallinityClause hGA1.p1 hCRe) s) bf ((BundledImplications.E.P1.secondGaloisImplication hGA1.p1 hCRe) s) E.at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds fieldConstructions_unconditional
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.harris_step_unipotent_type : HsU :=
  hsU ((BundledImplications.E.LF.X.first_lifting_unipotent_type_of_spectral hGA1 hCRe) s) ((BundledImplications.E.LF.X.exact_weights_odd_step hGA1 hCRe) s) hsb inW ((BundledImplications.E.P1.sixthAuxImplication hGA1.p1 hCRe) s) wtEx ((BundledImplications.E.P1.crystallinityClause hGA1.p1 hCRe) s) bf ((BundledImplications.E.P1.secondGaloisImplication hGA1.p1 hCRe) s) E.at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds tyt fieldConstructions_unconditional global_property_holds
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.lifting_any_weight : LiftW := anyWeightLifting_of_tower ((BundledImplications.E.P1.fifthAuxImplication hGA1.p1) ((BundledImplications.E.P1.liftingInputsEveryRank hGA1.p1 hCRe) s)) ((BundledImplications.E.LF.X.harris_step_any_weight hGA1 hCRe) s) ((BundledImplications.E.P1.towerDescentImplication hGA1.p1) ((BundledImplications.E.P1.liftingInputsEveryRank hGA1.p1 hCRe) s)) (BundledImplications.E.P1.potentiallyIwahoriImplication hGA1.p1) bf tw E.at' wtEx lifting_auxiliary_third_holds lifting_auxiliary_first_holds
  lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.lifting_monodromy : LiftM := liftM_of ((BundledImplications.E.P1.fifthAuxImplication hGA1.p1) ((BundledImplications.E.P1.liftingInputsEveryRank hGA1.p1 hCRe) s)) ((BundledImplications.E.LF.X.raiseS hGA1 hCRe) s) ((BundledImplications.E.LF.X.harris_step_unipotent_type hGA1 hCRe) s) ((BundledImplications.E.P1.crystallinityClause hGA1.p1 hCRe) s) ((BundledImplications.E.P1.towerDescentImplication hGA1.p1) ((BundledImplications.E.P1.liftingInputsEveryRank hGA1.p1 hCRe) s)) (BundledImplications.E.P1.potentiallyIwahoriImplication hGA1.p1) bf DworkFamily.T.grothendieckQuasiUnipotence_holds
  DworkFamily.T.ju _root_.TameTaylorWilesSystems.tameGal E.at' wtEx lifting_auxiliary_third_holds lifting_auxiliary_first_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.lifting_any_weight_cm_field : LiftWF := liftWF_of ((BundledImplications.E.LF.X.lifting_any_weight hGA1 hCRe) s) (BundledImplications.E.P1.ascentImplication hGA1.p1) ((BundledImplications.K.LL.LocalLanglandsResults.op hGA1.toA2)).op4.op1.dn ((BundledImplications.E.P1.secondGaloisImplication hGA1.p1 hCRe) s) E.at' SP_unitaryIsobaricStrongMultiplicityOne
  weakLiftFormalProperties_holds ((BundledImplications.K.LL.LocalLanglandsResults.op hGA1.toA2)).bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
include hGA1 hCRe in
theorem _root_.BundledImplications.E.LF.X.lifting_monodromy_cm_field : LiftMF := liftMF_of ((BundledImplications.E.LF.X.lifting_monodromy hGA1 hCRe) s) (BundledImplications.E.P1.ascentImplication hGA1.p1) ((BundledImplications.K.LL.LocalLanglandsResults.op hGA1.toA2)).op4.op1.dn ((BundledImplications.E.P1.secondGaloisImplication hGA1.p1 hCRe) s) E.at' SP_unitaryIsobaricStrongMultiplicityOne
  weakLiftFormalProperties_holds ((BundledImplications.K.LL.LocalLanglandsResults.op hGA1.toA2)).bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
end AutomorphyLifting.X
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.H
open AutomorphicTensorProduct.TensorProductFromCohomology AutomorphyLifting AutomorphyLifting.E
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCoh hSBg hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.H.serreAny : SerreAny := (BundledImplications.E.FontaineMazurFromLifting.H.serre_of hGA1 hCoh hSBg hCRe) s hsb dimP crDet ptI ptR
include hGA1 hCoh hSBg hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.H.bundled_fontaineMazur : FontaineMazurWeightTwo := fontaineMazurAnyRamificationImplication_holds ((BundledImplications.E.LF.X.lifting_monodromy_cm_field hGA1 hCRe) s) G.lgK ((BundledImplications.E.FontaineMazurFromLifting.G.egU hGA1 hCRe) s) ((BundledImplications.E.FontaineMazurFromLifting.G.solU hGA1 hCoh hCRe) s) (BundledImplications.E.P2.residualPotAutomorphyCyclotomic hGA1.p2 hCoh hSBg)
include hGA1 hCoh hSBg hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.H.liftG3 : LiftG3 := potCrystallineLiftOfLocalPoints_holds SerreNebentypus.kw localComponentAtL_holds localComponentAwayFromL_holds (SerreNebentypus.locBOf KhareWintenbergerLifts.locB) SerreNebentypus.nebentypusInertiaDichotomy_holds ((BundledImplications.E.FontaineMazurFromLifting.H.finC hGA1 hCRe) s hsb) G.lgK
  ((BundledImplications.E.P2.residualPotAutomorphyPrimeField hGA1.p2 hCoh hSBg) G.lgK G.intersectionSolubleTotallyReal_holds) ptI ptR ptV
include hGA1 hCoh hSBg hCRe in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.H.serreAll : SerreAll := serreAllOf ((BundledImplications.E.FontaineMazurFromLifting.H.liftG3 hGA1 hCoh hSBg hCRe) s) ((BundledImplications.E.FontaineMazurFromLifting.H.bundled_fontaineMazur hGA1 hCoh hSBg hCRe) s) twU psiEx (BundledImplications.E.P2.fromLifting_secondForm hGA1.p2) weightTwoIffInfinitesimalCharacter_holds mdlEx
end TotallyRealModularity.H
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.serreAny : SerreAny := (BundledImplications.E.FontaineMazurFromLifting.H.serreAny hGA1 hCoh hSBg hCRe) (UnitaryTraceFormula.spec_of htwistedSpectral)
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.serreAll : SerreAll := (BundledImplications.E.FontaineMazurFromLifting.H.serreAll hGA1 hCoh hSBg hCRe) (UnitaryTraceFormula.spec_of htwistedSpectral)
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.D
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.D.fontaineMazur_oddWeight_finiteField : G.FontaineMazurOddWeight 24 G.cT := (BundledImplications.E.FontaineMazurFromLifting.G.fontaineMazurOddWeight_of_residualAutomorphy hGA1 hCoh hCRe) (UnitaryTraceFormula.spec_of htwistedSpectral) G.lgK 24 G.cT (by norm_num) (BundledImplications.E.P2.residualPotAutomorphyFiniteField hGA1.p2 hSBg)
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.D.bundled_fontaineMazur_second_form : G.FontaineMazurStatements.FontaineMazurAnyResidueField := fontaineMazur_any_residue_field_of_oddWeight (BundledImplications.E.FontaineMazurFromLifting.D.fontaineMazur_oddWeight_finiteField hGA1 hCoh hSBg hCRe htwistedSpectral) largeImageCriterion_holds RamanujanSelberg.up
end TotallyRealModularity.D
end
section
variable (hGA1 : _root_.BundledImplications.E.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.BundledImplications.E.FontaineMazurFromLifting.serre_fontaineMazur_compatibleSystem : (Main ∧ HasseWeilTotallyReal ∧ SatoTateNonCMTotallyReal ∧ SerreCMCriterion ∧ RealJModularityCMField ∧ ReciprocalGenusTwoModularity) ∧
    (SerreAny ∧ SerreAll ∧ SerreFiniteFlatAnyCharacter ∧ SerreFlat) ∧
    (G.FontaineMazurStatements.FontaineMazurParallelWeight ∧ G.FontaineMazurStatements.FontaineMazurAnyResidueField ∧ FontaineMazurOrdinaryAnyCharacter ∧ FontaineMazurOrdinaryLevelPrimeToP) ∧ (G.FontaineMazurStatements.CompatibleSystemModularityParallel ∧ OrdinaryCompatibleSystemModular) :=
  ⟨⟨(BundledImplications.E.P2.fromLifting_main hGA1.p2 hCoh hSBg), (BundledImplications.E.P2.fromLifting_secondMain hGA1.p2 hCoh hSBg), (BundledImplications.E.P2.fromLifting_satoTateCM hGA1.p2 hCoh hSBg), cmCrit, (BundledImplications.E.P2.fromLifting_realJ hGA1.p2 hCoh hSBg), (BundledImplications.E.P2.fromLifting_genusTwo hGA1.p2 hCoh hSBg)⟩, ⟨(BundledImplications.E.FontaineMazurFromLifting.serreAny hGA1 hCoh hSBg hCRe htwistedSpectral), (BundledImplications.E.FontaineMazurFromLifting.serreAll hGA1 hCoh hSBg hCRe htwistedSpectral), (BundledImplications.E.FontaineMazurFromLifting.serreFlatN hGA1 hCoh hSBg), (BundledImplications.E.FontaineMazurFromLifting.serreFlat hGA1 hCoh hSBg)⟩,
    ⟨(BundledImplications.E.FontaineMazurFromLifting.G.fm hGA1 hCoh hSBg hCRe htwistedSpectral), (BundledImplications.E.FontaineMazurFromLifting.D.bundled_fontaineMazur_second_form hGA1 hCoh hSBg hCRe htwistedSpectral), (BundledImplications.E.FontaineMazurFromLifting.fontaineMazurOrdN hGA1 hCoh hSBg), (BundledImplications.E.FontaineMazurFromLifting.fontaineMazurOrdL hGA1 hCoh hSBg)⟩, (BundledImplications.E.FontaineMazurFromLifting.G.sys hGA1 hCoh hSBg hCRe htwistedSpectral), (BundledImplications.E.FontaineMazurFromLifting.ordinaryCompatibleSystemModular_holds₃ hGA1 hCoh hSBg)⟩
end TotallyRealModularity
end
