import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Hall
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.Core
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Assembly.Average
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Determinant.Translation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Spanning.Words
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Spanning.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Assembly.Combination
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Cocycles.Commutators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.CompletenessRoot
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Determinant.FiniteDeterminant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Cocycles.ValuesOnFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Determinant.ConstantTerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.HomologyMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.TangentMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Determinant.LevelPointValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Spanning.Powers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Splittings.FreeModuleFactorization
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Splittings.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Splittings.FormVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Cocycles.KernelModPrimePower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Cocycles.SemilinearMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.Orbits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.LinearFixedPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Cocycles.IntegralModel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Deformation.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Cocycles.Corestriction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Assembly.CentralStep
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Assembly.InductionStep
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.Multiplicativity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Splittings.Minors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.Shear
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.CocycleExtension.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Cocycles.Stabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.MatrixCoefficients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.FrobeniusLift.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.OpenSubgroupField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.StableSubspace.Main

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter
theorem b0_holds : B0 :=
  have r0 := r0_holds; have ev := ev_holds; have zv := splitCocycle_holds; have fe := universalCharacterExists_holds; have bc := universalCharacterBaseChange_holds; have bu := foundations_core_statement_holds; have sg := auxiliary_statement_holds₅
  have hs := hs_of r0 ev fe zv
  have dn := dn_of r0 ev
  have ll := auxiliary_lemma_of r0 ev (layerOrbitStatement_of_geometricDeterminantsFinite df_holds (o2_of tangentMaps_statement_holds) fe)
  have nd := stableDivisorMissesTorsionPoints_of_leadingForms r0 ev dn fe SY_holds₂ ll
  have nf := nf_of lowOrderTerms_holds
  have n3 := n3_of r0 (powerSeriesUniqueFactorization_of_hypothesis r0) ev zv bc sg nd bu nf
  have tt := tt_of r0 (powerSeriesUniqueFactorization_of_hypothesis r0) ev zv bc nd nf n3 (cupProductPerfect_of r0 ev fe zv)
  have si := commutatorSpansCohomology_of hallSubgroup_holds fe bu hs
  have nl := nextLayerExists_of_hypotheses fe hs bu
  b0_of (l0_w2 w2_holds) (existsLargeSubgroupClass_of r0 fe zv bu closedSubgroupChains_holds (powerSeriesCharacterStatement_of_torsionPointsDense dn) (b1_of tangentMaps_statement_holds)) (co_of r0 fe sg hs si nl (st_of r0 ev dn fe zv sg hs si
    (p4_of r0 w2_holds fe zv sg hs (layerDeterminantStatement_of r0 ev fe hs (determinantOfComplex_of r0 ev zv bc hs) ll) bu tt (weightsSplitExtension_of_hypotheses r0 w1_holds fe zv bc hs) (extensionCocycleStatement_of r0 dn zv bc)) nl sh_holds (extensionSplittingStatement_of_hypotheses r0 zv bc hs bu tt)
    (s5_of r0 ev zv bc (powerSeriesCharacterStatement_of_torsionPointsDense dn) sg bu n3 nl sh_holds (ab_of bu))) (c6_of dn))
theorem wk_of (kw : WeightsOnCurveExactConstants) : WK := fun p _ k K Ω _ _ _ _ _ _ _ S B _ _ _ r W a b c d e f g i j l =>
  weightReductionToIrreducible_of_finiteEntryField foundations_core_statement_holds compactMatrixGroupFiniteEntryField_holds p B W (allWeightsForIrreducibleSheaves_of compactMatrixGroupFiniteEntryField_holds openSubgroupsAreCurveGroups_holds kf_holds kw p k K Ω S B r W a b c d e f g i j l)
theorem B0_and_BC_of_KW : B0 ∧ (WeightsOnCurveExactConstants → MarkedExtensions₂.DenseActionsArePure) := ⟨b0_holds, fun kw => BC_of_B0_of_WK b0_holds (wk_of kw)⟩
end ProPGrothendieck.MarkedExtensions₂.B
