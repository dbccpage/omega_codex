import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DecompositionClauses
import Gln.Functoriality.SmallRank.LFunctions.Asai.DichotomyMeans
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SmoothingAverages
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.Assembly.RamanujanSelbergGL2.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.NumberFieldTransport
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.BranchingRule
import Gln.Functoriality.SmallRank.Assembly.SatoTate.Dichotomy
import Gln.Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.SeparatingLinearForm
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.UnitarySatakeParameters
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.RingOfWords
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.WeylCriterion
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.Orthogonality
import Gln.Functoriality.SmallRank.Lattices.LatticeTheorem.LevelInduction
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.ProductWeylCriterion
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.GradedRingOfWords
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.Alternants
import Gln.Functoriality.SmallRank.Lattices.LatticeTheorem.ClassSums
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.MassDeterminantBounds
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.GaloisData
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.BasedRingDuality
section
namespace CyclicBaseChange
theorem levelStep : LevelStep := (gl3 sym2GL3).1
theorem sym3GL3 : SymmetricCubeLiftGL3 := (gl3 sym2GL3).2.1
theorem dichotomy3 : SatoTateDichotomyGL3 := (gl3 sym2GL3).2.2
end CyclicBaseChange
end
section
namespace TotallyRealModularity
structure Core : Prop where
  setup : Setup
  lift : Lift2
theorem modE : ModularityAndHasseBound := modEOf GT.main gm cc upC (toWeightTwoOfLowering_holds GT.main low)
theorem dn : RamanujanSelberg.Dn := RamanujanSelberg.asDn RamanujanSelberg.down RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.jacquetContractingOperatorEigenvalueBound_holds
theorem ofModT (M : ModularityTotallyRealFields) : Main := fun F _ _ _ W _ =>
  have m := M F W
  ⟨(modE F W m).1, hw2 gm F W (modE F W m).2.2 (hw1 RankinSelbergTheory.Main.part F W m),
    stOf CyclicBaseChange.satoTate2 CyclicBaseChange.primeIdealThm RamanujanSelberg.up dn gm weightTwoIffInfinitesimalCharacter_holds quad F W m⟩
theorem final (c : Core) : Main := ofModT (modT c.setup c.lift)
theorem finalB (c : Core) : TotallyRealEllipticStatement.Main :=
  textbookModularityOfMain_holds (final c) fun F _ _ _ W _ => (modE F W (modT c.setup c.lift F W)).2.1 (hol GT.main)
end TotallyRealModularity
end
section
open NumberField
namespace SchurFunctorLifts
open ConjugateFormsLocal OrthogonalityOfMeans SummableNiceFamilies
theorem fi : AllR AnalyticInputsForForms := fun F _ _ _ => by
  obtain ⟨k, _, -, ⟨σ⟩⟩ := CyclicBaseChange.modQ RamanujanSelberg.main F (Or.inl inferInstance)
  refine ⟨fun f v a h => jb RamanujanSelberg.dnF RamanujanSelberg.tr AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds CyclicBaseChange.A.plK' σ f v a h,
    fun f => exists_form_satake_conj RamanujanSelberg.dnF RamanujanSelberg.tr AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds CyclicBaseChange.A.plK' RamanujanSelberg.up CyclicBaseChange.A.dual_cusp_form_properties σ f,
    oneF RamanujanSelberg.tr CyclicBaseChange.A.plK' RamanujanSelberg.up CyclicBaseChange.A.dual_cusp_form_properties σ, fun S => ?_⟩
  obtain ⟨h1, h2⟩ := one RamanujanSelberg.tr CyclicBaseChange.A.plK' CyclicBaseChange.A.meanB σ S
  exact ⟨h1, h2, fun f a ha s hs => summable_norm_trace_sq_mul_rpow RamanujanSelberg.dnF RankinSelbergTheory.Main.js RamanujanSelberg.satakeLocalComponentProperties_holds S f a ha s hs,
    fun f g a c ha hc ua uc => orth RamanujanSelberg.dnF RamanujanSelberg.tr CyclicBaseChange.A.plK' CyclicBaseChange.A.ip' CyclicBaseChange.A.meanB σ S f g a c ha hc ua uc,
    fun f a ha ua hn c hc => nice (CyclicBaseChange.sysEx F (Or.inl inferInstance)) S f a ha ua hn c hc⟩
end SchurFunctorLifts
end
section
open NumberField
namespace SchurFunctorLifts
open DualAndTrivialForms
theorem fi2 : AllR InfinitesimalCharacterProperties := fun F _ _ _ τ => by
  obtain ⟨k, _, -, ⟨σ⟩⟩ := CyclicBaseChange.modQ RamanujanSelberg.main F (Or.inl inferInstance)
  exact ⟨fun S f f' a l l' ha hc hl hl' => same RamanujanSelberg.dnF RamanujanSelberg.tr CyclicBaseChange.A.plK' σ τ S f f' _ l l' ha hc hl hl',
    fun f l hl => dual RamanujanSelberg.dnF RamanujanSelberg.tr AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds CyclicBaseChange.A.plK' RamanujanSelberg.up CyclicBaseChange.A.dual_cusp_form_properties σ τ f l hl,
    one RamanujanSelberg.tr CyclicBaseChange.A.plK' RamanujanSelberg.up CyclicBaseChange.A.dual_cusp_form_properties σ τ⟩
end SchurFunctorLifts
end
section
namespace SchurFunctorLifts
theorem sanWeyl : WeylOrthonormality := wO gT
theorem sanChar : WeylCharacterFormula := (gT2 gT).1
theorem littlewoodRichardsonUnique_holds : LittlewoodRichardsonUnique := (gT2 gT).2.1
theorem th1a : TemperednessOfSatakeRelations := temperednessImplication_holds RamanujanSelberg.main fi CyclicBaseChange.A.meanB xsAll equidistributionAllRanks_holds ta
theorem temperedSatoTateOfGeneric_and_dichotomy (h1 : GaloisDataExist) (h2 : MeasureDeterminesStructure) (h3 : GaloisDataChamberImplication) (h4 : SchurBlockClassification) (h5 : N9) : TemperedSatoTateOfGeneric ∧ Dichotomy :=
  end3 fi CyclicBaseChange.pnt CyclicBaseChange.plN CyclicBaseChange.placeCountRealVersusNatural_holds ult h5 gT gT2 sanWeyl wD wE th1a
    (end2 RamanujanSelberg.main fi CyclicBaseChange.A.meanB xsAll equidistributionAllRanks_holds ring ult a3 mu h1 h2 h3 h4)
end SchurFunctorLifts
end
section
namespace SchurFunctorLifts
theorem jointSatoTate_of_galoisDataExist (h1 : GaloisDataExist) (h2 : MeasureDeterminesStructure) (h3 : GaloisDataChamberImplication) (h4 : SchurBlockClassification) (h5 : N9) : JointSatoTate :=
  have a : Th1all := st1 RamanujanSelberg.main fi xsAll CyclicBaseChange.plN CyclicBaseChange.pnt CyclicBaseChange.placeCountRealVersusNatural_holds (temperedSatoTateOfGeneric_and_dichotomy h1 h2 h3 h4 h5).1
  endM3 RamanujanSelberg.main fi CyclicBaseChange.A.meanB xsAll equidistributionAllRanks_holds mu CyclicBaseChange.pnt CyclicBaseChange.plN CyclicBaseChange.placeCountRealVersusNatural_holds gT gT2 sanWeyl wD wE (eigenvalue_perm_invariance gT) wEM a
    (endM2 RamanujanSelberg.main fi CyclicBaseChange.A.meanB xsAll equidistributionAllRanks_holds mu ringM a3M muM h1 h2 h3 h4 gT gT2 blocks_and_character_products a)
theorem upperDens_univ_eq_one : AllR fun F _ _ => upperDens (Set.univ : Set (RamanujanSelberg.Pl F)) = 1 := fun F _ _ _ =>
  (equidistributionAllRanks_holds F CyclicBaseChange.A.meanB ∅ ((fi F).2.2.2 ∅).1 ((fi F).2.2.2 ∅).2.1).2
end SchurFunctorLifts
end
section
namespace SchurFunctorLifts
theorem ga' : GaloisDataExist := ga lt mk'
theorem theorem1 : TemperedSatoTateOfGeneric := (temperedSatoTateOfGeneric_and_dichotomy ga' me uc cl n9).1
theorem dichotomy : Dichotomy := (temperedSatoTateOfGeneric_and_dichotomy ga' me uc cl n9).2
theorem theorem3 : JointSatoTate := jointSatoTate_of_galoisDataExist ga' me uc cl n9
theorem satoTateFromGenericity_main_holds : SatoTateFromGenericity.Theorem1 := bridge gT gT2 CyclicBaseChange.A.meanB fi equidistributionAllRanks_holds CyclicBaseChange.plN theorem1
theorem sanDens : UpperDensityUnivOne := fun F _ _ => by
  obtain ⟨f, k, _, _, nk, _, s, σ, -⟩ := RamanujanSelberg.mod.1 ℚ F
  obtain ⟨h1, h2⟩ := OrthogonalityOfMeans.one RamanujanSelberg.tr CyclicBaseChange.A.plK' CyclicBaseChange.A.meanB σ ∅
  exact (equidistributionAllRanks_holds F CyclicBaseChange.A.meanB ∅ h1 h2).2
theorem checks : WeylCharacterFormula ∧ LittlewoodRichardsonUnique ∧ WeylOrthonormality ∧ UpperDensityUnivOne := ⟨sanChar, littlewoodRichardsonUnique_holds, sanWeyl, sanDens⟩
end SchurFunctorLifts
end
