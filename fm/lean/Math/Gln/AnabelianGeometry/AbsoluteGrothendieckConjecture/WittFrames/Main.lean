import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.FrameExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.FrameDescent.InductionStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.FrameKeyLemma.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.HahnSeriesInstance.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.HahnSeries.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.HahnSeries.CoefficientField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.AlgebraicClosedness.AbsoluteValueUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.AlgebraicClosedness.AlgebraicallyClosed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IsometricExtension.Extension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.SphericallyCompleteFrames.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.FrobeniusSolutions.Finiteness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.Descent.Descent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.OrthonormalBases.InitialFrame

namespace AbsoluteGrothendieck.WittFrames

theorem hahn_series_field_existence : HahnSeriesFieldExistence := NormedHahnSeries.hahnSeriesFieldExistence_holds
theorem spherically_complete_isAlgClosed : SphericallyCompleteAlgClosedCriterion := AlgebraicClosedness.sphericallyCompleteIsAlgClosed_holds
theorem coefficient_properties : CoefficientProperties := NormedHahnSeries.coefficientProperties_holds₂
theorem absoluteValue_uniqueness : Uniqueness₂ := AlgebraicClosedness.uniqueness_holds₂
theorem factorisationProperty_holds₃ : FactorisationProperty := IsometricExtension.ex_fac
theorem extensionStatement_holds₂ : ExtensionStatement := IsometricExtension.ex_of absoluteValue_uniqueness
theorem isometricAutomorphismMovesPoint_holds : IsometricAutomorphismMovesPoint := De.isometricAutomorphismMovesPoint_of_factorisation factorisationProperty_holds₃ extensionStatement_holds₂
theorem residueSurjectiveFieldStep_holds : ResidueSurjectiveFieldStep := De.residueSurjectiveFieldStep_of_movesPoint isometricAutomorphismMovesPoint_holds
theorem automorphismMovesOffFiniteSet_holds : AutomorphismMovesOffFiniteSet := De.automorphismMovesOffFiniteSet_of_movesPoint isometricAutomorphismMovesPoint_holds
theorem bestApproximationExistence_holds : BestApproximationExistence := UltrametricOrthonormalBases.on_best
theorem orthonormal_basis_existence : OrthonormalBasisExistence := UltrametricOrthonormalBases.orthonormalBasisExistence_holds
theorem frame_mod_p : FrameModP := UltrametricOrthonormalBases.frameModP_holds
theorem descentModP_holds : DescentModP := De.descentModP_of_bestApproximation bestApproximationExistence_holds orthonormal_basis_existence residueSurjectiveFieldStep_holds automorphismMovesOffFiniteSet_holds
theorem vertex_kernel_second_step (p : ℕ) [Fact p.Prime] : VertexKernelSecondStep p := IntegralWittVectors.vertexKernelSecondStep_holds₄ p
theorem finite_dimensionality (p : ℕ) [Fact p.Prime] : FinitenessProperties p := FrobeniusSolutions.finiteDimensionality_holds p
theorem wittFrameKeyStatement_holds (p : ℕ) [Fact p.Prime] : WittFrameKeyStatement p := FrameKeyLemma.wittFrameKeyStatement_of_finiteDimensionality p (finite_dimensionality p)
theorem frameOverBigField_holds (p : ℕ) [Fact p.Prime] : FrameOverBigField p := SphericallyCompleteFrames.frameOverBigField_of_frameModP p frame_mod_p
theorem frameDescent_holds (p : ℕ) [Fact p.Prime] : FrameDescent p := FrameDescent₂.frameDescent_of_descentModP p (wittFrameKeyStatement_holds p) descentModP_holds automorphismMovesOffFiniteSet_holds

theorem frameExistence_holds₂ (p : ℕ) [Fact p.Prime] : FrameExistence p :=
  FrameExistence₃.as_frame p coefficient_properties hahn_series_field_existence spherically_complete_isAlgClosed extensionStatement_holds₂ (frameOverBigField_holds p) (frameDescent_holds p)

theorem existsCompleteCurveInstance_holds₁₀ (p : ℕ) [Fact p.Prime] : ExistsCompleteCurveInstance p := In.in_of p hahn_series_field_existence spherically_complete_isAlgClosed

end AbsoluteGrothendieck.WittFrames
