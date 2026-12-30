import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.PrimaryTorsionStatement
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.LinearForms
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobeniusEigenpart.CoprimePullback
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPoints.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_K_of
    (hE2 : PadicSections.G.LocalCurveModels.E2)
    (hE3 : PadicSections.G.LocalCurveModels.E3)
    (hX0 : PadicSections.G.LocalCurveModels.X0)
    (hX1 : PadicSections.G.LocalCurveModels.X1)
    (auxiliaryLemma_Iz : PadicSections.G.LocalCurveModels.H.PointMapFibreStatement)
    (auxiliaryLemma_PG : PadicSections.G.LocalCurveModels.H.DegreeParallelogramLaw)
    (auxiliaryLemma_puncturedLineExample : PadicSections.G.LocalCurveModels.H.FrobeniusPointsStatement)
    (cyclotomicCharacter_second_auxiliary : PadicSections.G.JacobianPrimaryTorsionStatement.PrimaryTorsionContainsPrufer)
    (tb_holds₂ : PadicSections.G.ArtinSchreierPicard.PicardTorsionBasisExists)
    (tm_holds₂ : PadicSections.G.ArtinSchreierPicard.TM)
    (hHR_weilSchmidtFrobenius : PadicSections.G.HR.WeilSchmidtFrobenius) :
    PadicSections.G.LocalCurveModels.H.PadicMatrixUniformBound ∧
    PadicSections.G.LocalCurveModels.B2 ∧
    PadicSections.G.LocalCurveModels.H.FrobeniusPolynomialAllPrimes ∧
    PadicSections.G.LocalCurveModels.Z1 ∧
    PadicSections.G.LocalCurveModels.B3 := by
  have auxiliaryLemma_pointSectionsExist : PadicSections.G.LocalCurveModels.H.PadicMatrixUniformBound := PadicSections.G.LocalCurveModels.assembled_statement_holds
  have hB2 : PadicSections.G.LocalCurveModels.B2 := PadicSections.G.LocalCurveModels.B2_of auxiliaryLemma_puncturedLineExample auxiliaryLemma_pointSectionsExist tb_holds₂ tm_holds₂ cyclotomicCharacter_second_auxiliary
  have auxiliaryLemma_LF2 : PadicSections.G.LocalCurveModels.H.FrobeniusPolynomialAllPrimes := PadicSections.G.LocalCurveModels.picardFrobeniusEigenpart_of_weilSchmidt hHR_weilSchmidtFrobenius tb_holds₂
  have hZ1 : PadicSections.G.LocalCurveModels.Z1 := PadicSections.G.LocalCurveModels.Z1_of hHR_weilSchmidtFrobenius
  have hB3 : PadicSections.G.LocalCurveModels.B3 := PadicSections.G.LocalCurveModels.picard_frobenius_of_hypotheses hE2 hE3 hX1 auxiliaryLemma_Iz auxiliaryLemma_PG hB2 tb_holds₂ auxiliaryLemma_LF2 hZ1 hX0
  exact ⟨auxiliaryLemma_pointSectionsExist, hB2, auxiliaryLemma_LF2, hZ1, hB3⟩
end PadicSections.G.LocalCurveModels
