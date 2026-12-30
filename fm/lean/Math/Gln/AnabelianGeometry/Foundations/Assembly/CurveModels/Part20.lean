import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Statements.Models.OrdersOnModels
import Gln.AnabelianGeometry.Foundations.Statements.Models.ValuationRings
import Gln.AnabelianGeometry.Foundations.Statements.Models.BoundedDegreePoints
import Gln.AnabelianGeometry.Foundations.Curves.Models.Refinement
import Gln.AnabelianGeometry.Foundations.Curves.ModelDivisors.Main
namespace PadicSections.G.LocalCurveModels
theorem LtJ_S3_of
    (hLm2 : PadicSections.G.LocalCurveModels.ModelExistenceStatement)
    (hKc2 : PadicSections.G.LocalCurveModels.ValuationRingModelStatement)
    (hFL : PadicSections.G.LocalCurveModels.GraphFlowStatement)
    (hM7 : PadicSections.G.LocalCurveModels.M7)
    (hCn : PadicSections.G.LocalCurveModels.ModelConstantsStatement)
    (hM2 : PadicSections.G.LocalCurveModels.M2)
    (hM3 : PadicSections.G.LocalCurveModels.M3)
    (hSq : PadicSections.G.LocalCurveModels.GaussModelSubfieldStatementA)
    (cyclotomicLemma_To : PadicSections.G.LocalCurveModels.X.BoundedDegreeModelStatementB)
    (cyclotomicLemma_OnA : PadicSections.G.LocalCurveModels.X.OnA)
    (cyclotomicLemma_OnB : PadicSections.G.LocalCurveModels.X.OnB)
    (hM1 : PadicSections.G.LocalCurveModels.M1)
    (hM8 : PadicSections.G.LocalCurveModels.M8)
    (hM9 : PadicSections.G.LocalCurveModels.M9)
    (hND : PadicSections.G.LocalCurveModels.NoDefect₂) :
    PadicSections.G.LocalCurveModels.X.S3 ∧
    PadicSections.G.LocalCurveModels.HS ∧
    PadicSections.G.LocalCurveModels.SR := by
  have cyclotomicLemma_S3 : PadicSections.G.LocalCurveModels.X.S3 := PadicSections.G.LocalCurveModels.X.S3_of hLm2 hKc2 hFL hM7 hCn hM2 hM3
  have hHS : PadicSections.G.LocalCurveModels.HS := PadicSections.G.LocalCurveModels.HS_of cyclotomicLemma_S3 hSq cyclotomicLemma_To cyclotomicLemma_OnA cyclotomicLemma_OnB hM1 hM2 hM7 hM8 hM9 hCn
  exact ⟨cyclotomicLemma_S3, hHS, hHS hND⟩
end PadicSections.G.LocalCurveModels
