import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.Assembly
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.EigenSection
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.SymmetricEigenSection
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.UniquenessCore

namespace PadicSections
namespace G
namespace ZarhinThetaJacobians

open PadicSections.G.ThetaVarieties

theorem f1_of (hC0 : C0) (hS0c : S0c) (hS0d : S0d) (hS2 : S2) (hS3 : S3) (hDv : Dv) (hCn : ThetaFunctionFifthStatement) :
    F1 :=
  PadicSections.G.Assembly₃.f1_of_parts hC0 hS0c (PadicSections.G.EigenSectionExistence.eigenSectionWithThetaNormalForm_of hC0 hS0c hS0d hS2 hDv)
    (PadicSections.G.SymmetricSectionExistence.eigenSectionSymmetricAfterTranslation_of hC0 hS0c hDv (PadicSections.G.UniquenessCore.core_of hS0c hS2 hS3 hDv hCn))

end ZarhinThetaJacobians
end G
end PadicSections
