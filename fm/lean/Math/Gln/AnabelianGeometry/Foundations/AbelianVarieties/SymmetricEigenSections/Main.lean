import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.ReductionToGaloisClause
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TwistedGaloisAction.Main

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.G.ThetaVarieties

theorem f2_of (hS0c : S0c) (hS1 : S1) (hS2 : S2) (hS3 : S3) (hS4 : S4) (hDv : Dv) (hCn : ThetaFunctionFifthStatement) :
    F2 :=
  PadicSections.G.ReductionToGaloisClause.f2_of_c3 hS0c hS1 hS2 hS3 hDv hCn
    (PadicSections.G.TwistedGaloisActionMain.c3_of c0_of hS1 hS2 hS4 hCn hDv (PadicSections.G.SimilarTranslates.c1_of hS1 hS2)
      (PadicSections.G.Uniqueness₄.c2_of hS0c hS1 hS2 (PadicSections.G.UniquenessCore.core_of hS0c hS2 hS3 hDv hCn)))

end PadicSections.G.ZarhinThetaJacobians
