import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.UniquenessCore

namespace PadicSections.G.ReductionToGaloisClause

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

theorem f2_of_c3 (hS0c : S0c) (hS1 : S1) (hS2 : S2) (hS3 : S3) (hDv : Dv) (hCn : ThetaFunctionFifthStatement)
    (hC3 : PadicSections.G.Statements₈.C3) : F2 :=
  PadicSections.G.Statements₈.glue (PadicSections.G.SimilarTranslates.c1_of hS1 hS2)
    (PadicSections.G.Uniqueness₄.c2_of hS0c hS1 hS2 (PadicSections.G.UniquenessCore.core_of hS0c hS2 hS3 hDv hCn)) hC3

end PadicSections.G.ReductionToGaloisClause
