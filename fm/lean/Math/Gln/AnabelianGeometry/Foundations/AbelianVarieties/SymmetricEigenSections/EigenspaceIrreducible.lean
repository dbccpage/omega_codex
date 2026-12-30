import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.EigenspaceIrreducibleCore

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.G.ThetaVarieties

theorem f3_of (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS0d : S0d) (hS2 : S2) (hS3 : S3) (hDv : Dv)
    (hCn : ThetaFunctionFifthStatement) : F3 :=
  PadicSections.G.EigenspaceIrreducibleCore.f3_main hS0a hS0b hS0c hS0d hS2 hS3 hDv hCn

end PadicSections.G.ZarhinThetaJacobians
