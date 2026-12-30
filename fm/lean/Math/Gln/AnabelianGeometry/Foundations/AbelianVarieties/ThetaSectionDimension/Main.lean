import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionDimension.Reduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionDimension.Eigenspaces

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem theta_section_dimension_of_premises (hPp : MultiplicationByIntegerProperty) (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS0d : S0d) (hS2 : S2) (hS3 : S3)
    (hCn : ThetaFunctionFifthStatement) (hDv : Dv) (hC0 : C0) : JacobianBaseChangeAuxiliary :=
  squareDegreeSections_glue (twistedPullbackEigensections_of_multiplicationByInteger hPp hS0c hS0d hS2 hCn hDv hC0) hS0a hS0b hS0d hS3 hCn hDv

end PadicSections.G.Mv
