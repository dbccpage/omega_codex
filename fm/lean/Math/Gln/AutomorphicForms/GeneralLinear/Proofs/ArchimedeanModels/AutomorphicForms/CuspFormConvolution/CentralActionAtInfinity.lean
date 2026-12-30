import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.AutomorphicForms.CuspFormConvolution.DiagonalElements

noncomputable section
namespace GeneralLinearForms.Proofs₂.CentralActionAtInfinity

theorem main : GeneralLinearForms.AdelicAnalysis.St_cusp → GeneralLinearForms.AdelicAnalysis.St_cmp → GeneralLinearForms.SmoothVectors₃.LevelEigenspaceClosed → GeneralLinearForms.ArchimedeanModels.LeastClosedInvariantSpaceExists :=
  fun h1 h2 h3 => GeneralLinearForms.Proofs₂.CuspConvolutionDiagonalElements.core h1 h2 h3

end GeneralLinearForms.Proofs₂.CentralActionAtInfinity
