import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.ArtinConductor

theorem GeneralLinearForms.MainTheorems₃.withNewforms : GeneralLinearForms.AdelicTransferComparison.Transfers → GeneralLinearForms.MainTheorems₃.WithNewforms := fun t => withNewforms_of GeneralLinearForms.Newforms.noPremise (extras t)
