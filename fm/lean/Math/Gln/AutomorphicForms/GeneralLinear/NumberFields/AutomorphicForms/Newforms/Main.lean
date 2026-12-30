import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.Operators
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.SimpleSubspaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.TamagawaRows
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.TamagawaIdentity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.FunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.Degree
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.ReflectedPolynomialMatrix
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.LeastLevel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.LevelRaising
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.JacobiTrudi
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.NewvectorEigenvalues
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.LocalOldforms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.GaussSum
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.GlobalOldforms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.GlobalWhittaker
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.FiniteTranslates
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.PrimitiveColumnSum
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.FrickeWhittaker
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.FrickeOperator

theorem GeneralLinearForms.Newforms.noPremise : GeneralLinearForms.Newforms.NoPremise :=
  have ops := s_ops s_base
  have simple := s_simple s_base ops
  have tama := s_tamagawaFormula s_base ops (s_rows s_base ops)
  have fe := newformFunctionalEquationForAll s_base ops
  have deg := s_deg s_base ops simple fe
  have least := s_least s_base ops simple tama deg s_det
  have new := s_new s_base ops tama deg least s_box
  have old := oldformDimensionCount_of_lemmas s_base simple least (s_raise s_base) new
  have gauss := s_gauss s_base ops simple fe deg least old
  have gOld := globalOldformsTheorem₂ s_base old
  have gWhit := globalNewformWhittakerFormula₂ s_base simple new gauss
  have sum := s_sum s_base ops least gauss
  glue least new old gauss gOld gWhit (s_gOne s_base (s_gLeast least) gOld gWhit) sum (s_fricke least new sum (s_chain s_base least sum))
