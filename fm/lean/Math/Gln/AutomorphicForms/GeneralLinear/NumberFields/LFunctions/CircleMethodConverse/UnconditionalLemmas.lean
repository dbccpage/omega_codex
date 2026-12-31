import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalTheory
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalHaarMeasure
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspFormClasses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.FinitePlaceBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.EulerProduct
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.BoundAtInfinity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.Continuation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.ContourShift
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspidalBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.EigenformsTotal
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.MomentBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.PieriRule
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.DeepPlace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.ChainBaseCase
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Chain
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Kernels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.ConvolutionAction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.AdelicHeights
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.AdelicTensorProducts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.PoissonFunctionalEquation

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E]

theorem t_fin : St_fin E := s_fin s_ht s_haar
theorem t_inf : St_inf E := s_inf s_euler
theorem t_cont : St_cont E := s_cont s_ht s_haar s_class t_fin s_euler t_inf
theorem t_cusp : St_cusp E := s_cusp s_ker s_class
theorem t_pieri : St_pieri E := s_pieri s_haar
theorem t_chain : St_chain E := s_chain s_ker
theorem t_deep : St_deep E := s_deep s_ker s_haar t_chain
theorem t_one : St_one E := s_one s_ker t_chain
theorem t_local : St_local E := have := GeneralLinearForms.Main.Top.s_Ra_adelesLocallyCompact E; s_local s_haar s_class

end GeneralLinearForms.Arcs
