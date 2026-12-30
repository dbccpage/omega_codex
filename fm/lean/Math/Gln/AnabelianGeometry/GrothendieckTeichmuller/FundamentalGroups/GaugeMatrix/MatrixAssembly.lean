import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.BoundsAssembly
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.MatrixMain
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Matrix
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part01

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem hy_of_lib_allC (l : BaseFacts) (tc : T.BraidGroupFacts) : Hy := ⟨l.b, l.p1, l.p2, l.p3, l.ta, l.tb, tc⟩

theorem re_of (l : BaseFacts) (tc : T.BraidGroupFacts) (rv : ForgetOuterInjectiveOnFixed) (rm : GaugeActsByMatrix) (k0 : K0) (j0 : J0) (k4 : K4) (b0 : B0) : UniformizationStatementA :=
  re_main l (uniformizationMainFact_of (hy_of_lib_allC l tc) rv) rm (gaugeMatrix_second_lemma l (gaugeMatrix_first_lemma l) k0 j0) (gaugeMatrix_third_lemma l (gaugeMatrix_first_lemma l) k0) k4 b0 re_mat

end PadicSections.GrothendieckTeichmullerTheory.R
