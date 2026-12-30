import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.MatrixAssembly
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.ClausesAssembly
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part11
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part12
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part13
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part14
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part15
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part16
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part17
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part18
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.DivisionPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Conclusion

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem divisionGraphFact_of_inputs (l : BaseFacts) (tc : T.BraidGroupFacts) (inj : TowerInjectivityStatement) (rk : ForgetTransportLiftCompatibility) (k0 : K0) (k1 : K1) (k2 : K2) (k4 : K4)
    (c1 : C1) (c2 : C2) (co : UniformizationAuxStatement) (df : DiscreteSetFilling) (krf : FiniteIndexRelationClosure) (zd : ProfiniteRingProperties) (b0 : B0) : DivisionGraphFact :=
  let rl1 := divisionIsGraph_of (hy_of_lib_allC l tc) rk
  let ql0 := ql0_of_lib_k0 l k0
  let qn1 := qn1_of_qn0_c2_k2_k4_rk l (qn0_of_lib_k0 l k0) c2 k2 k4 rk
  let qn2 := qn2_of_c1_c2_qn1_k4_rk_co l c1 c2 qn1 k4 rk co
  let qn3 := qn3_of_qn1_qn2_c1_c2_rl1_ql0_k4_rk_zd l qn1 qn2 c1 c2 rl1 ql0 k4 rk zd
  let qn6 := qn6_of_b0_k4_co l b0 k4 co
  let qn5 := qn5_of_ql1_qn3_finiteIndexRelationClosure l (ql1_of_rl1_k2_ql0_zd_k0 l rl1 k2 ql0 zd k0) qn3 k1 df krf c1 qn1
  let ql3 := ql3_of_qn5_qn6_qn2_b0_rl1_ql2_ql0 l qn5 qn6 qn2 b0 rl1 (ql2_of_k1_k2_df_ql0 l k1 k2 df ql0) ql0
  divisionGraphFact_of_twistFacts l inj (ql4_of_ql3_rl1_ql0_b0 l ql3 rl1 ql0 b0) qn3 qn2 qn6 c1 c2 qn1 b0

theorem uniformizationStatementB_of_lemmas (l : BaseFacts) (tc : T.BraidGroupFacts) (inj : TowerInjectivityStatement) (rk : ForgetTransportLiftCompatibility) (rv : ForgetOuterInjectiveOnFixed) (k0 : K0) (j0 : J0) (k1 : K1)
    (k2 : K2) (k4 : K4) (c1 : C1) (c2 : C2) (co : UniformizationAuxStatement) (df : DiscreteSetFilling) (krf : FiniteIndexRelationClosure) (zd : ProfiniteRingProperties) (b0 : B0) : UniformizationStatementB :=
  let hy := hy_of_lib_allC l tc
  let rd := uniformizationMainFact_of hy rv
  let d0 := gaugeMatrix_first_lemma l
  let d1 := gaugeMatrix_second_lemma l d0 k0 j0
  let d2 := gaugeMatrix_third_lemma l d0 k0
  let t2 := gaugeMatrix_fifth_lemma l rk j0 k4 co k0
  let t3 := gaugeMatrix_sixth_lemma l rd d1 d2 (gaugeMatrix_fourth_lemma l t2 rk b0) k4
  let t4 := gaugeMatrix_seventh_lemma l (divisionIsGraph_of hy rk) (ql0_of_lib_k0 l k0) d0 d1 k0 k4
  uniformizationStatementB_of_divisionGraph l t2 t3 t4 (divisionIsGraph_of hy rk) (divisionGraphFact_of_inputs l tc inj rk k0 k1 k2 k4 c1 c2 co df krf zd b0) rd d0 d2 b0

end PadicSections.GrothendieckTeichmullerTheory.R
