import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Assembly
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTau.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTau.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTau.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTau.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTau.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTau.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTau.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasPhi.Part11
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasPhi.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasPhi.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasPhi.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasPhi.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasPhi.Part09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasPhi.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasPhi.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasBeta.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasBeta.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasBeta.Part09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTheta.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTheta.Part11
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTheta.Part12
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTheta.Part14
namespace PadicSections.GrothendieckTeichmullerTheory
open X Y in
theorem step_closed (l : BaseFacts) (el : InverseLimitImplication) (qd : TeichmullerClauseB) (kit : EquivariantTuples.EquivarianceFacts) (push : X.pushImplication) (cyc : X.ConvexTimesAnnulusCyclic)
    (evf : Y.AssemblyPremises → Y.EVf) (auxEvaluation : Y.AssemblyPremises → Y.EVo) (t4 : Y.AssemblyPremises → Y.T4) : InductionStep₂ := by
  obtain ⟨xc, xf, xg, xk, pu, se, ge, th, -⟩ := rulingCurveGeneration_and_fibration_facts l.b l.ta l.tb.hFib EquivariantTuples.fundamentalGroupAction_sixth_holds rt_holds₂ ru_holds assembly_isFamilyThenPath ty_holds₃ assembly_hs push baseSectionImplication_holds generationImplication_holds
    deltaClauseOne_holds deltaClauseTwo_holds deltaClauseThree_holds deltaClauseFour_holds assemblyFirstImplication_holds deltaClauseFive_holds lXF_holds deltaClauseSix_holds deltaClauseSeven_holds
  have pm : AssemblyPremises := ⟨l, xc, xg, xk⟩
  obtain ⟨kf, k7, k10⟩ := Z.z_of Z.wz_holds₂ Z.wr_holds₃ assembly_LQ Z.xiClauseOne_holds xiClauseTwo_holds lKH_holds Z.xiClauseThree_holds xiClauseFour_holds Z.xiClauseFive_holds xiClauseSix_holds lL1_holds lL2_holds xiClauseSeven_holds xiClauseEight_holds
    Z.xiClauseNine_holds Z.assemblyTenthImplication_holds
  have xb := localModelProperties_of_cutAuxiliaries ⟨l, rt_holds₂, assembly_sq, cyc, pu, se, ge, ru_holds, th, ArcsAndPlanesLemmas.rad_of pm, evf pm, auxEvaluation pm⟩ xc xg k0_holds₂ k1_holds₂ k2_holds₂ k3_holds₂ loop_k4_holds
    k5_holds loop_k6_holds kf k7 k8_holds₂ k9_holds k10 k11_holds
  exact step_of l el qd ProfiniteLoopLemmas.A1_holds ProfiniteLoopLemmas.A3_holds ProfiniteLoopLemmas.loopLemmaImplication_holds xc xf xg xk xb
    (fun pm => group_statements_of_topology_statements pm (MeridianAsymptotics.km l (ArcsAndPlanesLemmas.me1_of pm)) (ArcsAndPlanesLemmas.me1_of pm) (MeridianAsymptotics.me2 l xc (ArcsAndPlanesLemmas.hs_of pm) (ArcsAndPlanesLemmas.me1_of pm) (ArcsAndPlanesLemmas.arc2_of pm))
      (ArcsAndPlanesLemmas.hs_of pm) (MeridianAsymptotics.t3 l (evf pm) (ArcsAndPlanesLemmas.rad_of pm) (ArcsAndPlanesLemmas.arc2_of pm)) (t4 pm)
      (MeridianAsymptotics.xp l (MeridianAsymptotics.ce1 xc (evf pm) (auxEvaluation pm)) (eh_of_er pm (er_of_lib l))))
    (D.polynomialFamily_d1 l) (D.polynomialFamily_d2 l) (D.polynomialFamily_d3 l kit) (D.polynomialFamily_d4 l ProfiniteEndomorphisms.restrictionAlongFieldMap_holds)
end PadicSections.GrothendieckTeichmullerTheory
