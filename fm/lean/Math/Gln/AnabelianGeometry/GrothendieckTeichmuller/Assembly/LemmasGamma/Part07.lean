import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part11
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part12
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasGamma.Part02
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X
theorem group_statements_of_topology_statements (pm : AssemblyPremises) (hkm : AssemblyAuxiliarySecond) (hme : MeridianConjugacyClass) (hme2 : MeridianSecondProperty) (hs : HS) (h3 : T3) (h4 : T4) (hxp : PushDownToBase) :
    LoopAuxiliaryProperty ∧ XM' ∧ X3 ∧ X4 ∧ PushDownToBase ∧ X5 := by
  have er := er_of_lib pm.lib
  have eh := eh_of_er pm er
  have tu := tu_of_pm_me1_me2_hs pm hme hme2 hs
  have u3 := assembly_u3 pm h3 tu
  have u4 := u4_of_pm_t4_tu_hs pm h4 tu hs
  have kf := kf_of_pm_eh_km_me1 pm eh hkm hme
  have xm := xm_and_xm_prime_of_pm_km_me1 pm hkm hme
  have hat := at_of_pm_eh pm eh
  refine ⟨xm.1, xm.2, assembly_x3 pm u3 kf, x4_of_pm_u4_kf pm u4 kf, hxp, ?_⟩
  intro hxc hxf hxg hxb hxk hxm hx3 hx4 hxp' ha4
  exact x5_of_pm_eh_hs_c5_at pm eh hs (c5_of_pm_eh_hs_a4 pm eh hs ha4) hat hxc hxf hxg hxb hxk hxm hx3 hx4 hxp' ha4
end PadicSections.GrothendieckTeichmullerTheory.Y
end
