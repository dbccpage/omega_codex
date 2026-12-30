import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part07
noncomputable section
open Classical
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas
theorem loopLemmaImplication_holds : LoopLemmaImplication := by
  intro hA1 hA3 G1 G Q A iA1 iA2 iA3 J S D iJ iS iD P Th Γ y j0 m c r rs pr π v ρ T1 m1 c1 r1 Z1 e pw
    hB hS hR hr hR1 he heT hem hpw hl hm hc hZ hrs i
  exact exists_cj_of_forall_openNormalSubgroup G Th P hB.cT (fun g hg p hp => hB.norm g (hB.TΓ hg) p hp) (rs i) r
    (fun W => @count_step hA1 hA3 G1 G Q A iA1 iA2 iA3 J S D iJ iS iD P Th Γ y j0 m c r rs pr π v ρ T1 m1 c1 r1 Z1 e pw
      hB hS hR hr hR1 he heT hem hpw hl hm hc hZ hrs W i)
end PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas
