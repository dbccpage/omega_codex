import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.AbelianPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.TwistPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part12
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Fixed
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part14
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Outer

namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

theorem PureBraidAssembly.all (H : PureBraidPremises) : ModuliFrameLemmas.All :=
  have hte := TwistTorusEmbedding.te H
  have hfxl := LastPointFixed.lastPointFixedGroup_of_base H (LastPointFixedBase.last_point_fixed_base H)
  have htw := MultitwistCentralizer.tw H hte hfxl
  have htl := CentraliserLifting.tl H htw
  have hfx := MultitwistFixedGroup.fx H hfxl htw
  have hdi := TwistDisjointness.di H htw
  have hab := WindingAbelianization.ab H
  have hcu := CuspTwistClosures.cu H hab hte hfxl htw htl hfx
  { fr := H.fr, sb := H.sb, on := H.on, wd := H.wd, ord := H.ord, tp := H.tp, sep := H.sep,
    ro := H.ro, arc := H.arc, ab := hab, te := hte, tw := htw, tl := htl, fx := hfx, di := hdi,
    nd := NodeKernel.nd H htw htl hfx hdi, cu := hcu, as := PointPushingConjugation.as H hte hfxl htw htl hcu,
    moduliFrame := ForgettingKernelMonotone.groupStatement_of_pureBraidPremises H hcu }

theorem PureBraidAssembly.inner (H : PureBraidPremises) : ModuliFrameLemmas.LastPointFixedGroupBase ∧ ModuliFrameLemmas.LastPointFixedGroup :=
  ⟨LastPointFixedBase.last_point_fixed_base H, LastPointFixed.lastPointFixedGroup_of_base H (LastPointFixedBase.last_point_fixed_base H)⟩

theorem PureBraidAssembly.out (h1 : P1.All) (h2 : FreeProfiniteGroupLemmas.All) : ModuliFrameLemmas.Out := PointPushingKernel.out h1 h2

theorem PureBraidAssembly.top (h1 : P1.All) (h2 : FreeProfiniteGroupLemmas.All)
    (hfr : ConfigurationFact → ContinuousNormalForm → Up → BraidRelationsLastPoint → FrameProperties₂) (hon : ConfigurationFact → ContinuousNormalForm → Up → BraidRelationsLastPoint → ForgetSurjective) (hwd : ConfigurationFact → ContinuousNormalForm → Up → BraidRelationsLastPoint → WindingStatement)
    (hord : ConfigurationFact → ContinuousNormalForm → Up → BraidRelationsLastPoint → LaminarListsHaveOrders) (htp : ConfigurationFact → ContinuousNormalForm → Up → BraidRelationsLastPoint → TurnTransport)
    (hsep : ConfigurationFact → ContinuousNormalForm → Up → BraidRelationsLastPoint → SeparatedClustersFrame) (hro : ConfigurationFact → ContinuousNormalForm → Up → BraidRelationsLastPoint → TorusReordering)
    (harc : ConfigurationFact → ContinuousNormalForm → Up → BraidRelationsLastPoint → ArcLoopsArePositiveMultiTwists) (hli : ConfigurationFact → ContinuousNormalForm → Up → BraidRelationsLastPoint → CompatibleIntervalsLift) : ModuliFrameLemmas.Top :=
  fun cn nf up sb => PureBraidAssembly.all ⟨h1, h2, cn, nf, up, sb, hfr cn nf up sb, hon cn nf up sb,
    hwd cn nf up sb, hord cn nf up sb, htp cn nf up sb, hsep cn nf up sb, hro cn nf up sb,
    harc cn nf up sb, hli cn nf up sb⟩
end PadicSections.GrothendieckTeichmullerTheory
